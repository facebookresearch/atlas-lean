/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNLLN
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# An individual-based model of cancer immunotherapy and its large-population limit

Baar, Coquille, Mayer, Hölzel, Rogava, Tüting and Bovier model immunotherapy of cancer by a
continuous-time Markov process of individuals of finitely many traits: cancer cells with a
genotype `g` and a phenotype `p`, T cells of type `z` and cytokines of type `w` (`Trait`).
Cancer cells divide clonally or with mutation, die naturally, by competition or by T-cell
killing, and switch phenotype at rates raised by cytokines; T cells divide naturally or when
stimulated by the cancer cells they recognize, and die; cytokines are released at killings and
stimulations and decay (`Event`, `Params`). In a population scaled by a carrying capacity `K`,
every event `r` happens at rate `K β_r(n / K)` at counts `n` (`rate`, `countRate`), a
density-dependent stochastic reaction network (`network`, `chain`). Proposition 1 of the
source states that as `K → ∞` the rescaled abundances converge to the solution of a quadratic
system of ordinary differential equations (`sourceField`, `IsSolution`).

## Conventions

* The process is given by Kurtz's random time-change representation of
  `Domains.Biology.Dynamics.StochasticCRNLLN` (`StochasticCRNLLN.IsChainPath`): with unit-rate
  counting paths `y_r`, one per event, the counts at time `t ≥ 0` are
  `n(t) = n(0) + ∑_r y_r(∫₀ᵗ K β_r(n(s) / K) ds) (prod r - src r)`.
* Distances between rescaled counts `n / K` and abundances are `ℓ¹` distances
  (`StochasticCRNLLN.deviation`).
* `⌊a⌋₊ = max a 0` and `⌊a⌋₋ = max (-a) 0`; a negative competition-reduced birth rate acts as an
  extra death rate.

## Main results

* `drift_eq`: **the system is the mean drift of the jump rates.** For all abundances `n`,
  `∑_r β_r(n) (prod r - src r) = sourceField M n`.
* `locallyLipschitz_rate`: every rate function `β_r` is locally Lipschitz.
* `IsSolution.eq_of_eq`: two solutions of the system with the same value at time `0` agree at
  every time `t ≥ 0`.
* `exists_isSolution`: if the birth-reducing competition kernel `c_b` is nonnegative and the
  initial abundances `v₀` are nonnegative, the system has a solution with value `v₀` at time `0`
  that stays nonnegative at all times `t ≥ 0`.
* `tendsto_measure_deviation`: **law of large numbers in probability.** Under a probability
  measure, let the driving processes of the model at every scale `K` be unit-rate Poisson
  processes, let almost every path of the counts solve the time-change equations at scale `K`,
  let `x` solve the system and let the `ℓ¹` distance between the rescaled initial counts and
  `x 0` tend to `0` in probability. Then for every `T` and `ε > 0` the probability that the
  rescaled counts are at `ℓ¹` distance at least `ε` from `x` at some time of `[0, T]` tends
  to `0` as `K → ∞`.

The almost-sure form of Proposition 1, for one family of driving Poisson processes shared by
all scales, is `ae_tendstoUniformlyOn`, proved in
`Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn`.

## References

* M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier, *A stochastic
  model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169; preprint
  arXiv:1505.00452v3, Section 2 (the model, Equations (2.1)–(2.3)) and Section 2.3
  (Proposition 1 and the system (2.4)). Equation numbers are those of the preprint.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 11, Theorem 2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Domains.Biology.CancerGenomics.StochasticImmunotherapy

open MathlibExt.Biology.Dynamics

/-! ### Traits and events -/

/-- **Traits of the immunotherapy model**: a cancer cell of genotype `g ∈ 𝒢` and phenotype
`p ∈ 𝒫`, a T cell of type `z ∈ 𝒵`, or a cytokine of type `w ∈ 𝒲`. The trait space is the
disjoint union `𝒳 = 𝒢 × 𝒫 ⊔ 𝒵 ⊔ 𝒲`.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2, Equation (2.1) (numbering of the preprint arXiv:1505.00452v3). -/
inductive Trait (G P Z W : Type*) where
  /-- A cancer cell of genotype `g` and phenotype `p`. -/
  | cancer (g : G) (p : P)
  /-- A T cell of type `z`. -/
  | tcell (z : Z)
  /-- A cytokine of type `w`. -/
  | cytokine (w : W)
  deriving DecidableEq

/-- **Events of the immunotherapy model**. A cancer cell `(g, p)` divides clonally (`birth`),
gives birth to a mutant `(g', p')` (`mutation`), dies naturally or by competition (`death`), is
killed by a T cell of type `z` (`kill`), or switches its phenotype to `p'` without changing its
genotype (`switch`); a T cell of type `z` divides naturally (`tcellBirth`), dies
(`tcellDeath`), or divides after meeting a cancer cell `(g, p)` (`stimulation`); a cytokine of
type `w` decays (`decay`).

Source: Baar et al. (2016), Section 2.2, the clocks of the dynamics and the generator (2.3)
(numbering of the preprint arXiv:1505.00452v3). -/
inductive Event (G P Z W : Type*) where
  /-- Clonal reproduction of a cancer cell `(g, p)`. -/
  | birth (g : G) (p : P)
  /-- Mutant reproduction: a cancer cell `(g, p)` gives birth to a cancer cell `(g', p')`. -/
  | mutation (g : G) (p : P) (g' : G) (p' : P)
  /-- Natural mortality of a cancer cell `(g, p)`, including competitive death. -/
  | death (g : G) (p : P)
  /-- Therapy mortality: a T cell of type `z` kills a cancer cell `(g, p)`. -/
  | kill (z : Z) (g : G) (p : P)
  /-- Phenotypic switch of a cancer cell `(g, p)` to `(g, p')`. -/
  | switch (g : G) (p p' : P)
  /-- Natural birth of a T cell of type `z`. -/
  | tcellBirth (z : Z)
  /-- Natural death of a T cell of type `z`. -/
  | tcellDeath (z : Z)
  /-- Reproduction of a T cell of type `z` stimulated by a cancer cell `(g, p)`. -/
  | stimulation (z : Z) (g : G) (p : P)
  /-- Decay of a cytokine of type `w`. -/
  | decay (w : W)
  deriving DecidableEq

variable {G P Z W : Type*}

namespace Trait

def equivSum : Trait G P Z W ≃ (G × P) ⊕ Z ⊕ W where
  toFun
    | cancer g p => .inl (g, p)
    | tcell z => .inr (.inl z)
    | cytokine w => .inr (.inr w)
  invFun
    | .inl (g, p) => cancer g p
    | .inr (.inl z) => tcell z
    | .inr (.inr w) => cytokine w
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨g, p⟩ | z | w <;> rfl

instance [Fintype G] [Fintype P] [Fintype Z] [Fintype W] : Fintype (Trait G P Z W) :=
  Fintype.ofEquiv _ equivSum.symm

theorem sum_eq [Fintype G] [Fintype P] [Fintype Z] [Fintype W] {M : Type*} [AddCommMonoid M]
    (f : Trait G P Z W → M) :
    ∑ i, f i = ∑ g, ∑ p, f (cancer g p) + ∑ z, f (tcell z) + ∑ w, f (cytokine w) := by
  rw [← equivSum.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]
  rfl

end Trait

namespace Event

def equivSum : Event G P Z W ≃
    (G × P) ⊕ (G × P × G × P) ⊕ (G × P) ⊕ (Z × G × P) ⊕ (G × P × P) ⊕ Z ⊕ Z ⊕
      (Z × G × P) ⊕ W where
  toFun
    | birth g p => .inl (g, p)
    | mutation g p g' p' => .inr (.inl (g, p, g', p'))
    | death g p => .inr (.inr (.inl (g, p)))
    | kill z g p => .inr (.inr (.inr (.inl (z, g, p))))
    | switch g p p' => .inr (.inr (.inr (.inr (.inl (g, p, p')))))
    | tcellBirth z => .inr (.inr (.inr (.inr (.inr (.inl z)))))
    | tcellDeath z => .inr (.inr (.inr (.inr (.inr (.inr (.inl z))))))
    | stimulation z g p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (z, g, p))))))))
    | decay w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr w)))))))
  invFun
    | .inl (g, p) => birth g p
    | .inr (.inl (g, p, g', p')) => mutation g p g' p'
    | .inr (.inr (.inl (g, p))) => death g p
    | .inr (.inr (.inr (.inl (z, g, p)))) => kill z g p
    | .inr (.inr (.inr (.inr (.inl (g, p, p'))))) => switch g p p'
    | .inr (.inr (.inr (.inr (.inr (.inl z))))) => tcellBirth z
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl z)))))) => tcellDeath z
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (z, g, p)))))))) => stimulation z g p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr w))))))) => decay w
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨g, p⟩ | ⟨g, p, g', p'⟩ | ⟨g, p⟩ | ⟨z, g, p⟩ | ⟨g, p, p'⟩ | z | z |
      ⟨z, g, p⟩ | w <;> rfl

instance [Fintype G] [Fintype P] [Fintype Z] [Fintype W] : Fintype (Event G P Z W) :=
  Fintype.ofEquiv _ equivSum.symm

theorem sum_eq [Fintype G] [Fintype P] [Fintype Z] [Fintype W] {M : Type*} [AddCommMonoid M]
    (f : Event G P Z W → M) :
    ∑ r, f r = ∑ g, ∑ p, f (birth g p) + ∑ g, ∑ p, ∑ g', ∑ p', f (mutation g p g' p') +
      ∑ g, ∑ p, f (death g p) + ∑ z, ∑ g, ∑ p, f (kill z g p) +
      ∑ g, ∑ p, ∑ p', f (switch g p p') + ∑ z, f (tcellBirth z) + ∑ z, f (tcellDeath z) +
      ∑ z, ∑ g, ∑ p, f (stimulation z g p) + ∑ w, f (decay w) := by
  rw [← equivSum.symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  rfl

end Event

/-! ### Parameters and rates -/

/-- **Parameters of the immunotherapy model**. For cancer cells: natural birth and death rates
`b(p)`, `d(p)`; competition kernels `c(p, p̃)` (raising the death rate) and `c_b(p, p̃)`
(lowering the birth rate); the therapy kernel `t(z, p)` and the numbers `ℓ^kill_w(z, p)` of
cytokines released per killing; natural and cytokine-induced switch kernels `s^g(p, p̃)` and
`s^g_w(p, p̃)`; mutation probabilities `μ_g` and the mutant-type kernel `m((g, p), (g̃, p̃))`.
For T cells: natural birth and death rates `b(z)`, `d(z)`, the stimulated reproduction kernel
`b(z, p)` and the numbers `ℓ^prod_w(z, p)` of cytokines released per stimulated reproduction.
For cytokines: decay rates `d(w)`.

Sign conditions: `d`, `c`, `t`, `s^g`, `s^g_w`, `m`, `b(z)`, `d(z)`, `b(z, p)` and `d(w)` are
nonnegative and `0 ≤ μ_g ≤ 1`; `b(p)` and `c_b(p, p̃)` may be any reals. The source takes every
real parameter in `ℝ₊` and `m((g, p), ·)` a probability law with `m((g, p), (g, p)) = 0`; those
conditions are not imposed here.

Source: Baar et al. (2016), Section 2.1 (numbering of the preprint arXiv:1505.00452v3). -/
structure Params (G P Z W : Type*) where
  /-- Natural birth rate `b(p)` of a cancer cell of phenotype `p`. -/
  b : P → ℝ
  /-- Natural death rate `d(p)` of a cancer cell of phenotype `p`. -/
  d : P → ℝ
  /-- Competition kernel `c(p, p̃)` (death of `p` in presence of `p̃`). -/
  c : P → P → ℝ
  /-- Birth-reducing competition kernel `c_b(p, p̃)`. -/
  cb : P → P → ℝ
  /-- Therapy kernel `t(z, p)`: killing of a cancer cell of phenotype `p` by a T cell `z`. -/
  t : Z → P → ℝ
  /-- Number `ℓ^kill_w(z, p)` of cytokines `w` released when a T cell `z` kills a cell `p`. -/
  lkill : W → Z → P → ℕ
  /-- Natural switch kernel `s^g(p, p̃)`. -/
  s : G → P → P → ℝ
  /-- Cytokine-induced switch kernel `s^g_w(p, p̃)`. -/
  sw : G → W → P → P → ℝ
  /-- Mutation probability `μ_g` of a birth of a cancer cell of genotype `g`. -/
  μ : G → ℝ
  /-- Mutant-type kernel `m((g, p), (g̃, p̃))`, written `m g p g̃ p̃`. -/
  m : G → P → G → P → ℝ
  /-- Natural birth rate `b(z)` of a T cell of type `z`. -/
  bT : Z → ℝ
  /-- Natural death rate `d(z)` of a T cell of type `z`. -/
  dT : Z → ℝ
  /-- Reproduction kernel `b(z, p)` of a T cell `z` stimulated by a cancer cell `p`. -/
  bTP : Z → P → ℝ
  /-- Number `ℓ^prod_w(z, p)` of cytokines `w` released at a stimulated reproduction. -/
  lprod : W → Z → P → ℕ
  /-- Decay rate `d(w)` of a cytokine of type `w`. -/
  dW : W → ℝ
  d_nonneg : ∀ p, 0 ≤ d p
  c_nonneg : ∀ p p', 0 ≤ c p p'
  t_nonneg : ∀ z p, 0 ≤ t z p
  s_nonneg : ∀ g p p', 0 ≤ s g p p'
  sw_nonneg : ∀ g w p p', 0 ≤ sw g w p p'
  μ_nonneg : ∀ g, 0 ≤ μ g
  μ_le_one : ∀ g, μ g ≤ 1
  m_nonneg : ∀ g p g' p', 0 ≤ m g p g' p'
  bT_nonneg : ∀ z, 0 ≤ bT z
  dT_nonneg : ∀ z, 0 ≤ dT z
  bTP_nonneg : ∀ z p, 0 ≤ bTP z p
  dW_nonneg : ∀ w, 0 ≤ dW w

namespace Params

variable (M : Params G P Z W)

section Rates

variable [Fintype G] [Fintype P] [Fintype W]

/-- **Competition-reduced birth rate of a cancer cell**: for a cancer cell of phenotype `p` at
the rescaled abundances `n`, the rate `b(p) - ∑_{(g̃, p̃)} c_b(p, p̃) n_{(g̃, p̃)}`.

Source: Baar et al. (2016), Section 2.2 (numbering of the preprint arXiv:1505.00452v3). -/
noncomputable def netBirth (n : Trait G P Z W → ℝ) (p : P) : ℝ :=
  M.b p - ∑ g', ∑ p', M.cb p p' * n (.cancer g' p')

/-- **Event rate functions of the immunotherapy model**: the rates `β_r(n)` of the events at
rescaled abundances `n`, with `⌊a⌋₊ = max a 0`, `⌊a⌋₋ = max (-a) 0` and `a(p) = netBirth M n p`:

* `birth g p`: `(1 - μ_g) ⌊a(p)⌋₊ n_{(g,p)}`;
* `mutation g p g' p'`: `μ_g m((g, p), (g', p')) ⌊a(p)⌋₊ n_{(g,p)}`;
* `death g p`: `(d(p) + ∑_{(g̃,p̃)} c(p, p̃) n_{(g̃,p̃)} + ⌊a(p)⌋₋) n_{(g,p)}`;
* `kill z g p`: `t(z, p) n_z n_{(g,p)}`;
* `switch g p p'`: `(s^g(p, p') + ∑_w s^g_w(p, p') n_w) n_{(g,p)}`;
* `tcellBirth z`: `b(z) n_z`; `tcellDeath z`: `d(z) n_z`;
* `stimulation z g p`: `b(z, p) n_{(g,p)} n_z`; `decay w`: `d(w) n_w`.

Source: Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint
arXiv:1505.00452v3). -/
noncomputable def rate : Event G P Z W → (Trait G P Z W → ℝ) → ℝ
  | .birth g p, n => (1 - M.μ g) * max (M.netBirth n p) 0 * n (.cancer g p)
  | .mutation g p g' p', n =>
      M.μ g * M.m g p g' p' * max (M.netBirth n p) 0 * n (.cancer g p)
  | .death g p, n =>
      (M.d p + ∑ g', ∑ p', M.c p p' * n (.cancer g' p') + max (-M.netBirth n p) 0) *
        n (.cancer g p)
  | .kill z g p, n => M.t z p * n (.tcell z) * n (.cancer g p)
  | .switch g p p', n => (M.s g p p' + ∑ w, M.sw g w p p' * n (.cytokine w)) * n (.cancer g p)
  | .tcellBirth z, n => M.bT z * n (.tcell z)
  | .tcellDeath z, n => M.dT z * n (.tcell z)
  | .stimulation z g p, n => M.bTP z p * n (.cancer g p) * n (.tcell z)
  | .decay w, n => M.dW w * n (.cytokine w)

theorem rate_nonneg (r : Event G P Z W) {n : Trait G P Z W → ℝ} (hn : ∀ i, 0 ≤ n i) :
    0 ≤ M.rate r n := by
  cases r with
  | birth g p =>
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (M.μ_le_one g)) (le_max_right _ _)) (hn _)
  | mutation g p g' p' =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (M.μ_nonneg g) (M.m_nonneg g p g' p'))
      (le_max_right _ _)) (hn _)
  | death g p =>
    exact mul_nonneg (add_nonneg (add_nonneg (M.d_nonneg p) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (M.c_nonneg _ _) (hn _))) (le_max_right _ _))
      (hn _)
  | kill z g p => exact mul_nonneg (mul_nonneg (M.t_nonneg z p) (hn _)) (hn _)
  | switch g p p' =>
    exact mul_nonneg (add_nonneg (M.s_nonneg g p p') (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (M.sw_nonneg _ _ _ _) (hn _))) (hn _)
  | tcellBirth z => exact mul_nonneg (M.bT_nonneg z) (hn _)
  | tcellDeath z => exact mul_nonneg (M.dT_nonneg z) (hn _)
  | stimulation z g p => exact mul_nonneg (mul_nonneg (M.bTP_nonneg z p) (hn _)) (hn _)
  | decay w => exact mul_nonneg (M.dW_nonneg w) (hn _)

/-- **Event rates of the immunotherapy model at a given scale**: at scale `K` and count vector
`n`, the rate of event `r` is `K β_r(n / K)` (`rate`), as in the generator (2.3) with
`η = n / K`. At `K = 0` the rescaled vector `n / 0` is `0` (Lean's division convention).

Source: Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint
arXiv:1505.00452v3). -/
noncomputable def countRate (K : ℕ) (r : Event G P Z W) (n : Trait G P Z W → ℕ) : ℝ :=
  K * M.rate r (StochasticCRNLLN.scaled K n)

end Rates

section Network

variable [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]

def unit (a : Trait G P Z W) : Trait G P Z W → ℕ := fun i => if i = a then 1 else 0

def release (ℓ : W → Z → P → ℕ) (z : Z) (p : P) : Trait G P Z W → ℕ
  | .cytokine w => ℓ w z p
  | .cancer _ _ => 0
  | .tcell _ => 0

/-- **Reaction network of the immunotherapy model**: for each event, the individuals it consumes
(`src`) and those present after it (`prod`), as count vectors over the traits.

* `birth g p`: `(g, p) → 2 (g, p)`; `mutation g p g' p'`: `(g, p) → (g, p) + (g', p')`;
* `death g p`: `(g, p) → ∅`; `kill z g p`: `(g, p) + z → z + ∑_w ℓ^kill_w(z, p) w`;
* `switch g p p'`: `(g, p) → (g, p')`;
* `tcellBirth z`: `z → 2 z`; `tcellDeath z`: `z → ∅`;
* `stimulation z g p`: `z + (g, p) → 2 z + (g, p) + ∑_w ℓ^prod_w(z, p) w`;
* `decay w`: `w → ∅`.

Source: Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint
arXiv:1505.00452v3). -/
def network : ComplexBalanced.ReactionNetwork (Trait G P Z W) (Event G P Z W) where
  src
    | .birth g p => unit (.cancer g p)
    | .mutation g p _ _ => unit (.cancer g p)
    | .death g p => unit (.cancer g p)
    | .kill z g p => unit (.cancer g p) + unit (.tcell z)
    | .switch g p _ => unit (.cancer g p)
    | .tcellBirth z => unit (.tcell z)
    | .tcellDeath z => unit (.tcell z)
    | .stimulation z g p => unit (.tcell z) + unit (.cancer g p)
    | .decay w => unit (.cytokine w)
  prod
    | .birth g p => 2 • unit (.cancer g p)
    | .mutation g p g' p' => unit (.cancer g p) + unit (.cancer g' p')
    | .death _ _ => 0
    | .kill z _ p => unit (.tcell z) + release M.lkill z p
    | .switch g _ p' => unit (.cancer g p')
    | .tcellBirth z => 2 • unit (.tcell z)
    | .tcellDeath _ => 0
    | .stimulation z g p => 2 • unit (.tcell z) + unit (.cancer g p) + release M.lprod z p
    | .decay _ => 0

private theorem unit_le_iff {a : Trait G P Z W} {n : Trait G P Z W → ℕ} :
    unit a ≤ n ↔ 1 ≤ n a := by
  constructor
  · intro h
    simpa [unit] using h a
  · intro h i
    by_cases hi : i = a
    · subst hi
      simpa [unit] using h
    · simp [unit, hi]

private theorem unit_add_unit_le_iff {a a' : Trait G P Z W} (haa : a ≠ a')
    {n : Trait G P Z W → ℕ} : unit a + unit a' ≤ n ↔ 1 ≤ n a ∧ 1 ≤ n a' := by
  constructor
  · intro h
    have h1 := h a
    have h2 := h a'
    simp only [Pi.add_apply, unit, haa, Ne.symm haa, ↓reduceIte] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩ i
    simp only [Pi.add_apply, unit]
    by_cases hi : i = a
    · subst hi
      simp [haa, h1]
    · by_cases hi' : i = a'
      · subst hi'
        simp [hi, h2]
      · simp [hi, hi']

private def jumpVec : Event G P Z W → Trait G P Z W → ℝ
  | .birth g p, .cancer g' p' => if g' = g ∧ p' = p then 1 else 0
  | .birth _ _, .tcell _ => 0
  | .birth _ _, .cytokine _ => 0
  | .mutation _ _ g₁ p₁, .cancer g' p' => if g' = g₁ ∧ p' = p₁ then 1 else 0
  | .mutation .., .tcell _ => 0
  | .mutation .., .cytokine _ => 0
  | .death g p, .cancer g' p' => if g' = g ∧ p' = p then -1 else 0
  | .death .., .tcell _ => 0
  | .death .., .cytokine _ => 0
  | .kill _ g p, .cancer g' p' => if g' = g ∧ p' = p then -1 else 0
  | .kill .., .tcell _ => 0
  | .kill z _ p, .cytokine w => M.lkill w z p
  | .switch g p p₁, .cancer g' p' =>
      (if g' = g ∧ p' = p₁ then 1 else 0) - (if g' = g ∧ p' = p then 1 else 0)
  | .switch .., .tcell _ => 0
  | .switch .., .cytokine _ => 0
  | .tcellBirth _, .cancer .. => 0
  | .tcellBirth z, .tcell z' => if z' = z then 1 else 0
  | .tcellBirth _, .cytokine _ => 0
  | .tcellDeath _, .cancer .. => 0
  | .tcellDeath z, .tcell z' => if z' = z then -1 else 0
  | .tcellDeath _, .cytokine _ => 0
  | .stimulation .., .cancer .. => 0
  | .stimulation z _ _, .tcell z' => if z' = z then 1 else 0
  | .stimulation z _ p, .cytokine w => M.lprod w z p
  | .decay _, .cancer .. => 0
  | .decay _, .tcell _ => 0
  | .decay w, .cytokine w' => if w' = w then -1 else 0

private theorem reactionVector_eq (r : Event G P Z W) (i : Trait G P Z W) :
    StochasticCRNLLN.reactionVector M.network r i = M.jumpVec r i := by
  cases r <;> cases i <;>
    simp [StochasticCRNLLN.reactionVector, network, unit, release, jumpVec] <;>
    split_ifs <;> norm_num

private def cancerJump : Event G P Z W → ℝ
  | .birth .. => 1
  | .mutation .. => 1
  | .death .. => -1
  | .kill .. => -1
  | .switch .. => 0
  | .tcellBirth _ => 0
  | .tcellDeath _ => 0
  | .stimulation .. => 0
  | .decay _ => 0

private theorem sum_jumpVec_cancer [Fintype G] [Fintype P] (r : Event G P Z W) :
    ∑ g, ∑ p, M.jumpVec r (.cancer g p) = cancerJump r := by
  cases r <;>
    simp only [jumpVec, cancerJump, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_sub_distrib, sub_self]

end Network

private theorem scaled_eq_zero {K : ℕ} {n : Trait G P Z W → ℕ} {i : Trait G P Z W}
    (h : n i = 0) : StochasticCRNLLN.scaled K n i = 0 := by
  simp [StochasticCRNLLN.scaled, h]

section Chain

variable [Fintype G] [Fintype P] [Fintype W]
variable [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]

/-- **Stochastic immunotherapy model at a given scale**: at scale `K`, the stochastic reaction
network on the count vectors `n : Trait → ℕ` with reaction network `network` and event rates
`countRate M K r n = K β_r(n / K)`.

Source: Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint
arXiv:1505.00452v3). -/
noncomputable def chain (K : ℕ) : StochasticCRNNonExplosion.StochasticCRN (Trait G P Z W)
    (Event G P Z W) where
  network := M.network
  propensity := M.countRate K
  propensity_nonneg r n :=
    mul_nonneg (Nat.cast_nonneg K) (M.rate_nonneg r fun _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  propensity_eq_zero r n h := by
    have one_le : ∀ {k : ℕ}, ¬ 1 ≤ k → k = 0 := fun hk => by omega
    cases r with
    | birth g p =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | mutation g p g' p' =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | death g p =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | kill z g p =>
      have h' : ¬ (1 ≤ n (.cancer g p) ∧ 1 ≤ n (.tcell z)) := fun hk =>
        h ((unit_add_unit_le_iff (by simp)).2 hk)
      rcases not_and_or.1 h' with hk | hk
      · simp [countRate, rate, scaled_eq_zero (one_le hk)]
      · simp [countRate, rate, scaled_eq_zero (one_le hk)]
    | switch g p p' =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | tcellBirth z =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | tcellDeath z =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]
    | stimulation z g p =>
      have h' : ¬ (1 ≤ n (.tcell z) ∧ 1 ≤ n (.cancer g p)) := fun hk =>
        h ((unit_add_unit_le_iff (by simp)).2 hk)
      rcases not_and_or.1 h' with hk | hk
      · simp [countRate, rate, scaled_eq_zero (one_le hk)]
      · simp [countRate, rate, scaled_eq_zero (one_le hk)]
    | decay w =>
      have h0 := one_le fun hk => h (unit_le_iff.2 hk)
      simp [countRate, rate, scaled_eq_zero h0]

end Chain

/-! ### The deterministic system -/

section Field

variable [Fintype G] [Fintype P] [Fintype Z] [Fintype W]

/-- **Vector field of the immunotherapy limit system**: the right-hand side of the quadratic
system of the large-population limit at rescaled abundances `n`, with `a(p) = netBirth M n p`,
`⌊a⌋₊ = max a 0` and `⌊a⌋₋ = max (-a) 0`.

* At a cancer type `(g, p)`:
  `n_{(g,p)} ((1 - μ_g) ⌊a(p)⌋₊ - ⌊a(p)⌋₋ - d(p) - ∑_{(g̃,p̃)} c(p, p̃) n_{(g̃,p̃)} -`
  `∑_z t(z, p) n_z - ∑_{p̃} (s^g(p, p̃) + ∑_w s^g_w(p, p̃) n_w)) +`
  `∑_{p̃} n_{(g,p̃)} (s^g(p̃, p) + ∑_w s^g_w(p̃, p) n_w) +`
  `∑_{(g̃,p̃)} n_{(g̃,p̃)} μ_{g̃} m((g̃, p̃), (g, p)) ⌊a(p̃)⌋₊`.
* At a T-cell type `z`: `n_z (b(z) - d(z) + ∑_{(g,p)} b(z, p) n_{(g,p)})`.
* At a cytokine type `w`:
  `-n_w d(w) + ∑_{(g,p)} n_{(g,p)} ∑_z (ℓ^kill_w(z, p) t(z, p) + ℓ^prod_w(z, p) b(z, p)) n_z`.

Source: Baar et al. (2016), Section 2.3, the system of Proposition 1, the source's
Equations (2.4) (numbering of the preprint arXiv:1505.00452v3). -/
noncomputable def sourceField (n : Trait G P Z W → ℝ) : Trait G P Z W → ℝ
  | .cancer g p =>
      n (.cancer g p) * ((1 - M.μ g) * max (M.netBirth n p) 0 - max (-M.netBirth n p) 0 - M.d p
        - ∑ g', ∑ p', M.c p p' * n (.cancer g' p') - ∑ z, M.t z p * n (.tcell z)
        - ∑ p', (M.s g p p' + ∑ w, M.sw g w p p' * n (.cytokine w)))
      + ∑ p', n (.cancer g p') * (M.s g p' p + ∑ w, M.sw g w p' p * n (.cytokine w))
      + ∑ g', ∑ p', n (.cancer g' p') * (M.μ g' * M.m g' p' g p * max (M.netBirth n p') 0)
  | .tcell z => n (.tcell z) * (M.bT z - M.dT z + ∑ g, ∑ p, M.bTP z p * n (.cancer g p))
  | .cytokine w => -n (.cytokine w) * M.dW w + ∑ g, ∑ p, n (.cancer g p) *
      ∑ z, ((M.lkill w z p : ℝ) * M.t z p + (M.lprod w z p : ℝ) * M.bTP z p) * n (.tcell z)

/-- **Solution of the immunotherapy limit system**: at every time `t ≥ 0` each coordinate of
`x` has the two-sided derivative `sourceField M (x t)`. At `t = 0` the derivative is two-sided,
so `x` is also constrained at negative times near `0`.

Source: Baar et al. (2016), Section 2.3, Proposition 1 (numbering of the preprint
arXiv:1505.00452v3). -/
def IsSolution (x : ℝ → Trait G P Z W → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun τ => x τ i) (M.sourceField (x t) i) t

section Dec

variable [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]

/-- **Mean drift of the immunotherapy event rates.** For every vector of rescaled abundances `n`
and every trait `i`, summing over the events the rate `β_r(n)` (`rate`) times the `i`-th
coordinate of the jump `prod r - src r` of the reaction network (`network`) gives the `i`-th
coordinate of the vector field of the limit system:
`∑_r β_r(n) (prod r - src r)_i = sourceField M n i`.

Source: Baar et al. (2016), Section 2.2, generator (2.3), and Section 2.3, the system of
Proposition 1 (numbering of the preprint arXiv:1505.00452v3). -/
theorem drift_eq (n : Trait G P Z W → ℝ) (i : Trait G P Z W) :
    ∑ r, M.rate r n * StochasticCRNLLN.reactionVector M.network r i = M.sourceField n i := by
  have hcomm : ∀ F : Z → G → P → ℝ, ∑ z, ∑ g, ∑ p, F z g p = ∑ g, ∑ p, ∑ z, F z g p :=
    fun F => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [M.reactionVector_eq]
  rw [Event.sum_eq]
  cases i with
  | cancer g p =>
    simp only [jumpVec, mul_ite, mul_one, mul_zero, mul_neg, mul_sub, ite_and,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib, add_zero,
      sourceField, rate]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, mul_add, add_mul, sub_mul,
      Finset.sum_add_distrib]
    simp only [mul_comm, mul_assoc, mul_left_comm]
    ring
  | tcell z =>
    simp only [jumpVec, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_irrel,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
      zero_add, sourceField, rate]
    simp only [Finset.mul_sum, mul_sub, mul_add]
    simp only [mul_comm, mul_left_comm]
    ring
  | cytokine w =>
    simp only [jumpVec, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, sourceField, rate,
      hcomm]
    simp only [Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
    simp only [mul_comm, mul_assoc, mul_left_comm]
    ring

private theorem sourceField_eq_sum (n : Trait G P Z W → ℝ) :
    M.sourceField n =
      ∑ r, M.rate r n • fun i => StochasticCRNLLN.reactionVector M.network r i := by
  funext i
  rw [← M.drift_eq n i, Finset.sum_apply]
  simp [smul_eq_mul]

variable {M} in
/-- **Limit-system solutions solve the reaction-network mean-field equation.** If `x` is a
solution of the immunotherapy limit system (`IsSolution`), then `x` solves the mean-field
equation `x' = ∑_r β_r(x) (prod r - src r)` of `StochasticCRNLLN` for the reaction network
`network` and the rate functions `rate`.

Source: Baar et al. (2016), Section 2.3, Proposition 1 and the generator (2.3) (numbering of the
preprint arXiv:1505.00452v3). -/
theorem IsSolution.toCRN {x : ℝ → Trait G P Z W → ℝ} (hx : M.IsSolution x) :
    StochasticCRNLLN.IsSolution M.network M.rate x where
  hasDerivAt t ht i := by
    rw [M.drift_eq]
    exact hx t ht i

end Dec

/-! ### Regularity -/

private theorem ll_mul {E : Type*} [PseudoEMetricSpace E] {f g : E → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz fun x => f x * g x :=
  ((contDiff_mul : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 * q.2).locallyLipschitz).comp
    (hf.prodMk hg)

private theorem ll_sum {E ι F : Type*} [PseudoEMetricSpace E] [SeminormedAddCommGroup F]
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (0 : F)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hf a).add ih

/-- **Local Lipschitz continuity of the immunotherapy event rates.** For every event `r`, the
rate function `n ↦ β_r(n)` (`rate`) is locally Lipschitz on `Trait → ℝ`.

Source: Baar et al. (2016), Section 2.2, generator (2.3), for the rates (numbering of the
preprint arXiv:1505.00452v3). -/
theorem locallyLipschitz_rate (r : Event G P Z W) : LocallyLipschitz (M.rate r) := by
  have hc : ∀ i, LocallyLipschitz fun n : Trait G P Z W → ℝ => n i := fun i =>
    (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ => n i by fun_prop).locallyLipschitz
  have hnb : ∀ p, ContDiff ℝ 1 fun n : Trait G P Z W → ℝ => M.netBirth n p := fun p => by
    unfold netBirth
    fun_prop
  cases r with
  | birth g p =>
    exact ll_mul (ll_mul (LocallyLipschitz.const _) ((hnb p).locallyLipschitz.max_const 0))
      (hc _)
  | mutation g p g' p' =>
    exact ll_mul (ll_mul (LocallyLipschitz.const _) ((hnb p).locallyLipschitz.max_const 0))
      (hc _)
  | death g p =>
    have h1 : ContDiff ℝ 1 fun n : Trait G P Z W → ℝ =>
        M.d p + ∑ g', ∑ p', M.c p p' * n (.cancer g' p') := by fun_prop
    exact ll_mul (h1.locallyLipschitz.add ((hnb p).neg.locallyLipschitz.max_const 0)) (hc _)
  | kill z g p =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ =>
      M.t z p * n (.tcell z) * n (.cancer g p) by fun_prop).locallyLipschitz
  | switch g p p' =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ =>
      (M.s g p p' + ∑ w, M.sw g w p p' * n (.cytokine w)) * n (.cancer g p) by
        fun_prop).locallyLipschitz
  | tcellBirth z =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ => M.bT z * n (.tcell z) by
      fun_prop).locallyLipschitz
  | tcellDeath z =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ => M.dT z * n (.tcell z) by
      fun_prop).locallyLipschitz
  | stimulation z g p =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ =>
      M.bTP z p * n (.cancer g p) * n (.tcell z) by fun_prop).locallyLipschitz
  | decay w =>
    exact (show ContDiff ℝ 1 fun n : Trait G P Z W → ℝ => M.dW w * n (.cytokine w) by
      fun_prop).locallyLipschitz

private theorem locallyLipschitz_sourceField : LocallyLipschitz M.sourceField := by
  classical
  have h : M.sourceField =
      fun n => ∑ r, M.rate r n • fun i => StochasticCRNLLN.reactionVector M.network r i :=
    funext M.sourceField_eq_sum
  rw [h]
  exact ll_sum _ fun r =>
    ((show ContDiff ℝ 1 fun a : ℝ =>
      a • fun i => StochasticCRNLLN.reactionVector M.network r i by fun_prop).locallyLipschitz).comp
      (M.locallyLipschitz_rate r)

/-! ### Uniqueness, nonnegativity and global existence -/

variable {M} in
/-- **Uniqueness of solutions of the immunotherapy limit system.** If `x` and `y` are solutions
of the system of Proposition 1 (`IsSolution`) with the same value at `t = 0`, then `x t = y t`
for every `t ≥ 0`.

Source: Baar et al. (2016), Section 2.3, Proposition 1 ("the unique solution"; numbering of the
preprint arXiv:1505.00452v3). -/
theorem IsSolution.eq_of_eq {x y : ℝ → Trait G P Z W → ℝ} (hx : M.IsSolution x)
    (hy : M.IsSolution y) (h0 : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have hF := M.locallyLipschitz_sourceField
  have hx' : ∀ s, 0 ≤ s → HasDerivAt x (M.sourceField (x s)) s := fun s hs =>
    hasDerivAt_pi.2 (hx s hs)
  have hy' : ∀ s, 0 ≤ s → HasDerivAt y (M.sourceField (y s)) s := fun s hs =>
    hasDerivAt_pi.2 (hy s hs)
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs =>
    (hx' s hs.1).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs =>
    (hy' s hs.1).continuousAt.continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Trait G P Z W → ℝ) (max Rx Ry)) hF.locallyLipschitzOn
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => M.sourceField)
    (s := fun _ => Metric.closedBall 0 (max Rx Ry)) (K := L) (fun _ _ => hL) hxc
    (fun s hs => (hx' s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hRx s (Ico_subset_Icc_self hs)).trans
      (le_max_left _ _)))
    hyc (fun s hs => (hy' s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hRy s (Ico_subset_Icc_self hs)).trans
      (le_max_right _ _))) h0
  exact this ⟨ht, le_rfl⟩

private theorem sourceField_nonneg_of_eq_zero {y : Trait G P Z W → ℝ} (hy : ∀ s, 0 ≤ y s)
    (i : Trait G P Z W) (hi : y i = 0) : 0 ≤ M.sourceField y i := by
  cases i with
  | cancer g p =>
    simp only [sourceField, hi, zero_mul, zero_add]
    exact add_nonneg (Finset.sum_nonneg fun p' _ => mul_nonneg (hy _)
      (add_nonneg (M.s_nonneg _ _ _) (Finset.sum_nonneg fun w _ =>
        mul_nonneg (M.sw_nonneg _ _ _ _) (hy _))))
      (Finset.sum_nonneg fun g' _ => Finset.sum_nonneg fun p' _ => mul_nonneg (hy _)
        (mul_nonneg (mul_nonneg (M.μ_nonneg _) (M.m_nonneg _ _ _ _)) (le_max_right _ _)))
  | tcell z => simp [sourceField, hi]
  | cytokine w =>
    simp only [sourceField, hi, neg_zero, zero_mul, zero_add]
    exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun p _ => mul_nonneg (hy _)
      (Finset.sum_nonneg fun z _ => mul_nonneg (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (M.t_nonneg _ _))
        (mul_nonneg (Nat.cast_nonneg _) (M.bTP_nonneg _ _))) (hy _))

/-- The growth constant `∑_{(g,p)} ⌊b(p)⌋₊ (1 + ∑_{(g',p')} m((g, p), (g', p')))` of the total
cancer population. -/
private noncomputable def growthConst : ℝ :=
  ∑ g, ∑ p, max (M.b p) 0 * (1 + ∑ g', ∑ p', M.m g p g' p')

omit [Fintype Z] [Fintype W] in
private theorem growthConst_nonneg : 0 ≤ M.growthConst :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      M.m_nonneg _ _ _ _))

private theorem cancer_deriv_le (hcb : ∀ p p', 0 ≤ M.cb p p') {y : Trait G P Z W → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    ∑ g, ∑ p, M.sourceField y (.cancer g p) ≤ M.growthConst * ∑ g, ∑ p, y (.cancer g p) := by
  classical
  have h1 : ∑ g, ∑ p, M.sourceField y (.cancer g p) = ∑ r, M.rate r y * cancerJump r := by
    calc ∑ g, ∑ p, M.sourceField y (.cancer g p)
        = ∑ g, ∑ p, ∑ r, M.rate r y * M.jumpVec r (.cancer g p) := by
          simp only [← M.drift_eq, M.reactionVector_eq]
      _ = ∑ r, ∑ g, ∑ p, M.rate r y * M.jumpVec r (.cancer g p) :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ r, M.rate r y * cancerJump r := by
          simp only [← Finset.mul_sum, M.sum_jumpVec_cancer]
  rw [h1, Event.sum_eq]
  simp only [cancerJump, mul_one, mul_neg, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib]
  have hd : 0 ≤ ∑ g, ∑ p, M.rate (.death g p) y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => M.rate_nonneg _ hy
  have hk : 0 ≤ ∑ z, ∑ g, ∑ p, M.rate (.kill z g p) y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      M.rate_nonneg _ hy
  have key : ∑ g, ∑ p, M.rate (.birth g p) y +
      ∑ g, ∑ p, ∑ g', ∑ p', M.rate (.mutation g p g' p') y ≤
        M.growthConst * ∑ g, ∑ p, y (.cancer g p) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hnb : max (M.netBirth y p) 0 ≤ max (M.b p) 0 :=
      max_le_max (sub_le_self _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hcb _ _) (hy _))) le_rfl
    have hmax : 0 ≤ max (M.netBirth y p) 0 := le_max_right _ _
    have hb : M.rate (.birth g p) y ≤ max (M.b p) 0 * y (.cancer g p) := by
      simp only [rate]
      have : (1 - M.μ g) * max (M.netBirth y p) 0 ≤ max (M.b p) 0 := by
        nlinarith [M.μ_nonneg g, M.μ_le_one g]
      exact mul_le_mul_of_nonneg_right this (hy _)
    have hm : ∀ g' p', M.rate (.mutation g p g' p') y ≤
        max (M.b p) 0 * y (.cancer g p) * M.m g p g' p' := fun g' p' => by
      simp only [rate]
      have h2 := M.m_nonneg g p g' p'
      have h3 := hy (.cancer g p)
      have : M.μ g * M.m g p g' p' * max (M.netBirth y p) 0 ≤ M.m g p g' p' * max (M.b p) 0 := by
        have h4 : M.μ g * max (M.netBirth y p) 0 ≤ max (M.b p) 0 := by
          nlinarith [M.μ_nonneg g, M.μ_le_one g]
        nlinarith
      nlinarith
    have hκ : max (M.b p) 0 * (1 + ∑ g', ∑ p', M.m g p g' p') ≤ M.growthConst := by
      unfold growthConst
      refine (Finset.single_le_sum (f := fun p => max (M.b p) 0 *
        (1 + ∑ g', ∑ p', M.m g p g' p')) (fun p _ => mul_nonneg (le_max_right _ _)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            M.m_nonneg _ _ _ _))) (Finset.mem_univ p)).trans ?_
      exact Finset.single_le_sum (f := fun g => ∑ p, max (M.b p) 0 *
        (1 + ∑ g', ∑ p', M.m g p g' p')) (fun g _ => Finset.sum_nonneg fun p _ =>
          mul_nonneg (le_max_right _ _) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => M.m_nonneg _ _ _ _))) (Finset.mem_univ g)
    calc M.rate (.birth g p) y + ∑ g', ∑ p', M.rate (.mutation g p g' p') y
        ≤ max (M.b p) 0 * y (.cancer g p) +
            ∑ g', ∑ p', max (M.b p) 0 * y (.cancer g p) * M.m g p g' p' :=
          add_le_add hb (Finset.sum_le_sum fun g' _ => Finset.sum_le_sum fun p' _ => hm g' p')
      _ = max (M.b p) 0 * (1 + ∑ g', ∑ p', M.m g p g' p') * y (.cancer g p) := by
          simp only [← Finset.mul_sum]
          ring
      _ ≤ M.growthConst * y (.cancer g p) := mul_le_mul_of_nonneg_right hκ (hy _)
  linarith

private theorem tcell_deriv_le {y : Trait G P Z W → ℝ} (hy : ∀ i, 0 ≤ y i) (z : Z) :
    M.sourceField y (.tcell z) ≤
      (M.bT z + (∑ z', ∑ p, M.bTP z' p) * ∑ g, ∑ p, y (.cancer g p)) * y (.tcell z) := by
  simp only [sourceField]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hy _)
  have hB : ∀ p, M.bTP z p ≤ ∑ z', ∑ p, M.bTP z' p := fun p =>
    (Finset.single_le_sum (f := fun p => M.bTP z p) (fun _ _ => M.bTP_nonneg _ _)
      (Finset.mem_univ p)).trans (Finset.single_le_sum (f := fun z' => ∑ p, M.bTP z' p)
        (fun _ _ => Finset.sum_nonneg fun _ _ => M.bTP_nonneg _ _) (Finset.mem_univ z))
  have : ∑ g, ∑ p, M.bTP z p * y (.cancer g p) ≤
      (∑ z', ∑ p, M.bTP z' p) * ∑ g, ∑ p, y (.cancer g p) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hB p) (hy _)
  linarith [M.dT_nonneg z]

private theorem cytokine_deriv_le {y : Trait G P Z W → ℝ} (hy : ∀ i, 0 ≤ y i) (w : W) :
    M.sourceField y (.cytokine w) ≤
      (∑ w', ∑ z, ∑ p, ((M.lkill w' z p : ℝ) * M.t z p + (M.lprod w' z p : ℝ) * M.bTP z p)) *
        (∑ z, y (.tcell z)) * ∑ g, ∑ p, y (.cancer g p) := by
  set Λ := ∑ w', ∑ z, ∑ p, ((M.lkill w' z p : ℝ) * M.t z p + (M.lprod w' z p : ℝ) * M.bTP z p)
  have hterm : ∀ z p, 0 ≤ (M.lkill w z p : ℝ) * M.t z p + (M.lprod w z p : ℝ) * M.bTP z p :=
    fun z p => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (M.t_nonneg _ _))
      (mul_nonneg (Nat.cast_nonneg _) (M.bTP_nonneg _ _))
  have hL : ∀ z p, (M.lkill w z p : ℝ) * M.t z p + (M.lprod w z p : ℝ) * M.bTP z p ≤ Λ :=
    fun z p => by
      refine (Finset.single_le_sum (f := fun p => (M.lkill w z p : ℝ) * M.t z p +
        (M.lprod w z p : ℝ) * M.bTP z p) (fun p _ => hterm z p) (Finset.mem_univ p)).trans ?_
      refine (Finset.single_le_sum (f := fun z => ∑ p, ((M.lkill w z p : ℝ) * M.t z p +
        (M.lprod w z p : ℝ) * M.bTP z p)) (fun z _ => Finset.sum_nonneg fun p _ => hterm z p)
        (Finset.mem_univ z)).trans ?_
      exact Finset.single_le_sum (f := fun w' => ∑ z, ∑ p, ((M.lkill w' z p : ℝ) * M.t z p +
        (M.lprod w' z p : ℝ) * M.bTP z p)) (fun w' _ => Finset.sum_nonneg fun z _ =>
          Finset.sum_nonneg fun p _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (M.t_nonneg _ _)) (mul_nonneg (Nat.cast_nonneg _) (M.bTP_nonneg _ _)))
        (Finset.mem_univ w)
  simp only [sourceField]
  have hinner : ∀ p, ∑ z, ((M.lkill w z p : ℝ) * M.t z p + (M.lprod w z p : ℝ) * M.bTP z p) *
      y (.tcell z) ≤ Λ * ∑ z, y (.tcell z) := fun p => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hL z p) (hy _)
  have hsum : ∑ g, ∑ p, y (.cancer g p) * ∑ z, ((M.lkill w z p : ℝ) * M.t z p +
      (M.lprod w z p : ℝ) * M.bTP z p) * y (.tcell z) ≤
        Λ * (∑ z, y (.tcell z)) * ∑ g, ∑ p, y (.cancer g p) := by
    calc ∑ g, ∑ p, y (.cancer g p) * ∑ z, ((M.lkill w z p : ℝ) * M.t z p +
          (M.lprod w z p : ℝ) * M.bTP z p) * y (.tcell z)
        ≤ ∑ g, ∑ p, y (.cancer g p) * (Λ * ∑ z, y (.tcell z)) :=
          Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hinner p) (hy _)
      _ = Λ * (∑ z, y (.tcell z)) * ∑ g, ∑ p, y (.cancer g p) := by
          simp only [← Finset.sum_mul]
          ring
  have := mul_nonneg (hy (.cytokine w)) (M.dW_nonneg w)
  linarith

private theorem le_gronwall {u u' : ℝ → ℝ} {b k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hu : ∀ t ∈ Ico 0 b, HasDerivAt u (u' t) t) (hb : ∀ t ∈ Ico 0 b, u' t ≤ k * u t + ε)
    (h0 : 0 ≤ u 0) : ∀ t ∈ Ico 0 b, u t ≤ gronwallBound (u 0) k ε b := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hlim : ∀ s ∈ Ico 0 t, ∀ r, u' s < r → ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (u z - u s) < r :=
    fun s hs r hr => by
      have := (hu s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt.liminf_right_slope_le hr
      simpa [slope, smul_eq_mul] using this
  have := le_gronwallBound_of_liminf_deriv_right_le (f := u) (f' := u') (δ := u 0) (K := k)
    (ε := ε) (a := 0) (b := t)
    (fun s hs => (hu s (hsub hs)).continuousAt.continuousWithinAt) hlim le_rfl
    (fun s hs => hb s (hsub (Ico_subset_Icc_self hs))) t ⟨ht.1, le_rfl⟩
  rw [sub_zero] at this
  exact this.trans (gronwallBound_mono h0 hε hk ht.2.le)

private theorem gronwallBound_nonneg {δ k ε b : ℝ} (hδ : 0 ≤ δ) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hb : 0 ≤ b) : 0 ≤ gronwallBound δ k ε b := by
  have := gronwallBound_mono hδ hε hk hb
  rw [gronwallBound_x0] at this
  exact hδ.trans this

private theorem apriori (hcb : ∀ p p', 0 ≤ M.cb p p') {x : ℝ → Trait G P Z W → ℝ} {b : ℝ}
    (hx : ∀ t ∈ Ico 0 b, HasDerivAt x (M.sourceField (x t)) t)
    (hpos : ∀ t ∈ Ico 0 b, ∀ i, 0 ≤ x t i) :
    ∃ R, 0 ≤ R ∧ ∀ t ∈ Ico 0 b, ∀ i, x t i ≤ R := by
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.2 hb)⟩
  have h0b : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  have hco : ∀ t ∈ Ico 0 b, ∀ i, HasDerivAt (fun τ => x τ i) (M.sourceField (x t) i) t :=
    fun t ht => hasDerivAt_pi.1 (hx t ht)
  -- the cancer population
  set S : ℝ → ℝ := fun t => ∑ g, ∑ p, x t (.cancer g p) with hS
  have hSd : ∀ t ∈ Ico 0 b, HasDerivAt S (∑ g, ∑ p, M.sourceField (x t) (.cancer g p)) t :=
    fun t ht => HasDerivAt.fun_sum fun g _ => HasDerivAt.fun_sum fun p _ => hco t ht _
  have hS0 : 0 ≤ S 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    hpos 0 h0b _
  set Sb := gronwallBound (S 0) M.growthConst 0 b
  have hSb : ∀ t ∈ Ico 0 b, S t ≤ Sb := le_gronwall M.growthConst_nonneg le_rfl hSd
    (fun t ht => by simpa using M.cancer_deriv_le hcb (hpos t ht)) hS0
  have hSb0 : 0 ≤ Sb := hS0.trans (hSb 0 h0b)
  have hSnn : ∀ t ∈ Ico 0 b, 0 ≤ S t := fun t ht => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hpos t ht _
  -- the T cells
  set B := ∑ z', ∑ p, M.bTP z' p
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => M.bTP_nonneg _ _
  set Zb : Z → ℝ := fun z => gronwallBound (x 0 (.tcell z)) (M.bT z + B * Sb) 0 b
  have hZb : ∀ z, ∀ t ∈ Ico 0 b, x t (.tcell z) ≤ Zb z := fun z =>
    le_gronwall (add_nonneg (M.bT_nonneg z) (mul_nonneg hB hSb0)) le_rfl
      (fun t ht => hco t ht (.tcell z))
      (fun t ht => by
        have h1 := M.tcell_deriv_le (hpos t ht) z
        have h2 : (M.bT z + B * S t) * x t (.tcell z) ≤ (M.bT z + B * Sb) * x t (.tcell z) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hSb t ht]) (hpos t ht _)
        linarith) (hpos 0 h0b _)
  have hZb0 : ∀ z, 0 ≤ Zb z := fun z =>
    gronwallBound_nonneg (hpos 0 h0b _) (add_nonneg (M.bT_nonneg z) (mul_nonneg hB hSb0))
      le_rfl hb.le
  -- the cytokines
  set Λ := ∑ w', ∑ z, ∑ p, ((M.lkill w' z p : ℝ) * M.t z p + (M.lprod w' z p : ℝ) * M.bTP z p)
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (M.t_nonneg _ _))
      (mul_nonneg (Nat.cast_nonneg _) (M.bTP_nonneg _ _))
  set ε := Λ * (∑ z, Zb z) * Sb
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hΛ (Finset.sum_nonneg fun z _ => hZb0 z)) hSb0
  set Wb : W → ℝ := fun w => gronwallBound (x 0 (.cytokine w)) 0 ε b
  have hWb : ∀ w, ∀ t ∈ Ico 0 b, x t (.cytokine w) ≤ Wb w := fun w =>
    le_gronwall le_rfl hε (fun t ht => hco t ht (.cytokine w))
      (fun t ht => by
        have h1 := M.cytokine_deriv_le (hpos t ht) w
        have hT : ∑ z, x t (.tcell z) ≤ ∑ z, Zb z :=
          Finset.sum_le_sum fun z _ => hZb z t ht
        have hT0 : 0 ≤ ∑ z, x t (.tcell z) := Finset.sum_nonneg fun z _ => hpos t ht _
        have h2 : Λ * (∑ z, x t (.tcell z)) * S t ≤ ε :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT hΛ) (hSb t ht) (hSnn t ht)
            (mul_nonneg hΛ (Finset.sum_nonneg fun z _ => hZb0 z))
        simp only [zero_mul, zero_add]
        linarith) (hpos 0 h0b _)
  have hWb0 : ∀ w, 0 ≤ Wb w := fun w =>
    gronwallBound_nonneg (hpos 0 h0b _) le_rfl hε hb.le
  have hZs : 0 ≤ ∑ z, Zb z := Finset.sum_nonneg fun z _ => hZb0 z
  have hWs : 0 ≤ ∑ w, Wb w := Finset.sum_nonneg fun w _ => hWb0 w
  refine ⟨Sb + ∑ z, Zb z + ∑ w, Wb w, by linarith, fun t ht i => ?_⟩
  cases i with
  | cancer g p =>
    have h1 : x t (.cancer g p) ≤ S t :=
      (Finset.single_le_sum (f := fun p => x t (.cancer g p)) (fun _ _ => hpos t ht _)
        (Finset.mem_univ p)).trans (Finset.single_le_sum (f := fun g => ∑ p, x t (.cancer g p))
          (fun _ _ => Finset.sum_nonneg fun _ _ => hpos t ht _) (Finset.mem_univ g))
    linarith [hSb t ht]
  | tcell z =>
    have := Finset.single_le_sum (f := Zb) (fun z _ => hZb0 z) (Finset.mem_univ z)
    linarith [hZb z t ht]
  | cytokine w =>
    have := Finset.single_le_sum (f := Wb) (fun w _ => hWb0 w) (Finset.mem_univ w)
    linarith [hWb w t ht]

/-- **Global existence of nonnegative solutions of the immunotherapy limit system.** Suppose
that the birth-reducing competition kernel is nonnegative, `c_b(p, p̃) ≥ 0` for all phenotypes `p`
and `p̃`, and that the initial abundances `v₀` are nonnegative. Then there is a solution `x` of
the system of Proposition 1 (`IsSolution`) with `x 0 = v₀`, and `x t` is nonnegative at every
time `t ≥ 0`.

Source: Baar et al. (2016), Section 2.3, Proposition 1, whose limit is the solution of this
system with the limiting initial condition (numbering of the preprint arXiv:1505.00452v3). -/
theorem exists_isSolution (hcb : ∀ p p', 0 ≤ M.cb p p') {v₀ : Trait G P Z W → ℝ}
    (hv₀ : ∀ i, 0 ≤ v₀ i) :
    ∃ x : ℝ → Trait G P Z W → ℝ, M.IsSolution x ∧ x 0 = v₀ ∧ ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := by
  have hF := M.locallyLipschitz_sourceField
  obtain ⟨I, x, hx0, hIo, h0I, hIc, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      (U := univ) (f := fun q : ℝ × (Trait G P Z W → ℝ) => M.sourceField q.2) (t₀ := 0)
      (x₀ := v₀) isOpen_univ (mem_univ _) (hF.continuous.comp continuous_snd).continuousOn
      (fun q _ => by
        obtain ⟨C, s, hs, hC⟩ := hF q.2
        exact ⟨C, univ ×ˢ s, prod_mem_nhds univ_mem hs, fun t a a' ha ha' =>
          hC.dist_le_mul a ha.1.2 a' ha'.1.2⟩)
  have hder : ∀ t ∈ I, HasDerivAt x (M.sourceField (x t)) t := fun t ht => (hsol t ht).2
  have hconv : Convex ℝ I := (Set.OrdConnected.mk fun a ha b hb => hIc a ha b hb).convex
  have hpos : ∀ t ∈ I, 0 ≤ t → ∀ i, 0 ≤ x t i :=
    MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF
      (fun y hy i hi => M.sourceField_nonneg_of_eq_zero hy i hi) hconv hder h0I
      (by rw [hx0]; exact hv₀)
  have hunb : ¬ BddAbove I := by
    intro hbdd
    set b := sSup I
    have hlt : ∀ t ∈ I, t < b := fun t ht => by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo t ht
      have : t + ε / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_pos (by linarith)]
        linarith)
      have := le_csSup hbdd this
      linarith
    have hIco : Ico 0 b ⊆ I := fun s hs => by
      obtain ⟨t, htI, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ hs.2
      exact hIc 0 h0I t htI ⟨hs.1, hst.le⟩
    obtain ⟨R, hR0, hR⟩ := M.apriori hcb (fun t ht => hder t (hIco ht))
      (fun t ht => hpos t (hIco ht) ht.1)
    obtain ⟨c, hcI, hc⟩ := (hexit (Icc 0 b ×ˢ Metric.closedBall 0 R)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (subset_univ _)).1
    have hm : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rw [max_eq_right h]; exact h0I
      · rw [max_eq_left h]; exact hcI
    have hmb := hlt _ hm
    refine hc _ hm (le_max_left _ _) ⟨⟨le_max_right _ _, hmb.le⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos _ hm (le_max_right _ _) i)]
    exact hR _ ⟨le_max_right _ _, hmb⟩ i
  have hall : ∀ t, 0 ≤ t → t ∈ I := fun t ht => by
    obtain ⟨s, hsI, hts⟩ := not_bddAbove_iff.1 hunb t
    exact hIc 0 h0I s hsI ⟨ht, hts.le⟩
  exact ⟨x, fun t ht => hasDerivAt_pi.1 (hder t (hall t ht)), hx0,
    fun t ht => hpos t (hall t ht) ht⟩


/-! ### The law of large numbers -/

/-- **Law of large numbers in probability for the immunotherapy model.** Let `Pr` be a
probability measure. For every scale `K` and event `r` let `Y K r` be a Poisson process of rate
`1` under `Pr`, and let almost every sample path `X K ω` of the counts solve the random
time-change equations of the model at scale `K` driven by the paths of the `Y K r`
(`StochasticCRNLLN.IsChainPath (chain M K)`). Let `x` be a solution of the large-population
system (`IsSolution`), and suppose that the `ℓ¹` distance between the rescaled initial counts
`X K ω 0 / K` and `x 0` tends to `0` in probability as `K → ∞`. Then for every `T` and every
`ε > 0` the (outer) probability that `‖X K ω t / K - x t‖₁ ≥ ε` at some time `t ∈ [0, T]` tends
to `0` as `K → ∞`.

Source: Baar et al. (2016), Section 2.3, Proposition 1, which states the almost-sure form for a
joint realization of the processes and derives it from S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley (1986), ch. 11, Theorem 2.1
(numbering of the preprint arXiv:1505.00452v3). -/
theorem tendsto_measure_deviation [DecidableEq G] [DecidableEq P] [DecidableEq Z]
    [DecidableEq W] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {Y : ℕ → Event G P Z W → ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ → Trait G P Z W → ℕ}
    {x : ℝ → Trait G P Z W → ℝ} (hY : ∀ K r, IsPoissonProcess (Y K r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath (M.chain K) (fun r u => Y K r u ω) (X K ω))
    (hx : M.IsSolution x)
    (hinit : ∀ δ, 0 < δ → Tendsto
      (fun K => Pr {ω | δ ≤ StochasticCRNLLN.deviation K (X K ω) x 0}) atTop (𝓝 0))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun K => Pr {ω | ∃ t ∈ Icc 0 T, ε ≤ StochasticCRNLLN.deviation K (X K ω) x t})
      atTop (𝓝 0) :=
  StochasticCRNLLN.tendsto_measure_deviation_of_eq (C := M.chain) (β := M.rate) (fun _ => rfl)
    M.locallyLipschitz_rate (fun _ _ _ _ => rfl) hY hchain hx.toCRN hinit T hε

end Field

end Params

end Domains.Biology.CancerGenomics.StochasticImmunotherapy
