/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Linear-programming certificates of ergodicity for stochastic reaction networks

Gupta and Khammash's sufficient conditions, checkable by linear feasibility problems, for
irreducibility and ergodicity of the continuous-time Markov chain of a mass-action reaction
network on a state space of the form `ℕ^{d_u} × E_c`.

* `networkStep`, `networkLevel` and `IsExhaustiveNetwork`: for a reaction network with `d`
  species and `K` reactions (`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork`), one
  reaction step, the levels of species produced from nothing, and exhaustiveness.
* `SplitNetwork` and its `Step`, `conservedStep`, `Communicates`, `classCount`, `IsClosedClass`,
  `level` and `IsExhaustive`: the same notions for a network whose species split into `d_u`
  unconserved and `d_c` conserved species, the conserved states ranging over a finite set `E_c`.
* `SplitNetwork.propensity`, `SplitNetwork.IsTransitionFunction` and `SplitNetwork.IsErgodic`:
  mass-action propensities, the transition functions of the reaction dynamics and ergodicity.
* `ergodicity_certificates` states Theorem 3.2, the necessity of `η(D_u) = 1` from Section 3.1,
  Theorem 3.6 and the reduction of the drift condition to the feasibility problem `F_3`. The
  sufficiency direction of the source's Theorem 3.4 is not stated: it is false (see the
  docstring of `ergodicity_certificates`).

Source: A. Gupta and M. Khammash, "Determining the long-term behavior of cell populations: A new
procedure for detecting ergodicity in large stochastic reaction networks", IFAC Proceedings
Volumes 47 (2014), 1711–1716, doi:10.3182/20140824-6-za-1003.00291; read as arXiv:1312.2879:
(2.2)–(2.5), (2.8), Section 3.1 (Lemma 3.1, Theorem 3.2, Lemma 3.3, Theorem 3.4) and Section 3.2
(Lemma 3.5, Theorem 3.6).
-/

@[expose] public section

namespace WantedExt.Biology.ErgodicityCertificatesWanted

open Filter Topology

/-! ### Networks without conservation relations -/

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-! The network of species `Fin d` and reactions `Fin K` is
`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork (Fin d) (Fin K)`: reaction `k`
consumes `src k i` and produces `prod k i` molecules of species `i` (`ν_k`, `ν'_k` of
Gupta and Khammash, (2.2)). -/

section Unconserved

variable {d K : ℕ} (R : ReactionNetwork (Fin d) (Fin K))

/-- The network with every reaction reversed (`R_inv` of the source). -/
def inverseNetwork : ReactionNetwork (Fin d) (Fin K) := ⟨R.prod, R.src⟩

/-- The stoichiometry matrix `M`, whose `k`-th column is `ν'_k - ν_k`. -/
def stoichiometry : Matrix (Fin d) (Fin K) ℤ := fun i k => (R.prod k i : ℤ) - R.src k i

/-- **One reaction step** `x → y`: some reaction `k` can fire at `x` (`ν_k ≤ x`, which is when its
mass-action propensity is positive) and `y = x - ν_k + ν'_k`. -/
def networkStep (x y : Fin d → ℕ) : Prop :=
  ∃ k, R.src k ≤ x ∧ y = x - R.src k + R.prod k

/-- **The levels** `H_0 = ∅`, `H_{l+1} = H_l ∪ G_{l+1}`, where `G_{l+1}` holds the species produced
by a reaction all of whose reactants lie in `H_l` (Section 3.1). -/
def networkLevel : ℕ → Finset (Fin d)
  | 0 => ∅
  | l + 1 => networkLevel l ∪ Finset.univ.filter fun i =>
      ∃ k, (∀ j, R.src k j ≠ 0 → j ∈ networkLevel l) ∧ R.prod k i ≠ 0

/-- **Exhaustive network**: some level contains every species. -/
def IsExhaustiveNetwork : Prop := ∃ l, networkLevel R l = Finset.univ

end Unconserved

/-- The integer column span of an integer matrix is all of `ℤ^m`. -/
def IntColspanTop {m K : ℕ} (M : Matrix (Fin m) (Fin K) ℤ) : Prop :=
  AddSubgroup.closure (Set.range fun k => fun i => M i k) = ⊤

/-- The real rank of an integer matrix. -/
noncomputable def realRank {m K : ℕ} (M : Matrix (Fin m) (Fin K) ℤ) : ℕ :=
  (M.map (Int.cast : ℤ → ℝ)).rank

/-- **The feasibility problem** `{v ∈ ℝ^K : M v = 0, v ≥ 1}` (`F_1`, (3.13); `F_2`, (3.16)) has a
solution. -/
def KernelFeasible {m K : ℕ} (M : Matrix (Fin m) (Fin K) ℤ) : Prop :=
  ∃ v : Fin K → ℝ, (M.map (Int.cast : ℤ → ℝ)).mulVec v = 0 ∧ ∀ k, 1 ≤ v k

/-! ### Networks with conserved species -/

/-- The conserved states `E_c = {e ∈ ℕ^{dc} : Σ_i γ_i e_i = C}`. -/
def conservedStates {dc : ℕ} (γ : Fin dc → ℝ) (C : ℝ) : Set (Fin dc → ℕ) :=
  {e | ∑ i, γ i * (e i : ℝ) = C}

/-- **Ergodicity on `ℕ^{du} × E_c`** ((2.5)): there is a probability distribution `π` on the
states with conserved part in `E_c` such that
`sup_A |p_x(t, A) - π(A)| → 0` as `t → ∞` for every starting state `x` there. -/
def IsErgodic {du dc : ℕ} (Ec : Set (Fin dc → ℕ))
    (P : ℝ → (Fin du → ℕ) × (Fin dc → ℕ) → (Fin du → ℕ) × (Fin dc → ℕ) → ℝ) : Prop :=
  ∃ π : (Fin du → ℕ) × (Fin dc → ℕ) → ℝ, (∀ q, 0 ≤ π q) ∧ HasSum π 1 ∧
    (∀ q, q.2 ∉ Ec → π q = 0) ∧ ∀ p, p.2 ∈ Ec →
      Tendsto (fun t => ⨆ A : Set ((Fin du → ℕ) × (Fin dc → ℕ)),
        |∑' q, A.indicator (P t p) q - ∑' q, A.indicator π q|) atTop (𝓝 0)

/-- **A reaction network with conserved species**: `du` unconserved species `Fin du`, `dc`
conserved species `Fin dc` and reactions `Fin K`, with the reactant and product vectors split
into their unconserved and conserved parts (Section 3.1). -/
structure SplitNetwork (du dc K : ℕ) where
  /-- Unconserved molecules consumed by a reaction (`ν̄_k`). -/
  reactantU : Fin K → Fin du → ℕ
  /-- Unconserved molecules produced by a reaction (`ν̄'_k`). -/
  productU : Fin K → Fin du → ℕ
  /-- Conserved molecules consumed by a reaction (`ν̂_k`). -/
  reactantC : Fin K → Fin dc → ℕ
  /-- Conserved molecules produced by a reaction (`ν̂'_k`). -/
  productC : Fin K → Fin dc → ℕ

namespace SplitNetwork

variable {du dc K : ℕ} (R : SplitNetwork du dc K)

/-- The network with every reaction reversed. -/
def inverse : SplitNetwork du dc K := ⟨R.productU, R.reactantU, R.productC, R.reactantC⟩

/-- The stoichiometry matrix `M̄` of the unconserved species. -/
def stoichiometryU : Matrix (Fin du) (Fin K) ℤ :=
  fun i k => (R.productU k i : ℤ) - R.reactantU k i

/-- `γ` is a conservation vector: positive on the conserved species, and `γᵀ (ν̂'_k - ν̂_k) = 0` for
every reaction (with `γ` zero on the unconserved species, (3.11)). -/
def IsConservation (γ : Fin dc → ℝ) : Prop :=
  (∀ i, 0 < γ i) ∧ ∀ k, ∑ i, γ i * ((R.productC k i : ℝ) - R.reactantC k i) = 0

/-- **One reaction step** `(x, e) → (y, f)` of the whole network. -/
def Step (p q : (Fin du → ℕ) × (Fin dc → ℕ)) : Prop :=
  ∃ k, R.reactantU k ≤ p.1 ∧ R.reactantC k ≤ p.2 ∧
    q = (p.1 - R.reactantU k + R.productU k, p.2 - R.reactantC k + R.productC k)

/-- The reactions `K(A, e)` that can fire when the unconserved species in `A` are abundant and
the conserved species are at `e`. -/
def abundantReactions (A : Finset (Fin du)) (e : Fin dc → ℕ) : Set (Fin K) :=
  {k | (∀ j, R.reactantU k j ≠ 0 → j ∈ A) ∧ R.reactantC k ≤ e}

/-- One step `e → f` of the conserved species by a reaction in `K(A, e)` (an entry `Z_{ef}(A) = 1`
of the source). -/
def conservedStep (A : Finset (Fin du)) (e f : Fin dc → ℕ) : Prop :=
  ∃ k ∈ R.abundantReactions A e, f = e - R.reactantC k + R.productC k

/-- **`A`-equivalence** `e ↔_A f` on `E_c`: each is reachable from the other by steps in
`K(A, ·)`. -/
def Communicates (Ec : Set (Fin dc → ℕ)) (A : Finset (Fin du)) (e f : Fin dc → ℕ) : Prop :=
  e ∈ Ec ∧ f ∈ Ec ∧ Relation.ReflTransGen (R.conservedStep A) e f ∧
    Relation.ReflTransGen (R.conservedStep A) f e

/-- **`η(A)`**, the number of `A`-equivalence classes of `E_c`. -/
noncomputable def classCount (Ec : Set (Fin dc → ℕ)) (A : Finset (Fin du)) : ℕ :=
  Set.ncard {s : Set (Fin dc → ℕ) | ∃ e ∈ Ec, s = {f | R.Communicates Ec A e f}}

/-- **A closed `A`-equivalence class**: an `A`-equivalence class of `E_c` that no step in
`K(A, ·)` leaves. -/
def IsClosedClass (Ec : Set (Fin dc → ℕ)) (A : Finset (Fin du)) (s : Set (Fin dc → ℕ)) :
    Prop :=
  (∃ e ∈ Ec, s = {f | R.Communicates Ec A e f}) ∧ ∀ e ∈ s, ∀ f, R.conservedStep A e f → f ∈ s

/-- **The levels of the unconserved species** (Section 3.1): `H_0 = ∅` and
`H_{l+1} = H_l ∪ G_{l+1}`, where species `i` lies in `G_{l+1}` when for every closed
`H_l`-equivalence class `C` some reaction in `K(H_l, e)`, `e ∈ C`, produces it. -/
noncomputable def level (Ec : Set (Fin dc → ℕ)) : ℕ → Finset (Fin du)
  | 0 => ∅
  | l + 1 => by
    classical exact level Ec l ∪ Finset.univ.filter fun i =>
      ∀ s, R.IsClosedClass Ec (level Ec l) s →
        ∃ e ∈ s, ∃ k ∈ R.abundantReactions (level Ec l) e, R.productU k i ≠ 0

/-- **Exhaustive network** with respect to `E_c`: some level contains every unconserved
species. -/
def IsExhaustive (Ec : Set (Fin dc → ℕ)) : Prop := ∃ l, R.level Ec l = Finset.univ

/-- **Mass-action propensity** of reaction `k` (Gupta and Khammash, (2.3)):
`θ_k ∏_i x_i (x_i - 1) ⋯ (x_i - ν_{ik} + 1) / ν_{ik}!`, over all species. -/
noncomputable def propensity (θ : Fin K → ℝ) (k : Fin K)
    (p : (Fin du → ℕ) × (Fin dc → ℕ)) : ℝ :=
  θ k * (∏ i, ((p.1 i).descFactorial (R.reactantU k i) : ℝ) / (R.reactantU k i).factorial) *
    ∏ i, ((p.2 i).descFactorial (R.reactantC k i) : ℝ) / (R.reactantC k i).factorial

/-- The state reached from `p` by one firing of reaction `k`. -/
def fire (k : Fin K) (p : (Fin du → ℕ) × (Fin dc → ℕ)) : (Fin du → ℕ) × (Fin dc → ℕ) :=
  (p.1 - R.reactantU k + R.productU k, p.2 - R.reactantC k + R.productC k)

/-- **A transition function of the reaction dynamics on `ℕ^{du} × E_c`**: for starting states
`p` with conserved part in `E_c`, `P t p ·` is a probability distribution for `t ≥ 0`, equal to
`δ_p` at `t = 0` and right-continuous there, and `P` satisfies the Chapman–Kolmogorov equations and
the Kolmogorov backward equations `∂_t P t p q = Σ_k λ_k(p) (P t (p + ζ_k) q - P t p q)` for the
mass-action propensities `λ_k`. -/
def IsTransitionFunction (Ec : Set (Fin dc → ℕ)) (θ : Fin K → ℝ)
    (P : ℝ → (Fin du → ℕ) × (Fin dc → ℕ) → (Fin du → ℕ) × (Fin dc → ℕ) → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ p q, p.2 ∈ Ec → 0 ≤ P t p q) ∧
    (∀ t, 0 ≤ t → ∀ p, p.2 ∈ Ec → HasSum (P t p) 1) ∧
    (∀ p q, p.2 ∈ Ec → P 0 p q = if p = q then 1 else 0) ∧
    (∀ p q, p.2 ∈ Ec → Tendsto (fun t => P t p q) (𝓝[>] 0) (𝓝 (P 0 p q))) ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → ∀ p q, p.2 ∈ Ec → P (s + t) p q = ∑' r, P s p r * P t r q) ∧
    ∀ t, 0 < t → ∀ p q, p.2 ∈ Ec → HasDerivAt (fun t' => P t' p q)
      (∑ k, R.propensity θ k p * (P t (R.fire k p) q - P t p q)) t

/-- The unary reactions `S_i → ⋆` of an unconserved species (`K_unr`). -/
def IsUnaryUnconserved (k : Fin K) : Prop :=
  ∑ i, R.reactantU k i = 1 ∧ ∀ i, R.reactantC k i = 0

/-- The binary reactions (`K_bin`): two reactant molecules in all. -/
def IsBinary (k : Fin K) : Prop := ∑ i, R.reactantU k i + ∑ i, R.reactantC k i = 2

/-- The net change `(ν'_k - ν_k)ᵀ w` of a linear function `w = (wU, wC)` under reaction `k`. -/
def netChange (k : Fin K) (wU : Fin du → ℝ) (wC : Fin dc → ℝ) : ℝ :=
  ∑ i, ((R.productU k i : ℝ) - R.reactantU k i) * wU i +
    ∑ i, ((R.productC k i : ℝ) - R.reactantC k i) * wC i

/-- **`(A w)_i`** for the `du × d` matrix `A = Σ_{k ∈ K_unr} θ_k a_k (ν'_k - ν_k)ᵀ`, where `a_k`
is the unit vector of the consumed unconserved species. -/
noncomputable def driftMatrixApply (θ : Fin K → ℝ) (wU : Fin du → ℝ) (wC : Fin dc → ℝ)
    (i : Fin du) : ℝ := by
  classical exact
    ∑ k, if R.IsUnaryUnconserved k then θ k * (R.reactantU k i : ℝ) * R.netChange k wU wC
      else 0

/-- **The drift certificate** of Lemma 3.5: `w ∈ ℝ^d` with positive unconserved components,
`A w < 0` and `wᵀ M_q = 0`. -/
def HasDriftCertificate (θ : Fin K → ℝ) : Prop :=
  ∃ (wU : Fin du → ℝ) (wC : Fin dc → ℝ), (∀ i, 0 < wU i) ∧
    (∀ i, R.driftMatrixApply θ wU wC i < 0) ∧ ∀ k, R.IsBinary k → R.netChange k wU wC = 0

/-- **The feasibility problem `F_3`** (Section 3.2): `v ∈ ℝ^d` with `A v ≤ -1`, `-v_u ≤ -1` and
`M_qᵀ v = 0`. -/
def F3Feasible (θ : Fin K → ℝ) : Prop :=
  ∃ (vU : Fin du → ℝ) (vC : Fin dc → ℝ), (∀ i, R.driftMatrixApply θ vU vC i ≤ -1) ∧
    (∀ i, 1 ≤ vU i) ∧ ∀ k, R.IsBinary k → R.netChange k vU vC = 0

end SplitNetwork

/-- **Linear-programming certificates of ergodicity for stochastic reaction networks** (Gupta
and Khammash 2014, Theorems 3.2, 3.4 and 3.6, Lemma 3.5).

1. *No conservation relations* (Theorem 3.2). If the stoichiometry matrix `M` has rank `d`, its
   integer column span is `ℤ^d`, the feasibility problem `F_1 = {v : M v = 0, v ≥ 1}` has a
   solution, and the network and its reversed network are exhaustive, then `ℕ^d` is irreducible:
   every state is reachable from every other by reaction steps.
2. *Conserved species: a necessary condition* (Section 3.1). For a conservation vector `γ` and
   `E_c = {e : Σ γ_i e_i = C}` nonempty, if `ℕ^{d_u} × E_c` is irreducible then `η(D_u) = 1`.
   The source's Theorem 3.4, which derives irreducibility from `η(D_u) = 1`, the rank and
   integer-span conditions on `M̄`, the feasibility of `F_2` and exhaustiveness of the network and
   its reverse, is false and is not stated: for one unconserved species `X`, conserved species
   `G₀, G₁` with `γ = (1, 1)`, `C = 1`, and the reactions `G₀ → G₁ + X`, `G₁ → G₀ + X`,
   `2X → ∅`, all its hypotheses hold, but `x + #G₁ mod 2` is invariant, so `(0, G₀)` does not
   reach `(0, G₁)`.
3. *Drift certificate.* A vector `w` with positive unconserved components, `A w < 0` and
   `wᵀ M_q = 0` exists if and only if `F_3` has a solution.
4. *Ergodicity* (Theorem 3.6). For positive rate constants and `E_c` nonempty, if every reaction
   has at most two reactant molecules, `ℕ^{d_u} × E_c` is irreducible and such a `w` exists, then
   every transition function of the mass-action reaction dynamics is ergodic on
   `ℕ^{d_u} × E_c`. With `d_c = 0` and `C = 0`, `E_c` is the single empty state and the state
   space is `ℕ^{d_u}`.

"Irreducible" is read through reaction steps, which is equivalent to positive transition
probabilities since a reaction fires with positive rate exactly when its reactants are present
(Section 3.1). The source states the necessity of `η(D_u) = 1` without proof: every step of the
whole network moves the conserved part by a step counted in `η(D_u)`.

Source: A. Gupta and M. Khammash, IFAC Proceedings Volumes 47 (2014), 1711–1716; arXiv:1312.2879,
(2.2)–(2.5) and Sections 3.1–3.2. -/
theorem_wanted ergodicity_certificates :
    (∀ {d K : ℕ} (R : ReactionNetwork (Fin d) (Fin K)), realRank (stoichiometry R) = d →
      IntColspanTop (stoichiometry R) → KernelFeasible (stoichiometry R) →
      IsExhaustiveNetwork R → IsExhaustiveNetwork (inverseNetwork R) →
      ∀ x y : Fin d → ℕ, Relation.ReflTransGen (networkStep R) x y) ∧
    (∀ {du dc K : ℕ} (R : SplitNetwork du dc K) (γ : Fin dc → ℝ) (C : ℝ),
      (∀ p q : (Fin du → ℕ) × (Fin dc → ℕ), p.2 ∈ conservedStates γ C →
        q.2 ∈ conservedStates γ C → Relation.ReflTransGen R.Step p q) →
      (conservedStates γ C).Nonempty →
      R.classCount (conservedStates γ C) Finset.univ = 1) ∧
    (∀ {du dc K : ℕ} (R : SplitNetwork du dc K) (θ : Fin K → ℝ),
      R.HasDriftCertificate θ ↔ R.F3Feasible θ) ∧
    (∀ {du dc K : ℕ} (R : SplitNetwork du dc K) (γ : Fin dc → ℝ) (C : ℝ) (θ : Fin K → ℝ),
      R.IsConservation γ → (conservedStates γ C).Nonempty → (∀ k, 0 < θ k) →
      (∀ k, ∑ i, R.reactantU k i + ∑ i, R.reactantC k i ≤ 2) →
      (∀ p q : (Fin du → ℕ) × (Fin dc → ℕ), p.2 ∈ conservedStates γ C →
        q.2 ∈ conservedStates γ C → Relation.ReflTransGen R.Step p q) →
      R.HasDriftCertificate θ →
      ∀ P, R.IsTransitionFunction (conservedStates γ C) θ P →
        IsErgodic (conservedStates γ C) P)

end WantedExt.Biology.ErgodicityCertificatesWanted
