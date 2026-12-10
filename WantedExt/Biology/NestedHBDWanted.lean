/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.SingleClassHBD
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Order.Fin.Basic

/-! # Nested 1R model for homozygosity by descent from layers of ancestors -/

@[expose] public section

namespace WantedExt.Biology.NestedHBDWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open WantedExt.Biology.SingleClassHBDWanted
open scoped ENNReal BigOperators

/-- Retention rate for a nested state: the layer rate $R_c$ for HBD class `c`
(`s.val < L`), and $R_L$ for the all-non-HBD state `K` (`s.val = L`). -/
noncomputable def stateRate (L : ℕ) (R : Fin (L + 1) → ℝ) (s : Fin (L + 1)) : ℝ :=
  if h : s.val < L then R ⟨s.val + 1, Nat.succ_lt_succ h⟩ else R (Fin.last L)

/-- First-change-in-layer probability $\chi_c = e^{-R_c d} - e^{-R_{c+1} d}$ (layers indexed from
$0$): the probability that the first coancestry change (going back in time) falls in layer `c`.
Distances are in Morgans. -/
noncomputable def chiFirst (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ) (c : Fin L) : ℝ :=
  Real.exp (-(R c.castSucc) * d) - Real.exp (-(R c.succ) * d)

/-- Diagonal retention matrix `T₀`: stay in the same state when no coancestry
change occurs, with probability `exp (-R_s * d)`. -/
noncomputable def retainProb (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ)
    (s t : Fin (L + 1)) : ℝ :=
  if s = t then Real.exp (-(stateRate L R s) * d) else 0

/-- First-change matrix `T_χ`: entry `(c, s)` is `χ_c` when the change layer `c`
is at or before the source state `s`, and `0` otherwise. -/
noncomputable def firstChangeWeight (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ)
    (c : Fin L) (s : Fin (L + 1)) : ℝ :=
  if c.val ≤ s.val then chiFirst L R d c else 0

/-- Conditional destinations `T_C` after a first change in layer `c`: `0` before `c`,
`ρ_c` at `c`, nested redraws strictly after `c`, and the all-non-HBD product at `K`. -/
noncomputable def condDest (L : ℕ) (ρ : Fin L → unitInterval)
    (c : Fin L) (t : Fin (L + 1)) : ℝ :=
  if _ : t.val < c.val then 0
  else if _ : t.val = c.val then (ρ c : ℝ)
  else if h : t.val < L then
    (∏ j : Fin L, if c.val ≤ j.val ∧ j.val < t.val then (1 - (ρ j : ℝ)) else 1) *
      (ρ ⟨t.val, h⟩ : ℝ)
  else ∏ j : Fin L, if c.val ≤ j.val then (1 - (ρ j : ℝ)) else 1

/-- Stationary initial weights `δ`: HBD class `c` has mass
`[∏_{j<c}(1-ρ_j)] ρ_c`, and `K` has mass `∏_j (1-ρ_j)`. -/
noncomputable def initWeight (L : ℕ) (ρ : Fin L → unitInterval)
    (s : Fin (L + 1)) : ℝ :=
  if h : s.val < L then
    (∏ j : Fin L, if j.val < s.val then (1 - (ρ j : ℝ)) else 1) * (ρ ⟨s.val, h⟩ : ℝ)
  else ∏ j : Fin L, (1 - (ρ j : ℝ))

/-- Nested transition matrix `T = T₀ + T_χᵀ T_C`. -/
noncomputable def nestedTransition (L : ℕ) (R : Fin (L + 1) → ℝ)
    (ρ : Fin L → unitInterval) (d : ℝ) (s t : Fin (L + 1)) : ℝ :=
  retainProb L R d s t +
    ∑ c : Fin L, firstChangeWeight L R d c s * condDest L ρ c t

/-- Nested emissions: every HBD class duplicates one sampled allele (as in the 1R
model), while `K` uses the Hardy–Weinberg offspring law with forgotten order. -/
noncomputable def nestedEmission {A : Type*} (L : ℕ) (p : PMF A)
    (s : Fin (L + 1)) : PMF (Sym2 A) :=
  emission p (decide (s.val < L))

/-- Stationary-initialized hidden-path mass on `n + 1` markers and `n` gaps. -/
noncomputable def nestedPathMass (L n : ℕ) (d : ℕ → ℝ) (R : Fin (L + 1) → ℝ)
    (ρ : Fin L → unitInterval) (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  initWeight L ρ (s 0) * ∏ j : Fin n,
    nestedTransition L R ρ (d j) (s j.castSucc) (s j.succ)

/-- Realized fraction of markers in classes `1..c` along a hidden path: the uniform
average over markers of the class-membership indicator. -/
noncomputable def realizedFraction (L n : ℕ) (c : Fin L)
    (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), (if (s m).val ≤ c.val then (1 : ℝ) else 0)

/-- Posterior weight of a hidden path given observations `g`: path mass times
emission products, divided by the observation marginal. -/
noncomputable def posteriorWeight {A : Type*} (L n : ℕ) (p : ℕ → PMF A)
    (Q : PMF (Fin (n + 1) → Fin (L + 1))) (O : PMF (Fin (n + 1) → Sym2 A))
    (g : ℕ → Sym2 A) (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  (Q s).toReal * (∏ m : Fin (n + 1), (nestedEmission L (p m) (s m) (g m)).toReal) /
    (O (fun m => g m)).toReal

/-- **Nested 1R model for homozygosity by descent from layers of ancestors.** With
`L ≥ 1` layers, rates `0 = R₀ < R₁ < … < R_L`, mixing coefficients `ρ₁,…,ρ_L ∈ (0,1)`,
and nonnegative inter-marker genetic distances, the hidden genome is a Markov chain on
`K = L+1` states (`c = 1,…,L` HBD in layer `c`, `K` non-HBD everywhere) with transition
matrix `T = T₀ + T_χᵀ T_C` below. `χ_c = e^{-R_{c-1} d} - e^{-R_c d}` is the
first-change-in-layer probability; `T₀` retains the state when no coancestry change
occurs; `T_C` redraws destinations after a first change, applying layer `c`'s 1R model
to positions non-HBD in earlier layers. HBD emissions duplicate an allele (as in the 1R
model) for every class, while state-`K` emissions have unordered Hardy–Weinberg masses
`pᵢ²` and `2 pᵢ pⱼ`.

`δ` (the first row of `T_C`) is a stationary distribution: `δ T = δ` for every distance `d ≥ 0`.
Stationary initialization
gives marginal class probabilities `δ_c` at every marker and expected class fractions
`δ_c`, here expressed for every normalized nonnegative choice of marker weights, with
the uniform-weight specialization `w m = (n+1 : ℝ)⁻¹` stated explicitly. There
are `n + 1` markers, indexed by `Fin (n + 1)`; alleles form a finite nonempty type with
decidable equality and each marker has a normalized law `p`. Given the hidden states,
marker emissions are independent, as expressed by the product in the observation-law
clause. The expected inbreeding up to layer `c` is `1 - ∏_{j≤c}(1-ρ_j)`, so the `ρ_c`
keep their inbreeding-coefficient interpretation; the prior mean of `realizedFraction`
is stated as its own conjunct. The realized fraction along a genome is
a random variable in `[0,1]` (`0` or `1` at a single marker); its posterior mean given
observations is the average over markers of the posterior probabilities of classes
`1,…,c`. For `L = 1` the model is the 1R model.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.2, Eqs. (5)–(15) and Appendix
(stationarity), https://doi.org/10.1016/j.tpb.2022.03.001. -/
public theorem_wanted nestedHBD_specification
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (L : ℕ) (hL : 0 < L)
    (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j : Fin n, 0 ≤ d j)
    (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0) (hR : StrictMono R)
    (ρ : Fin L → unitInterval)
    (hρ₀ : ∀ c, 0 < (ρ c : ℝ)) (hρ₁ : ∀ c, (ρ c : ℝ) < 1)
    (p : ℕ → PMF A) :
    (∀ x : ℝ, 0 ≤ x →
      (∀ c : Fin L, (∑ i : Fin L, (if i.val ≤ c.val then chiFirst L R x i else 0)) =
        1 - Real.exp (-(R c.succ) * x)) ∧
      (∀ (c : Fin L) (t : Fin (L + 1)),
        (t.val < c.val → condDest L ρ c t = 0) ∧
        (t.val = c.val → condDest L ρ c t = (ρ c : ℝ)) ∧
        (∀ h : t.val < L, c.val < t.val →
          condDest L ρ c t =
            (∏ j : Fin L, if c.val ≤ j.val ∧ j.val < t.val then (1 - (ρ j : ℝ)) else 1) *
              (ρ ⟨t.val, h⟩ : ℝ)) ∧
        (t.val = L → condDest L ρ c t =
          ∏ j : Fin L, if c.val ≤ j.val then (1 - (ρ j : ℝ)) else 1)) ∧
      (∀ s t : Fin (L + 1), nestedTransition L R ρ x s t =
        retainProb L R x s t +
          ∑ c : Fin L, firstChangeWeight L R x c s * condDest L ρ c t) ∧
      (∀ s t : Fin (L + 1), 0 ≤ nestedTransition L R ρ x s t) ∧
      (∀ s : Fin (L + 1), ∑ t : Fin (L + 1), nestedTransition L R ρ x s t = 1) ∧
      (∀ t : Fin (L + 1),
        ∑ s : Fin (L + 1), initWeight L ρ s * nestedTransition L R ρ x s t =
          initWeight L ρ t)) ∧
    (∀ m : ℕ, ∀ s : Fin (L + 1), ∀ a b : A,
      (nestedEmission L (p m) s (Sym2.mk a b)).toReal =
        (if s.val < L then (if a = b then (p m a).toReal else 0)
        else (if a = b then (p m a).toReal ^ 2
          else 2 * (p m a).toReal * (p m b).toReal))) ∧
    ((∀ s : Fin (L + 1), 0 ≤ initWeight L ρ s) ∧
      (∑ s : Fin (L + 1), initWeight L ρ s) = 1 ∧
      (∀ t : Fin (L + 1), initWeight L ρ t = condDest L ρ ⟨0, hL⟩ t) ∧
      (∀ c : Fin L,
        (∑ s : Fin (L + 1), (if s.val ≤ c.val then initWeight L ρ s else 0)) =
          1 - ∏ j : Fin L, (if j.val ≤ c.val then (1 - (ρ j : ℝ)) else 1))) ∧
    ((∀ (s : Fin 1 → Fin (L + 1)) (c : Fin L),
        realizedFraction L 0 c s = 0 ∨ realizedFraction L 0 c s = 1) ∧
      (∀ (s : Fin (n + 1) → Fin (L + 1)) (c : Fin L),
        0 ≤ realizedFraction L n c s ∧ realizedFraction L n c s ≤ 1)) ∧
    (∃ Q : PMF (Fin (n + 1) → Fin (L + 1)),
      (∀ s, (Q s).toReal = nestedPathMass L n d R ρ s) ∧
      (∀ m : Fin (n + 1), ∀ c : Fin (L + 1),
        ((Q.map (fun s => s m)) c).toReal = initWeight L ρ c) ∧
      (∀ w : Fin (n + 1) → ℝ, (∀ m, 0 ≤ w m) → (∑ m, w m) = 1 →
        ∀ c : Fin (L + 1),
          (∑ s, (Q s).toReal * ∑ m, w m * (if s m = c then (1 : ℝ) else 0)) =
            initWeight L ρ c) ∧
      (∀ c : Fin (L + 1),
        (∑ s, (Q s).toReal * ∑ m, (n + 1 : ℝ)⁻¹ * (if s m = c then (1 : ℝ) else 0)) =
          initWeight L ρ c) ∧
      (∀ c : Fin L,
        (∑ s, (Q s).toReal * realizedFraction L n c s) =
          1 - ∏ j : Fin L, (if j.val ≤ c.val then (1 - (ρ j : ℝ)) else 1)) ∧
      (∃ O : PMF (Fin (n + 1) → Sym2 A),
        (∀ g : ℕ → Sym2 A,
          (O (fun m => g m)).toReal =
            ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
              (nestedEmission L (p m) (s m) (g m)).toReal) ∧
        (∀ g : ℕ → Sym2 A, (O (fun m => g m)).toReal ≠ 0 → ∀ c : Fin L,
          (∑ s, posteriorWeight L n p Q O g s * realizedFraction L n c s) =
            (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1),
              ∑ s, (if (s m).val ≤ c.val then posteriorWeight L n p Q O g s else 0)))) ∧
    (∀ (R₁ : ℝ) (ρ₁ : unitInterval) (x : ℝ), 0 ≤ x →
      let R' : Fin (1 + 1) → ℝ := fun i => if i.val = 0 then 0 else R₁;
      let ρ' : Fin 1 → unitInterval := fun _ => ρ₁;
      (∀ s t : Fin (1 + 1),
        nestedTransition 1 R' ρ' x s t =
          transition R₁ ρ₁ x (decide (s.val = 0)) (decide (t.val = 0))) ∧
      (∀ s : Fin (1 + 1),
        initWeight 1 ρ' s = stateMass ρ₁ (decide (s.val = 0))) ∧
      (∀ (p₁ : PMF A) (s : Fin (1 + 1)),
        nestedEmission 1 p₁ s = emission p₁ (decide (s.val = 0))))

end WantedExt.Biology.NestedHBDWanted
