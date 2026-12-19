/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.LinearAlgebra.Matrix.SupportedNonnegative
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Common zeros of the reaction–reactant generators

The generator for a pair `(j, i)` puts the `i`-th species current in rate coordinate
`j` and zero in every other coordinate. Thus the common kernel tests precisely the
rows for species that occur as reactants. A species appearing only as a product need
not have zero current on this kernel.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The current of each species at rates `r` in a reaction network with finitely many
reactions is `Γr`, where `Γᵢⱼ` is the product coefficient minus the reactant coefficient.
Sources: M. Ali Al-Radhawi, D. Angeli and E. D. Sontag, *A computational framework for a
Lyapunov-enabled analysis of biochemical reaction networks*, PLoS Comput. Biol. 16 (2020),
Eq. (1) and Methods, “Stoichiometry”, https://doi.org/10.1371/journal.pcbi.1007681. -/
noncomputable def speciesCurrent {S J : Type*} [Fintype J] (N : ReactionNetwork S J)
    (r : J → ℝ) : S → ℝ :=
  Matrix.mulVec (Matrix.of fun i j => (N.prod j i : ℝ) - N.src j i) r

/-- For a reaction network with finitely many reactions, the action of the outer product
`eⱼ γᵢᵀ` at rates `r` puts `(Γr)ᵢ` in coordinate `j` and zero elsewhere. Its restriction
to indices with `N.src j i > 0` gives the reaction–reactant generators.
Sources: Al-Radhawi, Angeli and Sontag (2020), “Characterization of RLFs” and Eq. (19),
https://doi.org/10.1371/journal.pcbi.1007681. -/
noncomputable def rankOneVelocity {S J : Type*} [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (j : J) (i : S) (r : J → ℝ) : J → ℝ :=
  Pi.single j (speciesCurrent N r i)

/-- For any network with finitely many reactions and any real rate vector, all its
reaction–reactant generators annihilate the rate vector if and only if every species
that occurs as a reactant has zero current. No condition is imposed on product-only species.
Sources: Derived here from the outer-product formula preceding Theorem 1 of Al-Radhawi,
Angeli and Sontag (2020), https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem forall_rankOneVelocity_eq_zero_iff {S J : Type*} [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (r : J → ℝ) :
    (∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ↔
      ∀ i, (∃ j, 0 < N.src j i) → speciesCurrent N r i = 0 := by
  constructor
  · rintro h i ⟨j, hj⟩
    simpa [rankOneVelocity] using congrFun (h j i hj) j
  · intro h j i hj
    simp [rankOneVelocity, h i ⟨j, hj⟩]

/-- If every species in a network with finitely many reactions is a reactant of some
reaction, the common kernel of its reaction–reactant generators is exactly `ker Γ`:
for every real rate vector, all generators vanish on it if and only if its current is zero.
Sources: Derived here from Al-Radhawi, Angeli and Sontag (2020), S1 Text, §1.2, proof of
Theorem 1, with the reactant-coverage hypothesis explicit,
https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem forall_rankOneVelocity_eq_zero_iff_of_coverage {S J : Type*} [Fintype J]
    [DecidableEq J] (N : ReactionNetwork S J) (hcov : ∀ i, ∃ j, 0 < N.src j i)
    (r : J → ℝ) :
    (∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ↔ speciesCurrent N r = 0 := by
  rw [forall_rankOneVelocity_eq_zero_iff]
  exact ⟨fun h => funext fun i => h i (hcov i), fun h i _ => congrFun h i⟩

/-- The rate-coordinate differential robust Lyapunov criterion on real rate space. For a
finite network, `V` must be locally Lipschitz, nonnegative, and vanish exactly when `Γr = 0`.
At every rate `r` where `V` has Fréchet derivative `L`, it requires `L(ρ Γr) ≤ 0` for every
entrywise nonnegative matrix `ρ` vanishing off the reaction–reactant pairs.
Sources: Al-Radhawi, Angeli and Sontag (2020), Methods, Definition 1,
https://doi.org/10.1371/journal.pcbi.1007681. -/
def IsRobustRateLyapunov {S J : Type*} [Fintype S] [Fintype J]
    (N : ReactionNetwork S J) (V : (J → ℝ) → ℝ) : Prop :=
  LocallyLipschitz V ∧ (∀ r, 0 ≤ V r) ∧ (∀ r, V r = 0 ↔ speciesCurrent N r = 0) ∧
    ∀ r (L : (J → ℝ) →L[ℝ] ℝ), HasFDerivAt V L r → ∀ ρ : Matrix J S ℝ, (∀ j i, 0 ≤ ρ j i) →
      (∀ j i, ¬ 0 < N.src j i → ρ j i = 0) → L (ρ.mulVec (speciesCurrent N r)) ≤ 0

/-- The common differential Lyapunov criterion on real rate space for a network with
finitely many reactions. The candidate is locally Lipschitz and nonnegative, its zero set
is the common kernel of the reaction–reactant generators, and at every rate `r` where it
has derivative `L`, `L(Qⱼᵢ r) ≤ 0` for each reactant `i` of reaction `j`.
Sources: Al-Radhawi, Angeli and Sontag (2020), S1 Text, §1.2, proof of Theorem 1, Eq. (4),
https://doi.org/10.1371/journal.pcbi.1007681. -/
def IsCommonRateLyapunov {S J : Type*} [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (V : (J → ℝ) → ℝ) : Prop :=
  LocallyLipschitz V ∧ (∀ r, 0 ≤ V r) ∧
    (∀ r, V r = 0 ↔ ∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ∧
    ∀ r (L : (J → ℝ) →L[ℝ] ℝ), HasFDerivAt V L r →
      ∀ j i, 0 < N.src j i → L (rankOneVelocity N j i r) ≤ 0

private theorem rate_inequalities_iff {S J : Type*} [Fintype S] [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (r : J → ℝ) (L : (J → ℝ) →L[ℝ] ℝ) :
    (∀ ρ : Matrix J S ℝ, (∀ j i, 0 ≤ ρ j i) → (∀ j i, ¬ 0 < N.src j i → ρ j i = 0) →
      L (ρ.mulVec (speciesCurrent N r)) ≤ 0) ↔
      ∀ j i, 0 < N.src j i → L (rankOneVelocity N j i r) ≤ 0 := by
  classical
  let T : Matrix J S ℝ →ₗ[ℝ] (J → ℝ) :=
    { Matrix.mulVec.addMonoidHomLeft (speciesCurrent N r) with
      map_smul' := fun c M => Matrix.smul_mulVec c M (speciesCurrent N r) }
  have unit (j : J) (i : S) : T (Matrix.single j i 1) = rankOneVelocity N j i r := by
    change (Matrix.single j i (1 : ℝ)).mulVec (speciesCurrent N r) = _
    rw [Matrix.single_mulVec, one_mul]
    rfl
  have he := Matrix.forall_nonpos_of_nonneg_supported_iff (fun j i => 0 < N.src j i)
    (L.toLinearMap.comp T)
  have apply_T (A : Matrix J S ℝ) : T A = A.mulVec (speciesCurrent N r) := rfl
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, unit, apply_T] using he

/-- If each species in a finite network is a reactant of some reaction, a real-valued
function of the real rate vector satisfies the robust differential criterion of Definition 1
if and only if it satisfies the common differential criterion for the rank-one generators.
Both require local Lipschitz continuity and nonnegativity; the two zero sets are `ker Γ` and
the intersection of the generator kernels, respectively. The derivative tests are imposed only
where the candidate has a Fréchet derivative, without requiring it to be differentiable everywhere.
Sources: Al-Radhawi, Angeli and Sontag (2020), Theorem 1, Methods, Definition 1, and S1 Text,
§1.2; rate-coordinate differential formulation with the coverage hypothesis made explicit,
https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem isRobustRateLyapunov_iff_isCommonRateLyapunov_of_coverage {S J : Type*} [Fintype S]
    [Fintype J] [DecidableEq J] (N : ReactionNetwork S J) (hcov : ∀ i, ∃ j, 0 < N.src j i)
    (V : (J → ℝ) → ℝ) : IsRobustRateLyapunov N V ↔ IsCommonRateLyapunov N V := by
  constructor
  · rintro ⟨hlip, hpos, hz, hd⟩
    exact ⟨hlip, hpos, fun r => (hz r).trans
      (forall_rankOneVelocity_eq_zero_iff_of_coverage N hcov r).symm,
      fun r L hL => (rate_inequalities_iff N r L).mp (hd r L hL)⟩
  · rintro ⟨hlip, hpos, hz, hd⟩
    exact ⟨hlip, hpos, fun r => (hz r).trans
      (forall_rankOneVelocity_eq_zero_iff_of_coverage N hcov r),
      fun r L hL => (rate_inequalities_iff N r L).mpr (hd r L hL)⟩

private def network : ReactionNetwork (Fin 2) (Fin 2) where
  src j i := if j = 1 ∧ i = 0 then 1 else 0
  prod j i := if i = j then 1 else 0

private noncomputable def candidate (r : Fin 2 → ℝ) : ℝ := (r 0 - r 1) ^ 2

private theorem pair_iff (j i : Fin 2) : 0 < network.src j i ↔ j = 1 ∧ i = 0 := by
  by_cases h : j = 1 ∧ i = 0 <;> simp [network, h]

private theorem current_zero (r : Fin 2 → ℝ) : speciesCurrent network r 0 = r 0 - r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, network, sub_eq_add_neg]

private theorem current_one (r : Fin 2 → ℝ) : speciesCurrent network r 1 = r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, network]

private theorem common_zero_set (r : Fin 2 → ℝ) : candidate r = 0 ↔
    ∀ j i, 0 < network.src j i → rankOneVelocity network j i r = 0 := by
  rw [forall_rankOneVelocity_eq_zero_iff]
  constructor
  · rintro hz i ⟨j, hj⟩
    obtain ⟨_, rfl⟩ := (pair_iff j i).mp hj
    simpa [candidate, current_zero] using hz
  · intro h
    have h₀ := h 0 ⟨1, (pair_iff 1 0).mpr ⟨rfl, rfl⟩⟩
    simp [candidate, ← current_zero, h₀]

private theorem regular : LocallyLipschitz candidate := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sub
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)).pow 2

private theorem velocity (r : Fin 2 → ℝ) : rankOneVelocity network 1 0 r 0 = 0 ∧
    rankOneVelocity network 1 0 r 1 = r 0 - r 1 := by
  simp [rankOneVelocity, current_zero]

private theorem candidate_common : IsCommonRateLyapunov network candidate := by
  refine ⟨regular, fun _ => sq_nonneg _, common_zero_set, ?_⟩
  intro r L hL j i hij
  obtain ⟨rfl, rfl⟩ := (pair_iff j i).mp hij
  let coord (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let P := coord 0 - coord 1
  have hder : HasFDerivAt candidate (((2 : ℕ) • (P r) ^ (2 - 1 : ℕ)) • P) r :=
    P.hasFDerivAt.pow 2
  rw [← hL.fderiv, hder.fderiv]
  change ((2 : ℕ) • (r 0 - r 1) ^ (2 - 1 : ℕ)) *
    (rankOneVelocity network 1 0 r 0 - rankOneVelocity network 1 0 r 1) ≤ 0
  rw [(velocity r).1, (velocity r).2]
  calc
    _ = -2 * (r 0 - r 1) ^ 2 := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private theorem along_generator {u v : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u 0 D t) (hv : HasDerivWithinAt v (u t - v t) D t) :
    HasDerivWithinAt (fun s => (u s - v s) ^ 2) (-2 * (u t - v t) ^ 2) D t := by
  rw [show -2 * (u t - v t) ^ 2 = (2 : ℝ) * (u t - v t) ^ (2 - 1 : ℕ) * (0 - (u t - v t)) by
    ring]
  exact (hu.sub hv).fun_pow 2

private theorem antitone_along_generator {D : Set ℝ} (hD : Convex ℝ D) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ D, HasDerivWithinAt u 0 D t)
    (hv : ∀ t ∈ D, HasDerivWithinAt v (u t - v t) D t) :
    AntitoneOn (fun t => (u t - v t) ^ 2) D := by
  have h t ht := along_generator (hu t ht) (hv t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD (fun t ht => (h t ht).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).mono interior_subset)
  intro t _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- There is a two-species, two-reaction network with a locally Lipschitz nonnegative
function on real rate space which vanishes precisely on the common kernel and is
nonincreasing on every generator trajectory on every real interval. It vanishes at a
strictly positive rate vector with nonzero species current. Take the inflow `∅ → X` and
conversion `X → Y`; the candidate `(u-v)²` vanishes at `(1,1)`, where `Γr = (0,1)`.
Sources: Counterexample derived here for the zero sets in Definition 1 and Theorem 1 of
Al-Radhawi, Angeli and Sontag (2020), https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem exists_common_not_robust :
    ∃ (N : ReactionNetwork (Fin 2) (Fin 2)) (V : (Fin 2 → ℝ) → ℝ),
      IsCommonRateLyapunov N V ∧ ¬ IsRobustRateLyapunov N V ∧
      (∀ j i, 0 < N.src j i → ∀ (D : Set ℝ), Convex ℝ D → ∀ y : ℝ → Fin 2 → ℝ,
        (∀ t ∈ D, ∀ k, HasDerivWithinAt (fun s => y s k) (rankOneVelocity N j i (y t) k) D t) →
        AntitoneOn (V ∘ y) D) ∧
      ∃ r, (∀ j, 0 < r j) ∧ V r = 0 ∧ speciesCurrent N r ≠ 0 := by
  have hz : candidate (fun _ => 1) = 0 := by simp [candidate]
  have hne : speciesCurrent network (fun _ => 1) ≠ 0 := by
    intro h
    have he := congrFun h 1
    simp [current_one] at he
  refine ⟨network, candidate, candidate_common, fun h => hne ((h.2.2.1 _).mp hz), ?_,
    fun _ => 1, fun _ => zero_lt_one, hz, hne⟩
  intro j i hij D hD y hy
  obtain ⟨rfl, rfl⟩ := (pair_iff j i).mp hij
  apply antitone_along_generator (u := fun t => y t 0) (v := fun t => y t 1) hD
  · intro t ht
    simpa only [(velocity (y t)).1] using hy t ht 0
  · intro t ht
    simpa only [(velocity (y t)).2] using hy t ht 1

end Domains.Biology.SystemsBiology
