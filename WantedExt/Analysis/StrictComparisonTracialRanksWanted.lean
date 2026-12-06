/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.DirectLimit
public import MathlibExt.Analysis.Normed.Group.DirectLimit
public import MathlibExt.Analysis.CStarAlgebra.Weight
public import MathlibExt.Analysis.CStarAlgebra.State.Unitization
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Normed.Group.Completion

@[expose] public section

namespace MathlibExt.Analysis.StrictComparisonTracialRanksWanted

open Filter Topology
open scoped NNReal ENNReal ComplexOrder

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open CStarAlgebra.ScalarWeight

universe u v

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Positive-size matrix stages; index `n` has size `n + 1`. -/
abbrev Stage (A : Type u) (n : ℕ) := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) A

local instance cornerSystem (A : Type u) [NonUnitalCStarAlgebra A] :
    DirectedSystem (Stage A) (fun _ _ h =>
      CStarMatrix.zeroExtendStarAlgHom (A := A) (Nat.succ_le_succ h)) :=
  CStarMatrix.positive_stage_directed_system A

/-- The algebraic direct limit uses upper-left zero padding. -/
abbrev CornerLimit (A : Type u) [NonUnitalCStarAlgebra A] :=
  DirectLimit (Stage A) (fun _ _ h =>
    CStarMatrix.zeroExtendStarAlgHom (A := A) (Nat.succ_le_succ h))

/-- The direct-limit norm is the original operator norm at each stage. -/
@[instance_reducible]
noncomputable def cornerNormedGroup (A : Type u) [NonUnitalCStarAlgebra A] :
    NormedAddCommGroup (CornerLimit A) :=
  DirectLimit.normedAddCommGroupOfNormPreserving
    (fun _ _ h => CStarMatrix.zeroExtendStarAlgHom (A := A) (Nat.succ_le_succ h))
    (fun _ _ h M => (CStarMatrix.zeroExtendStarAlgHom_isometry
      (A := A) (Nat.succ_le_succ h)).norm_map_of_map_zero (map_zero _) M)

/-- The norm completion of the actual algebraic corner limit. -/
def CornerCompletion (A : Type u) [NonUnitalCStarAlgebra A] : Type u :=
  letI := cornerNormedGroup A
  UniformSpace.Completion (CornerLimit A)

/-- Canonical stage representatives in that completion. -/
noncomputable def completionStage (A : Type u) [NonUnitalCStarAlgebra A]
    (n : ℕ) (M : Stage A n) : CornerCompletion A :=
  letI := cornerNormedGroup A
  ((⟦⟨n, M⟩⟧ : CornerLimit A) : UniformSpace.Completion (CornerLimit A))

/-- Bounded matrix families with their supremum norm. -/
abbrev Families (A : Type u) [NonUnitalCStarAlgebra A] := lp (Stage A) ∞

/-- A stage matrix is zero before its stage and is corner-padded thereafter. -/
noncomputable def stageFamily (A : Type u) [NonUnitalCStarAlgebra A]
    (n : ℕ) (M : Stage A n) : Families A :=
  ⟨fun m => if h : n ≤ m then
      CStarMatrix.zeroExtendStarAlgHom (Nat.succ_le_succ h) M else 0,
    memℓp_infty ⟨‖M‖, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      split_ifs with h
      · exact ((CStarMatrix.zeroExtendStarAlgHom_isometry
          (A := A) (Nat.succ_le_succ h)).norm_map_of_map_zero (map_zero _) M).le
      · simpa only [norm_zero] using norm_nonneg M⟩⟩

/-- Cuntz subequivalence is norm approximation within the given algebra. -/
def CuntzSubequivalent (S : Type u) [NonUnitalCStarAlgebra S] (a b : S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : S, ‖a - star x * b * x‖ < ε

/-- A tracial state is a positive functional taking one to one and satisfying the trace law. -/
abbrev TracialState (A : Type u) [CStarAlgebra A] :=
  {τ : A →ₚ[ℂ] ℂ // τ 1 = 1 ∧ ∀ x y : A, τ (x * y) = τ (y * x)}

/-- The finite-stage trace is the diagonal sum, without averaging. -/
def diagonalSum (A : Type u) [CStarAlgebra A] (τ : A →ₚ[ℂ] ℂ)
    (n : ℕ) (M : Stage A n) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i, τ (M i i)).re

/-- Complete corner model, identified isometrically with the specified completion.
The stage homomorphisms fix its multiplication and involution, and compression is
characterized by the upper-left corner projection. -/
structure CornerModel (A : Type u) [CStarAlgebra A] where
  carrier : Type u
  algebra : NonUnitalCStarAlgebra carrier
  completionEquiv : letI := cornerNormedGroup A; letI := algebra
    UniformSpace.Completion (CornerLimit A) ≃ᵢ carrier
  stageMap : letI := algebra; ∀ n, Stage A n →⋆ₙₐ[ℂ] carrier
  stageMap_eq : ∀ n M, stageMap n M = completionEquiv (completionStage A n M)
  compress : ∀ n, carrier → Stage A n
  compress_eq : letI := algebra; ∀ n a,
    stageMap n (compress n a) = stageMap n 1 * a * stageMap n 1

/-- Extended diagonal weight on the corner completion. -/
def diagonalWeight (A : Type u) [CStarAlgebra A] (m : CornerModel A)
    (τ : A →ₚ[ℂ] ℂ) (a : m.carrier) : ℝ≥0∞ :=
  ⨆ n : ℕ, diagonalSum A τ n (m.compress n a)

open Classical in
/-- Supremum of normalized-root weights, with zero rank at zero. -/
noncomputable def unitalRank (A : Type u) [CStarAlgebra A] (m : CornerModel A)
    (τ : TracialState A) (a : m.carrier) : ℝ≥0∞ :=
  letI := m.algebra
  if a = 0 then 0 else ⨆ j : ℕ,
    diagonalWeight A m τ.val (CFC.nnrpow (‖a‖⁻¹ • a) (((j : ℝ≥0) + 1)⁻¹))

/-- Strict comparison in the unital model, including the empty tracial-state case. -/
def UnitalStrictComparison (A : Type u) [CStarAlgebra A] (m : CornerModel A) : Prop :=
  letI := m.algebra
  ∀ a b : m.carrier, 0 ≤ a → 0 ≤ b → b ≠ 0 →
    (∀ τ : TracialState A, unitalRank A m τ a < unitalRank A m τ b) →
    CuntzSubequivalent m.carrier a b

/-- Lower semicontinuous extended tracial weights on the positive cone. -/
abbrev ExtendedTrace (A : Type u) [NonUnitalCStarAlgebra A] :=
  {τ : Weight A // τ.IsTracial ∧ τ.IsNormLowerSemicontinuous}

/-- Density is taken in the positive cone itself. -/
def DenselyFinite (A : Type u) [NonUnitalCStarAlgebra A] (τ : ExtendedTrace A) : Prop :=
  Dense {a : PositiveElement A | τ.val.value a < ⊤}

/-- Boundedness on positive contractions. -/
def TraceBounded (A : Type u) [NonUnitalCStarAlgebra A] (τ : ExtendedTrace A) : Prop :=
  ∃ C : ℝ≥0, ∀ a : PositiveElement A, ‖(a : A)‖ ≤ 1 → τ.val.value a ≤ C

/-- The source's hypothesis making stabilization available for every densely finite trace. -/
def AllDenselyFiniteTracesBounded (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ τ : ExtendedTrace A, DenselyFinite A τ → TraceBounded A τ

/-- A concrete presentation of bounded matrix families modulo norm-null families.
Surjectivity, the exact equivalence relation, quotient norm and coordinate algebra
laws specify the quotient; the stabilization is precisely the closed stage union. -/
structure FamilyModel (A : Type u) [NonUnitalCStarAlgebra A] where
  quotientCarrier : Type u
  quotientAlgebra : NonUnitalCStarAlgebra quotientCarrier
  quotientMap : letI := quotientAlgebra; Families A →L[ℂ] quotientCarrier
  quotient_surjective : Function.Surjective quotientMap
  quotient_eq_iff : ∀ f g, quotientMap f = quotientMap g ↔
    Tendsto (fun n => ‖f n - g n‖) atTop (𝓝 0)
  quotient_norm : letI := quotientAlgebra; ∀ f,
    ‖quotientMap f‖ = limsup (fun n => ‖f n‖) atTop
  quotient_mul : letI := quotientAlgebra; ∀ f g h : Families A,
    (∀ n, h n = f n * g n) → quotientMap h = quotientMap f * quotientMap g
  quotient_star : letI := quotientAlgebra; ∀ f g : Families A,
    (∀ n, g n = star (f n)) → quotientMap g = star (quotientMap f)
  stabilization : letI := quotientAlgebra; NonUnitalStarSubalgebra ℂ quotientCarrier
  stabilization_eq : letI := quotientAlgebra;
    (stabilization : Set quotientCarrier) =
      closure {x | ∃ n M, quotientMap (stageFamily A n M) = x}
  stabilization_closed : letI := quotientAlgebra;
    IsClosed (stabilization : Set quotientCarrier)
  stageMap : letI := quotientAlgebra; ∀ n, Stage A n →⋆ₙₐ[ℂ] stabilization
  stageMap_eq : ∀ n M, (stageMap n M).val = quotientMap (stageFamily A n M)

/-- Nonunital stabilization and the prescribed bounded-trace extension data. -/
structure NonunitalModel (A : Type u) [NonUnitalCStarAlgebra A] where
  families : FamilyModel A
  unitizationCorner : CornerModel (Unitization ℂ A)
  inclusion : letI := families.quotientAlgebra; letI := unitizationCorner.algebra;
    families.stabilization →⋆ₙₐ[ℂ] unitizationCorner.carrier
  inclusion_stage : ∀ n M,
    inclusion (families.stageMap n M) = unitizationCorner.stageMap n
      (CStarMatrix.ofMatrix (fun i j => Unitization.inr (M i j)))
  functional : ∀ (τ : ExtendedTrace A), TraceBounded A τ → A →P[ℂ] ℂ
  functional_value : ∀ τ hτ (a : PositiveElement A),
    ENNReal.ofReal (functional τ hτ (a : A)).re = τ.val.value a
  functional_tracial : ∀ τ hτ (x y : A),
    functional τ hτ (x * y) = functional τ hτ (y * x)
  normalized : ∀ (τ : ExtendedTrace A) (_ : TraceBounded A τ),
    τ.val ≠ zeroWeight A → A →P[ℂ] ℂ
  normalized_value : ∀ τ hτ hzero x,
    normalized τ hτ hzero x =
      (‖(functional τ hτ).toContinuousLinearMap‖⁻¹ : ℂ) * functional τ hτ x
  normalized_norm : ∀ τ hτ hzero,
    ‖(normalized τ hτ hzero).toContinuousLinearMap‖ = 1

open Classical in
/-- Stabilized trace: zero extends by zero; otherwise normalize, unitize, pull
back the diagonal weight and rescale by the original functional norm. -/
noncomputable def stabilizedTrace (A : Type u) [NonUnitalCStarAlgebra A]
    (m : NonunitalModel A) (τ : ExtendedTrace A) (hτ : TraceBounded A τ)
    (a : m.families.stabilization) : ℝ≥0∞ :=
  if hzero : τ.val = zeroWeight A then 0 else
    ENNReal.ofReal ‖(m.functional τ hτ).toContinuousLinearMap‖ *
      diagonalWeight (Unitization ℂ A) m.unitizationCorner
        (PositiveContinuousLinearMap.unitizationPositiveState
          (m.normalized τ hτ hzero) (m.normalized_norm τ hτ hzero))
        (m.inclusion a)

/-- The nonunital rank uses the extended nonnegative liminf of unnormalized roots. -/
noncomputable def nonunitalRank (A : Type u) [NonUnitalCStarAlgebra A]
    (m : NonunitalModel A) (τ : ExtendedTrace A) (hτ : TraceBounded A τ)
    (a : m.families.stabilization) : ℝ≥0∞ :=
  letI := m.families.quotientAlgebra
  letI := m.families.stabilization_closed
  letI := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra m.families.stabilization
  letI := CStarAlgebra.spectralOrder m.families.stabilization
  letI := CStarAlgebra.spectralOrderedRing m.families.stabilization
  liminf (fun j : ℕ => stabilizedTrace A m τ hτ
    (CFC.nnrpow a (((j : ℝ≥0) + 1)⁻¹))) atTop

/-- The finite-target-rank test: every densely finite trace with target rank one
has source rank strictly below one. -/
def NonunitalStrictComparison (A : Type u) [NonUnitalCStarAlgebra A]
    (m : NonunitalModel A) (hcone : AllDenselyFiniteTracesBounded A) : Prop :=
  letI := m.families.quotientAlgebra
  letI := m.families.stabilization_closed
  letI := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra m.families.stabilization
  letI := CStarAlgebra.spectralOrder m.families.stabilization
  letI := CStarAlgebra.spectralOrderedRing m.families.stabilization
  ∀ a b : PositiveElement m.families.stabilization, (b : m.families.stabilization) ≠ 0 →
    (∀ (τ : ExtendedTrace A) (hτ : DenselyFinite A τ),
      nonunitalRank A m τ (hcone τ hτ) b = 1 →
      nonunitalRank A m τ (hcone τ hτ) a < 1) →
    CuntzSubequivalent m.families.stabilization a b

/-- A bundled extended trace with exactly the prescribed stabilized values. -/
def StabilizedTraceExtension (A : Type u) [NonUnitalCStarAlgebra A]
    (m : NonunitalModel A) : Type u :=
  letI := m.families.quotientAlgebra
  letI := m.families.stabilization_closed
  letI := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra m.families.stabilization
  letI := CStarAlgebra.spectralOrder m.families.stabilization
  letI := CStarAlgebra.spectralOrderedRing m.families.stabilization
  ∀ (τ : ExtendedTrace A) (hτ : TraceBounded A τ),
    {w : ExtendedTrace m.families.stabilization //
      ∀ a : PositiveElement m.families.stabilization,
        w.val.value a = stabilizedTrace A m τ hτ a}

/-- Construction data together with the two exactly specified comparison predicates. -/
structure ComparisonDefinitions (A : Type u) [NonUnitalCStarAlgebra A]
    (B : Type v) [CStarAlgebra B] where
  unitalModel : CornerModel B
  nonunitalModel : NonunitalModel A
  traceExtension : StabilizedTraceExtension A nonunitalModel
  unitalComparison : {P : Prop // P ↔ UnitalStrictComparison B unitalModel}
  nonunitalComparison : ∀ hcone : AllDenselyFiniteTracesBounded A,
    {P : Prop // P ↔ NonunitalStrictComparison A nonunitalModel hcone}

/-- Strict comparison of tracial ranks in the matrix stabilization, in the unital
corner-completion and nonunital closed-stage-union models. This records construction
data and the comparison properties, not an assertion that every algebra has them.
Finite-stage traces are unnormalized diagonal sums. Unital ranks are suprema of
normalized-root diagonal weights, with rank zero at zero; the universal tracial-state
test has no nonemptiness hypothesis. Nonunital ranks are extended nonnegative liminfs
of root weights, and comparison tests target rank one and source rank below one.
The nonunital predicate has the source's additional hypothesis that every densely
finite trace is bounded, so the normalized unitization and pullback extension exists.
Source: the definitions in
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/JiangSu/Model.lean
(lines 398–630, 1204–1332, 1686–1834, 1983–2031, 2201–2205 and 2373–2550). -/
public def_wanted strictComparisonDefinitions (A : Type u) [NonUnitalCStarAlgebra A]
    (B : Type v) [CStarAlgebra B] : ComparisonDefinitions A B

end

end MathlibExt.Analysis.StrictComparisonTracialRanksWanted
