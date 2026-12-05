/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.State.Unitization
public import MathlibExt.Analysis.CStarAlgebra.IdealQuotient
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Uniform tracial quotients and all-order trace splitting

The two-norm comes from the entire specified trace family. In the unitized model the
quotient has the adjoined unit, but the commutation and splitting tests use the original algebra.

See the ATLAS article “Uniform tracial quotient and all-order trace splitting” and its cited
OpenAI Math models (`OAI/Analysis/JiangSu/Model.lean` and
`OAI/Analysis/TracialSplitting/Model.lean`).
The definitions below do not assert that splitting projections exist.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder BoundedContinuousFunction

namespace CStarAlgebra.UniformTrace

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- The normalized finite traces: complex-linear functionals of operator norm one that are
positive for a C*-compatible order and take the same value on `ab` and `ba`. -/
abbrev NormalizedTrace [StarOrderedRing A] :=
  {f : A →P[ℂ] ℂ // ‖f.toContinuousLinearMap‖ = 1 ∧ ∀ a b : A, f (a * b) = f (b * a)}

variable {A} [StarOrderedRing A]

local instance : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _

/-- Extend a normalized trace to the unitization by `(z,a) ↦ z + τ(a)`. -/
@[expose] def unitizedTrace (t : NormalizedTrace A) : NormalizedTrace (Unitization ℂ A) :=
  ⟨t.1.unitizationState t.2.1, t.1.norm_unitizationState t.2.1, fun a b ↦ by
    simp only [PositiveContinuousLinearMap.unitizationState_apply, Unitization.fst_mul,
      Unitization.snd_mul, map_add, map_smul, smul_eq_mul]
    rw [t.2.2 a.snd b.snd, mul_comm a.fst b.fst]
    abel⟩

section Family

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable {I : Type*} [Nonempty I] (τ : I → NormalizedTrace D)

private abbrev gns (t : NormalizedTrace D) := t.1.toPositiveLinearMap.toPreGNS

private theorem gns_le (t : NormalizedTrace D) (x : D) : ‖gns t x‖ ≤ ‖x‖ := by
  rw [PositiveLinearMap.preGNS_norm_def']
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  change ‖t.1 (star x * x)‖ ≤ ‖x‖ ^ 2
  calc
    _ ≤ ‖t.1.toContinuousLinearMap‖ * ‖star x * x‖ := t.1.toContinuousLinearMap.le_opNorm _
    _ = _ := by rw [t.2.1, one_mul, CStarRing.norm_star_mul_self, pow_two]

/-- The uniform two-seminorm over the given family, without dividing by its cardinality. -/
@[expose] def twoNorm (x : D) : ℝ := ⨆ i, √(((τ i).1 (star x * x)).re)

omit [Nonempty I] in
private theorem gns_le_twoNorm (i : I) (x : D) : ‖gns (τ i) x‖ ≤ twoNorm τ x :=
  le_ciSup (f := fun k ↦ ‖gns (τ k) x‖) ⟨‖x‖, Set.forall_mem_range.mpr fun _ ↦ gns_le _ _⟩ i

private theorem twoNorm_nonneg (x : D) : 0 ≤ twoNorm τ x :=
  (norm_nonneg _).trans (gns_le_twoNorm τ (Classical.arbitrary I) x)

private theorem twoNorm_le (x : D) : twoNorm τ x ≤ ‖x‖ := ciSup_le fun _ ↦ gns_le _ _

private theorem twoNorm_add_le (a b : D) : twoNorm τ (a + b) ≤ twoNorm τ a + twoNorm τ b := by
  apply ciSup_le
  intro i
  change ‖gns (τ i) (a + b)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (gns_le_twoNorm τ i a) (gns_le_twoNorm τ i b))

omit [Nonempty I] in
private theorem twoNorm_star (a : D) : twoNorm τ (star a) = twoNorm τ a := by
  simp only [twoNorm, star_star, (τ _).2.2 a (star a)]

private theorem twoNorm_mul_le (a b : D) : twoNorm τ (a * b) ≤ ‖a‖ * twoNorm τ b := by
  apply ciSup_le
  intro i
  let f := (τ i).1.toPositiveLinearMap
  change ‖f.leftMulMapPreGNS a (f.toPreGNS b)‖ ≤ _
  have hbound : ‖f.leftMulMapPreGNS a‖ ≤ ‖a‖ := by
    apply LinearMap.mkContinuous_norm_le
    exact norm_nonneg a
  exact ((f.leftMulMapPreGNS a).le_opNorm _).trans
    (mul_le_mul hbound (gns_le_twoNorm τ i b) (norm_nonneg _) (norm_nonneg _))

private theorem twoNorm_mul_right_le (a b : D) : twoNorm τ (a * b) ≤ ‖b‖ * twoNorm τ a := by
  simpa only [← star_mul, twoNorm_star, norm_star] using twoNorm_mul_le τ (star b) (star a)

private theorem twoNorm_smul_le (c : ℂ) (a : D) : twoNorm τ (c • a) ≤ ‖c‖ * twoNorm τ a := by
  apply ciSup_le
  intro i
  change ‖gns (τ i) (c • a)‖ ≤ _
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (gns_le_twoNorm τ i a) (norm_nonneg _)

private def Null (ω : Ultrafilter ℕ) (x : ℕ →ᵇ D) : Prop :=
  Tendsto (fun n ↦ twoNorm τ (x n)) ω (𝓝 0)

private theorem null_add (ω : Ultrafilter ℕ) {x y : ℕ →ᵇ D}
    (hx : Null τ ω x) (hy : Null τ ω y) : Null τ ω (x + y) := by
  apply squeeze_zero (fun n ↦ twoNorm_nonneg τ _) (fun n ↦ twoNorm_add_le τ (x n) (y n))
  simpa using hx.add hy

private theorem null_mul_left (ω : Ultrafilter ℕ) (x : ℕ →ᵇ D) {y : ℕ →ᵇ D}
    (hy : Null τ ω y) : Null τ ω (x * y) := by
  apply squeeze_zero (fun n ↦ twoNorm_nonneg τ _) (fun n ↦ (twoNorm_mul_le τ (x n) (y n)).trans
    (mul_le_mul_of_nonneg_right (x.norm_coe_le_norm n) (twoNorm_nonneg τ _)))
  simpa using hy.const_mul ‖x‖

private theorem null_closed (ω : Ultrafilter ℕ) : IsClosed {x : ℕ →ᵇ D | Null τ ω x} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  have hy' := Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)
  filter_upwards [hy'] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (twoNorm_nonneg τ _)] at hn ⊢
  have h := twoNorm_add_le τ (x n - y n) (y n)
  rw [sub_add_cancel] at h
  have hb := ((twoNorm_le τ (x n - y n)).trans ((x - y).norm_coe_le_norm n))
  rw [dist_eq_norm] at hxy
  linarith

/-- The closed two-sided star ideal of bounded sequences whose uniform two-seminorm tends to zero
along the specified ultrafilter. The discrete topology on `ℕ` imposes no continuity restriction. -/
def nullIdeal (ω : Ultrafilter ℕ) : ClosedStarIdeal (ℕ →ᵇ D) where
  carrier := {
    carrier := {x | Tendsto (fun n ↦ twoNorm τ (x n)) ω (𝓝 0)}
    zero_mem' := by simp [twoNorm]
    add_mem' := null_add τ ω
    smul_mem' := fun c {x} hx ↦ by
      apply squeeze_zero (fun n ↦ twoNorm_nonneg τ _) (fun n ↦ twoNorm_smul_le τ c (x n))
      simpa using (show Null τ ω x from hx).const_mul ‖c‖
    mul_mem' := fun {x y} _ hy ↦ null_mul_left τ ω x hy
    star_mem' := fun {x} hx ↦ by
      change Tendsto (fun n ↦ twoNorm τ (star (x n))) ω (𝓝 0)
      simpa only [twoNorm_star, Null] using (show Null τ ω x from hx) }
  isTwoSided := {
    mul_mem_left := null_mul_left τ ω
    mul_mem_right := fun {x} hx y ↦ by
      apply squeeze_zero (fun n ↦ twoNorm_nonneg τ _) (fun n ↦
        (twoNorm_mul_right_le τ (x n) (y n)).trans
          (mul_le_mul_of_nonneg_right (y.norm_coe_le_norm n) (twoNorm_nonneg τ _)))
      simpa using (show Null τ ω x from hx).const_mul ‖y‖ }
  isClosed := null_closed τ ω

/-- The null ideal is defined by convergence in the uniform two-seminorm, not the operator norm. -/
theorem mem_nullIdeal_iff (ω : Ultrafilter ℕ) (x : ℕ →ᵇ D) :
    x ∈ nullIdeal τ ω ↔ Tendsto (fun n ↦ twoNorm τ (x n)) ω (𝓝 0) := by rfl

variable (ω : Ultrafilter ℕ)

/-- Quotient of the bounded-sequence algebra by the uniform trace-null ideal. -/
abbrev TracialQuotient := (nullIdeal τ ω).Quotient

instance : CStarAlgebra (TracialQuotient τ ω) := (nullIdeal τ ω).unitalQuotientCStarAlgebra

/-- Two bounded sequences define the same class precisely when their difference goes to zero
in the uniform tracial two-seminorm. -/
theorem quotientMap_eq_iff (x y : ℕ →ᵇ D) :
    (nullIdeal τ ω).unitalQuotientMap x = (nullIdeal τ ω).unitalQuotientMap y ↔
      Tendsto (fun n ↦ twoNorm τ (x n - y n)) ω (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub]
  exact ((nullIdeal τ ω).unitalQuotientMap_eq_zero_iff (x - y)).trans
    (mem_nullIdeal_iff τ ω (x - y))

/-- The diagonal map sends an element to the class of its constant sequence. -/
@[expose] def diagonal : D →⋆ₐ[ℂ] TracialQuotient τ ω :=
  (nullIdeal τ ω).unitalQuotientMap.comp
    { toFun := BoundedContinuousFunction.const ℕ
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl
      map_star' := fun _ ↦ rfl }

omit [Nonempty I] in
private theorem trace_le (i : I) (a : D) : ‖(τ i).1 a‖ ≤ twoNorm τ a := by
  apply le_trans _ (gns_le_twoNorm τ i a)
  rw [PositiveLinearMap.preGNS_norm_def']
  change ‖(τ i).1 a‖ ≤ √‖(τ i).1 (star a * a)‖
  simpa only [(τ i).2.1, Real.sqrt_one, one_mul] using (τ i).1.norm_map_le_sqrt_opNorm_mul a

private theorem hasTraceLimit (s : ℕ → I) (x : ℕ →ᵇ D) :
    Tendsto (fun n ↦ (τ (s n)).1 (x n)) ω
      (𝓝 ((ω : Filter ℕ).limUnder (fun n ↦ (τ (s n)).1 (x n)))) := by
  let f := fun n ↦ (τ (s n)).1 (x n)
  have hmem : Metric.closedBall (0 : ℂ) ‖x‖ ∈ ω.map f := by
    change ∀ᶠ n in (ω : Filter ℕ), f n ∈ Metric.closedBall (0 : ℂ) ‖x‖
    apply Filter.Eventually.of_forall
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((trace_le τ (s n) (x n)).trans (twoNorm_le τ _)).trans (x.norm_coe_le_norm n)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds' _ hmem
  have h : Tendsto f ω (𝓝 z) := hz
  change Tendsto f ω (𝓝 ((ω : Filter ℕ).limUnder f))
  rwa [h.limUnder_eq]

private def traceOnSequences (s : ℕ → I) : (ℕ →ᵇ D) →ₗ[ℂ] ℂ where
  toFun x := (ω : Filter ℕ).limUnder (fun n ↦ (τ (s n)).1 (x n))
  map_add' x y := by
    apply Tendsto.limUnder_eq
    simpa only [add_apply, map_add] using
      (hasTraceLimit τ ω s x).add (hasTraceLimit τ ω s y)
  map_smul' c x := by
    apply Tendsto.limUnder_eq
    simpa only [smul_apply, map_smul, RingHom.id_apply] using
      (hasTraceLimit τ ω s x).const_smul c

/-- For any sequence of indices, evaluation along that sequence followed by the ultralimit
is a well-defined complex-linear functional on the quotient. -/
def sequenceTrace (s : ℕ → I) : TracialQuotient τ ω →ₗ[ℂ] ℂ :=
  (NonUnitalStarSubalgebra.quotientSubmodule (nullIdeal τ ω).carrier).liftQ
    (traceOnSequences τ ω s) fun x hx ↦ by
      change (ω : Filter ℕ).limUnder (fun n ↦ (τ (s n)).1 (x n)) = 0
      apply Tendsto.limUnder_eq
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ trace_le τ (s n) (x n))
        ((mem_nullIdeal_iff τ ω x).mp hx)

/-- Every representative yields the value of the quotient trace, including for varying indices. -/
theorem tendsto_sequenceTrace (s : ℕ → I) (x : ℕ →ᵇ D) :
    Tendsto (fun n ↦ (τ (s n)).1 (x n)) ω
      (𝓝 (sequenceTrace τ ω s ((nullIdeal τ ω).unitalQuotientMap x))) :=
  hasTraceLimit τ ω s x

/-- Cyclicity survives passage to the quotient. -/
theorem sequenceTrace_mul_comm (s : ℕ → I) (x y : TracialQuotient τ ω) :
    sequenceTrace τ ω s (x * y) = sequenceTrace τ ω s (y * x) := by
  obtain ⟨a, rfl⟩ := (nullIdeal τ ω).unitalQuotientMap_surjective x
  obtain ⟨b, rfl⟩ := (nullIdeal τ ω).unitalQuotientMap_surjective y
  rw [← map_mul, ← map_mul]
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_sequenceTrace τ ω s (a * b))
    (tendsto_sequenceTrace τ ω s (b * a))
  exact .of_forall fun n ↦ (τ (s n)).2.2 _ _

/-- Each sequence trace is normalized at the quotient unit. -/
theorem sequenceTrace_one (s : ℕ → I) : sequenceTrace τ ω s 1 = 1 := by
  have h (n : ℕ) : (τ (s n)).1 1 = 1 := by
    rw [← (τ (s n)).1.ofReal_opNorm_eq_map_one, (τ (s n)).2.1, Complex.ofReal_one]
  have ht := tendsto_sequenceTrace τ ω s (1 : ℕ →ᵇ D)
  rw [map_one] at ht
  apply tendsto_nhds_unique ht
  change Tendsto (fun n ↦ (τ (s n)).1 (1 : D)) ω (𝓝 1)
  simp only [h]
  exact tendsto_const_nhds

/-- The descended trace is nonnegative on every positive square. -/
theorem sequenceTrace_star_mul_self_nonneg (s : ℕ → I) (q : TracialQuotient τ ω) :
    0 ≤ sequenceTrace τ ω s (star q * q) := by
  obtain ⟨x, rfl⟩ := (nullIdeal τ ω).unitalQuotientMap_surjective q
  rw [← map_star, ← map_mul]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_sequenceTrace τ ω s (star x * x))
    (fun n ↦ (τ (s n)).1.map_nonneg (star_mul_self_nonneg (x n)))

section QuotientOrder

local instance : PartialOrder (TracialQuotient τ ω) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (TracialQuotient τ ω) := CStarAlgebra.spectralOrderedRing _

/-- The ultralimit for each sequence of indices is a normalized positive continuous trace for the
quotient C-star algebra's spectral order. No continuity or positivity is assumed on the quotient. -/
def quotientTrace (s : ℕ → I) : NormalizedTrace (TracialQuotient τ ω) := by
  let f := sequenceTrace τ ω s
  have hpos (a : TracialQuotient τ ω) (ha : 0 ≤ a) : 0 ≤ f a := by
    refine AddSubmonoid.closure_induction (motive := fun x _ ↦ 0 ≤ f x) ?_ ?_ ?_
      ((StarOrderedRing.nonneg_iff).mp ha)
    · rintro _ ⟨x, rfl⟩
      exact sequenceTrace_star_mul_self_nonneg τ ω s x
    · simp
    · intro a b _ _ ha hb
      simpa only [map_add] using add_nonneg ha hb
  let g : TracialQuotient τ ω →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass
    (PositiveLinearMap.mk₀ f hpos)
  refine ⟨g, ?_, sequenceTrace_mul_comm τ ω s⟩
  have h : (‖g.toContinuousLinearMap‖ : ℂ) = 1 :=
    g.ofReal_opNorm_eq_map_one.trans (sequenceTrace_one τ ω s)
  exact_mod_cast h

/-- Evaluating the normalized quotient trace gives the descended ultralimit functional. -/
theorem quotientTrace_apply (s : ℕ → I) (a : TracialQuotient τ ω) :
    (quotientTrace τ ω s).1 a = sequenceTrace τ ω s a := by rfl

end QuotientOrder

end Family

/-- A specified free ultrafilter on `ℕ`: it contains every cofinite set. -/
abbrev FreeUltrafilter := {ω : Ultrafilter ℕ // (ω : Filter ℕ) ≤ cofinite}

/-- Uniform splitting of all positive finite orders on a specified set of inputs. For each order
one family of projections works for all inputs and for all sequences of trace indices. -/
@[expose] def SplitsOn {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {I : Type*} [Nonempty I] (τ : I → NormalizedTrace D) (ω : FreeUltrafilter) (S : Set D) :
    Prop := ∀ m : ℕ, ∃ p : Fin (m + 1) → TracialQuotient τ ω.1,
      (∀ i, IsStarProjection (p i)) ∧ (∑ i, p i) = 1 ∧
      ∀ i a, a ∈ S → Commute (diagonal τ ω.1 a) (p i) ∧
        ∀ s : ℕ → I, sequenceTrace τ ω.1 s (diagonal τ ω.1 a * p i) =
          sequenceTrace τ ω.1 s (diagonal τ ω.1 a) / ((m + 1 : ℕ) : ℂ)

/-- The unital model uses every tracial state and tests every element of the algebra. -/
@[expose] def UnitalSplitting (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [Nonempty (NormalizedTrace D)] (ω : FreeUltrafilter) : Prop :=
  SplitsOn (id : NormalizedTrace D → NormalizedTrace D) ω Set.univ

/-- In the nonunital model the unit and projections live in the unitized quotient. Only constant
images of the original algebra are tested, against all sequences of extended normalized traces. -/
@[expose] def NonunitalSplitting (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nonempty (NormalizedTrace A)] (ω : FreeUltrafilter) : Prop :=
  SplitsOn (unitizedTrace (A := A)) ω (Set.range (Unitization.inr : A → Unitization ℂ A))

/-- Compactness of the C*-positive normalized traces in the original algebra's weak-star dual. -/
@[expose] def HasCompactTraceSpace (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  IsCompact (Set.range fun t : NormalizedTrace A ↦ StrongDual.toWeakDual t.1.toContinuousLinearMap)

end CStarAlgebra.UniformTrace
