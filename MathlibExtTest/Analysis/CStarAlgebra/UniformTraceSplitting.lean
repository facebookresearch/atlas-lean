/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.UniformTraceSplitting

/-! # Coordinate traces and the uniform tracial quotient -/

open CStarAlgebra.UniformTrace Filter Topology
open scoped ComplexOrder BoundedContinuousFunction

public section

noncomputable section

private def first : (ℂ × ℂ) →P[ℂ] ℂ :=
  { ContinuousLinearMap.fst ℂ ℂ ℂ with monotone' := fun _ _ h ↦ h.1 }

private def last : (ℂ × ℂ) →P[ℂ] ℂ :=
  { ContinuousLinearMap.snd ℂ ℂ ℂ with monotone' := fun _ _ h ↦ h.2 }

private def firstTrace : NormalizedTrace (ℂ × ℂ) :=
  ⟨first, by exact_mod_cast (first.ofReal_opNorm_eq_map_one.trans (show first 1 = 1 by rfl)),
    fun a b ↦ congrArg first (mul_comm a b)⟩

private def lastTrace : NormalizedTrace (ℂ × ℂ) :=
  ⟨last, by exact_mod_cast (last.ofReal_opNorm_eq_map_one.trans (show last 1 = 1 by rfl)),
    fun a b ↦ congrArg last (mul_comm a b)⟩

private def coords (i : Bool) := if i then lastTrace else firstTrace

-- With only the first trace, this norm-one constant sequence represents zero.
example (ω : Ultrafilter ℕ) : BoundedContinuousFunction.const ℕ ((0, 1) : ℂ × ℂ) ∈
    nullIdeal (fun _ : Unit ↦ firstTrace) ω := by
  apply (mem_nullIdeal_iff _ _ _).2
  have h : twoNorm (fun _ : Unit ↦ firstTrace) ((0, 1) : ℂ × ℂ) = 0 := by
    unfold twoNorm
    change (⨆ _ : Unit, √((star (0 : ℂ) * 0).re)) = 0
    simp
  simpa only [BoundedContinuousFunction.const_apply, h] using
    (tendsto_const_nhds (f := (ω : Filter ℕ)) (x := (0 : ℝ)))

-- With both traces the two-seminorm sees that same element, without averaging a zero and a one.
example : twoNorm coords ((0, 1) : ℂ × ℂ) = 1 := by
  unfold twoNorm
  have h : ∀ i : Bool, √(((coords i).1 (star ((0, 1) : ℂ × ℂ) * (0, 1))).re) =
      if i then 1 else 0 := by
    intro i
    cases i with
    | false => change √((star (0 : ℂ) * 0).re) = 0; simp
    | true => change √((star (1 : ℂ) * 1).re) = 1; simp
  simp_rw [h]
  apply le_antisymm (ciSup_le (fun i ↦ by cases i <;> simp))
  exact le_ciSup (f := fun i : Bool ↦ if i then (1 : ℝ) else 0)
    (Set.finite_range _).bddAbove true

-- The second-coordinate trace of the diagonal projection is one for every ultrafilter.
example (ω : Ultrafilter ℕ) : sequenceTrace coords ω (fun _ ↦ true)
    (diagonal coords ω ((0, 1) : ℂ × ℂ)) = 1 := by
  have h := tendsto_sequenceTrace coords ω (fun _ ↦ true)
    (BoundedContinuousFunction.const ℕ ((0, 1) : ℂ × ℂ))
  exact tendsto_nhds_unique h (tendsto_const_nhds (x := (1 : ℂ)))

-- The coordinate can change at each index: select the nonzero coordinate of the representative.
private def marked (s : ℕ → Bool) : ℕ →ᵇ (ℂ × ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ if s n then (0, 1) else (1, 0)) 1 (fun n ↦ by cases s n <;> simp [Prod.norm_def])

example (ω : FreeUltrafilter) (s : ℕ → Bool) : sequenceTrace coords ω.1 s
    ((nullIdeal coords ω.1).unitalQuotientMap (marked s)) = 1 := by
  have h := tendsto_sequenceTrace coords ω.1 s (marked s)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr
  intro n
  change 1 = (if s n then lastTrace else firstTrace).1 (if s n then (0, 1) else (1, 0))
  cases s n <;> rfl

-- Forced unitization distinguishes the adjoined unit from the image of an input element.
example : (unitizedTrace firstTrace).1 (Unitization.inr ((0, 1) : ℂ × ℂ)) = 0 ∧
    (unitizedTrace firstTrace).1 (1 : Unitization ℂ (ℂ × ℂ)) = 1 := by
  constructor
  · exact (firstTrace.1.unitizationState_inr firstTrace.2.1 _).trans
      (show firstTrace.1 _ = 0 by rfl)
  · exact firstTrace.1.unitizationState_one firstTrace.2.1

-- Changing a single entry can change its operator norm but not its class at a free ultrafilter.
example {D I : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nonempty I]
    (τ : I → NormalizedTrace D) (ω : FreeUltrafilter) (x y : ℕ →ᵇ D) (k : ℕ)
    (hxy : ∀ n ≠ k, x n = y n) :
    (nullIdeal τ ω.1).unitalQuotientMap x = (nullIdeal τ ω.1).unitalQuotientMap y := by
  apply (quotientMap_eq_iff τ ω.1 x y).2
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [le_cofinite_iff_eventually_ne.mp ω.2 k] with n hn
  simp [hxy n hn, twoNorm]

private def scalarTrace : NormalizedTrace ℂ :=
  ⟨PositiveContinuousLinearMap.id ℂ ℂ, by simp, fun a b ↦ mul_comm a b⟩

private abbrev scalarFamily := fun _ : Unit ↦ scalarTrace

private theorem scalarTrace_mul (ω : FreeUltrafilter)
    (x y : TracialQuotient scalarFamily ω.1) :
    let t := sequenceTrace scalarFamily ω.1 (fun _ ↦ ())
    t (x * y) = t x * t y := by
  obtain ⟨a, rfl⟩ := (nullIdeal scalarFamily ω.1).unitalQuotientMap_surjective x
  obtain ⟨b, rfl⟩ := (nullIdeal scalarFamily ω.1).unitalQuotientMap_surjective y
  dsimp only
  rw [← map_mul]
  apply tendsto_nhds_unique (tendsto_sequenceTrace scalarFamily ω.1 _ (a * b))
  exact (tendsto_sequenceTrace scalarFamily ω.1 _ a).mul
    (tendsto_sequenceTrace scalarFamily ω.1 _ b)

-- Positive order two is a real obstruction: in the scalar algebra the trace of a projection
-- is idempotent, whereas splitting the unit in two would give trace one half.
example (ω : FreeUltrafilter) : ¬ SplitsOn scalarFamily ω Set.univ := by
  intro hs
  obtain ⟨p, hp, _, hsplit⟩ := hs 1
  let t := sequenceTrace scalarFamily ω.1 (fun _ ↦ ())
  have heq := (hsplit 0 1 (Set.mem_univ _)).2 (fun _ ↦ ())
  rw [map_one, one_mul, sequenceTrace_one] at heq
  have hid : t (p 0) * t (p 0) = t (p 0) := by
    rw [← scalarTrace_mul, (hp 0).isIdempotentElem.eq]
  change t (p 0) = _ at heq
  rw [heq] at hid
  norm_num at hid

@[instance_reducible] private def equalityOrder : PartialOrder ℂ where
  le := (· = ·)
  lt := fun a b ↦ a = b ∧ ¬ b = a
  le_refl := Eq.refl
  le_trans := fun _ _ _ ↦ Eq.trans
  le_antisymm := fun _ _ h _ ↦ h

-- Equality is an order, but it cannot make the nonzero star-square 1 positive.
example : ¬ @StarOrderedRing ℂ _ equalityOrder _ := by
  intro h
  let _ : PartialOrder ℂ := equalityOrder
  let _ : StarOrderedRing ℂ := h
  have h01 : (0 : ℂ) ≤ 1 := by simpa only [star_one, one_mul] using star_mul_self_nonneg (1 : ℂ)
  exact zero_ne_one (show (0 : ℂ) = 1 from h01)

-- Neither public API may silently interpret monotonicity for the equality order as positivity.
example : True := by
  let _ : PartialOrder ℂ := equalityOrder
  fail_if_success let _ := NormalizedTrace ℂ
  trivial

example : True := by
  let _ : PartialOrder ℂ := equalityOrder
  fail_if_success let _ := HasCompactTraceSpace ℂ
  trivial

-- Use compactness in the weak dual of the original algebra, rather than in its norm dual.
example (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : HasCompactTraceSpace A) :
    IsCompact (Set.range fun t : NormalizedTrace A ↦
      StrongDual.toWeakDual t.1.toContinuousLinearMap) := h

-- Choose the projections before specifying any input or trace-index sequence, at arbitrary order.
example {D I : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nonempty I]
    (τ : I → NormalizedTrace D) (ω : FreeUltrafilter) (S : Set D) (h : SplitsOn τ ω S) (k : ℕ) :
    ∃ p : Fin (k + 1) → TracialQuotient τ ω.1, (∑ i, p i) = 1 ∧ (∀ i, IsStarProjection (p i)) ∧
      ∀ a ∈ S, ∀ (s : ℕ → I) i, Commute (diagonal τ ω.1 a) (p i) ∧
        sequenceTrace τ ω.1 s (diagonal τ ω.1 a * p i) =
          sequenceTrace τ ω.1 s (diagonal τ ω.1 a) / ((k + 1 : ℕ) : ℂ) := by
  obtain ⟨p, hp, hsum, htest⟩ := h k
  refine ⟨p, hsum, hp, ?_⟩
  intro a ha s i
  exact ⟨(htest i a ha).1, (htest i a ha).2 s⟩

-- The extension traces the forced unitization, but the splitting tests use exactly the image of A.
example (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nonempty (NormalizedTrace A)] (ω : FreeUltrafilter) :
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    NonunitalSplitting A ω ↔
      SplitsOn (unitizedTrace (A := A)) ω (Set.range (Unitization.inr : A → Unitization ℂ A)) :=
  Iff.rfl
