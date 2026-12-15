/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionPathDecoder
public import MathlibExt.Probability.Process.ReactionCouplingLattice
public import MathlibExt.Probability.Process.ReactionClockTranslate
public import MathlibExt.Probability.Process.IndependentPathBlocks

/-! # Decoding a local-clock path from a sequence of finite driver blocks -/

@[expose] public section

open Set MeasureTheory Filter ProbabilityTheory
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- Initial integer state and the count-path blocks for all partition cells.
abbrev LocalDriverData (d R : ℕ) := (Fin d → ℤ) × (ℕ → Fin R → ℝ≥0 → ℕ)

-- Compute the integer endpoint at each partition point by repeated one-cell decoding.
noncomputable def decodeLocalEndpoint {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (s : ℕ → ℝ≥0) (data : LocalDriverData d R) : ℕ → Fin d → ℤ
  | 0 => data.1
  | m + 1 => decodeReactionState r ζ (s (m + 1) - s m)
    (decodeLocalEndpoint r ζ s data m, data.2 m)

lemma measurable_decodeLocalEndpoint {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (s : ℕ → ℝ≥0) (m : ℕ) :
    Measurable (fun data ↦ decodeLocalEndpoint r ζ s data m) := by
  induction m with
  | zero => exact measurable_fst
  | succ m hm =>
    exact (measurable_decodeReactionState r ζ _).comp
      (hm.prodMk ((measurable_pi_apply m).comp measurable_snd))

-- Decode the state at a specified time inside a specified partition cell.
noncomputable def decodeLocalInCell {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (s : ℕ → ℝ≥0) (m : ℕ) (t : ℝ≥0) (data : LocalDriverData d R) :
    Fin d → ℤ :=
  decodeReactionState r ζ (t - s m) (decodeLocalEndpoint r ζ s data m, data.2 m)

lemma measurable_decodeLocalInCell {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (s : ℕ → ℝ≥0) (m : ℕ) (t : ℝ≥0) :
    Measurable (decodeLocalInCell r ζ s m t) :=
  (measurable_decodeReactionState _ _ _).comp ((measurable_decodeLocalEndpoint r ζ s m).prodMk
    ((measurable_pi_apply m).comp measurable_snd))

-- The original local path is recovered from its inputs. The measurable cell decoder recovers all
-- state evaluations of a right-continuous local time-change solution with finite clocks. This
-- uses the original cell equations including their right endpoints.
--
-- Source: derived here by translating each cell to zero and inducting through the endpoints.
theorem decodeLocalInCell_eq {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (s : ℕ → ℝ≥0) (hs : IsPartition s) (data : LocalDriverData d R)
    (X : ℝ≥0 → Fin d → ℝ) (hX : IsRightContinuous X) (hX0 : X 0 = integerVector d data.1)
    (hm : ∀ m i, Monotone (data.2 m i)) (hR : ∀ m i, IsRightContinuous (data.2 m i))
    (hzero : ∀ m i, data.2 m i 0 = 0)
    (hI : ∀ T : ℝ≥0, ∀ k,
      IntegrableOn (fun t : ℝ ↦ (r k (X t.toNNReal) : ℝ)) (Icc 0 (T : ℝ)))
    (hE : ∀ m t, t ∈ Icc (s m) (s (m + 1)) →
      X t = X (s m) + ∑ k, data.2 m k (intensityClock (r k ∘ X) (s m) t) • integerVector d (ζ k)) :
    ∀ m t, t ∈ Icc (s m) (s (m + 1)) →
      integerVector d (decodeLocalInCell r ζ s m t data) = X t := by
  have hstep (m : ℕ) (x : Fin d → ℤ) (hx : integerVector d x = X (s m))
      (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      integerVector d (decodeReactionState r ζ (t - s m) (x, data.2 m)) = X t := by
    have hst : s m ≤ t := ht.1
    have hadd : s m + (t - s m) = t := add_tsub_cancel_of_le hst
    let Y (u : ℝ≥0) := X (s m + u)
    have hi (k : Fin R) : IntegrableOn (fun v : ℝ ↦ (r k (Y v.toNNReal) : ℝ))
        (Icc 0 ((t - s m : ℝ≥0) : ℝ)) := by
      apply integrableOn_reaction_shift (r k ∘ X)
      rw [hadd]
      exact (hI t k).mono_set (Icc_subset_Icc_left (NNReal.coe_nonneg _))
    have he (u : ℝ≥0) (hu : u ∈ Icc 0 (t - s m)) : Y u = integerVector d x +
        ∑ k, data.2 m k (intensityClock (r k ∘ Y) 0 u) • integerVector d (ζ k) := by
      have hu' : s m + u ∈ Icc (s m) (s (m + 1)) :=
        ⟨le_add_of_nonneg_right zero_le,
          ((add_le_add_right hu.2 (s m)).trans_eq hadd).trans ht.2⟩
      have hclock (k : Fin R) : intensityClock (r k ∘ Y) 0 u =
          intensityClock (r k ∘ X) (s m) (s m + u) :=
        intensityClock_translate (r k ∘ X) (s m) u
      change X (s m + u) = _
      rw [hE m _ hu', hx]
      simp only [hclock]
    have h := decodeReactionState_eq (data.2 m) r ζ x (t - s m) Y
      (hm m) (hR m) (hzero m) (isRightContinuous_reaction_shift hX (s m)) hi he
    change _ = X (s m + (t - s m)) at h
    exact h.trans (congrArg X hadd)
  have hstart (m : ℕ) : integerVector d (decodeLocalEndpoint r ζ s data m) = X (s m) := by
    induction m with
    | zero => simpa only [decodeLocalEndpoint, hs.1] using hX0.symm
    | succ m hm =>
      exact hstep m _ hm (s (m + 1)) ⟨hs.2.1.monotone (Nat.le_succ m), le_rfl⟩
  exact fun m t ht ↦ hstep m _ (hstart m) t ht

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

-- Decoding both original local components. The two right-continuous paths are almost surely
-- recovered from their common initial state and common array of drivers, using each component's
-- own rates in the deterministic decoder.
--
-- Source: derived here by applying the local decoder separately to the two exact equations.
theorem IsLocalCRPCoupling.ae_decodeInCell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N)
    (hs : IsPartition s) :
    ∀ᵐ ω ∂P, ∀ m t, t ∈ Icc (s m) (s (m + 1)) →
      let data : LocalDriverData d R := (I ω, fun m k v ↦ N (k, m) v ω)
      integerVector d (decodeLocalInCell r ζ s m t data) = X ω t ∧
        integerVector d (decodeLocalInCell r' ζ s m t data) = Z ω t := by
  rcases h with ⟨_, _, _, ⟨hN, hR, _⟩, _, hIX, hIZ, hEq⟩
  have hgood : ∀ᵐ ω ∂P, ∀ (m : ℕ) (k : Fin R),
      (Monotone fun t ↦ N (k, m) t ω) ∧ IsRightContinuous (fun t ↦ N (k, m) t ω) ∧
        N (k, m) 0 ω = 0 := by
    refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [(hN (k, m)).ae_monotone, hR (k, m), (hN (k, m)).ae_zero]
      with ω he hr hz
    exact ⟨he, hr.isRightContinuous, hz⟩
  filter_upwards [hgood, hIX, hIZ, hEq] with ω hd hIX hIZ hEq
  let data : LocalDriverData d R := (I ω, fun m k v ↦ N (k, m) v ω)
  have hX0 : X ω 0 = integerVector d (I ω) := funext fun j ↦ (hEq.1 j).1
  have hZ0 : Z ω 0 = integerVector d (I ω) := funext fun j ↦ (hEq.1 j).2
  have heX (m : ℕ) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      X ω t = X ω (s m) +
        ∑ k, data.2 m k (intensityClock (r k ∘ (X ω).toFun) (s m) t) • integerVector d (ζ k) := by
    funext j
    simpa only [data, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, integerVector,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, Function.comp_def] using (hEq.2 m t ht j).1
  have heZ (m : ℕ) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      Z ω t = Z ω (s m) +
        ∑ k, data.2 m k (intensityClock (r' k ∘ (Z ω).toFun) (s m) t) • integerVector d (ζ k) := by
    funext j
    simpa only [data, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, integerVector,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, Function.comp_def] using (hEq.2 m t ht j).2
  intro m t ht
  exact ⟨decodeLocalInCell_eq r ζ s hs data (X ω).toFun (X ω).cadlag.isRightContinuous hX0
      (fun m k ↦ (hd m k).1) (fun m k ↦ (hd m k).2.1) (fun m k ↦ (hd m k).2.2) hIX heX m t ht,
    decodeLocalInCell_eq r' ζ s hs data (Z ω).toFun (Z ω).cadlag.isRightContinuous hZ0
      (fun m k ↦ (hd m k).1) (fun m k ↦ (hd m k).2.1) (fun m k ↦ (hd m k).2.2) hIZ heZ m t ht⟩

-- The full input law of the local coupling. With measurable driver versions, the local input has
-- the given initial-state law and independent blocks of canonical unit Poisson paths. The same
-- law is used for the two separately decoded components.
--
-- Source: derived here by grouping the independent paths by partition cell.
theorem IsLocalCRPCoupling.hasLaw_inputData {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N)
    {μ₀ : Measure (Fin d → ℤ)} (hI : HasLaw I μ₀ P) (hm : ∀ i t, Measurable (N i t))
    (ν : Fin R → Measure (ℝ≥0 → ℕ)) [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k m, HasLaw (fun ω t ↦ N (k, m) t ω) (ν k) P) :
    HasLaw (fun ω ↦ (I ω, fun m k v ↦ N (k, m) v ω) : Ω → LocalDriverData d R)
      (μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν)) P := by
  rcases h with ⟨_, _, _, ⟨_, _, hi⟩, hInd, _, _, _⟩
  let g (w : Fin R × ℕ → ℝ≥0 → ℕ) (m : ℕ) (k : Fin R) := w (k, m)
  have hg : Measurable g := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    measurable_pi_apply _
  have hG : IndepFun I (fun ω m k t ↦ N (k, m) t ω) P := hInd.comp measurable_id hg
  have hF := (hi.precomp (g := Prod.swap) Prod.swap_injective).hasLaw_grouped_infinitePi
    (fun i : ℕ × Fin R ↦ Measurable.of_eval (hm (i.2, i.1)))
    (μ := fun _ k ↦ ν k) (fun m k ↦ hν k m)
  simp only [Measure.infinitePi_eq_pi] at hF
  exact hG.hasLaw_prod hI hF

end WantedExt.Biology.LocalCommonReactionPathWanted
