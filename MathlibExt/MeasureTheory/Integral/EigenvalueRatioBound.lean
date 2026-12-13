/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Enclosing an eigenvalue by the ratio `H φ / φ`

Let `H` act on real functions, `ψ ≥ 0` an eigenfunction (`H ψ = E ψ`), and `φ > 0` a test function with
`∫ ψ (H φ) = ∫ (H ψ) φ` and `∫ ψ φ > 0`. Then `E` lies between the infimum and supremum of `H φ / φ`
(a Barta/Collatz–Wielandt-type enclosure).

## Main declarations

* `MeasureTheory.sInf_ratio_le_and_le_sSup_ratio_of_eigen`
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- For an eigenfunction `ψ ≥ 0` of `H` with eigenvalue `E` and a positive test function `φ` with
`∫ ψ H φ = ∫ H ψ φ` and `∫ ψ φ > 0`, with the weight and `H`-weighted integrals integrable and the (real) range of `H φ / φ` bounded above and below, `sInf (H φ / φ) ≤ E ≤ sSup (H φ / φ)`. -/
theorem sInf_ratio_le_and_le_sSup_ratio_of_eigen
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (H : (α → ℝ) → α → ℝ)
    (ψ φ : α → ℝ) (E : ℝ)
    (hψ : ∀ x, 0 ≤ ψ x)
    (hφ : ∀ x, φ x > 0)
    (hweight : Integrable (fun x => ψ x * φ x) μ)
    (hHφ : Integrable (fun x => ψ x * H φ x) μ)
    (hoverlap : (∫ x, ψ x * φ x ∂μ) > 0)
    (hHermitian :
      (∫ x, ψ x * H φ x ∂μ) = ∫ x, H ψ x * φ x ∂μ)
    (hEigen : ∀ x, H ψ x = E * ψ x)
    (hbelow : BddBelow (Set.range (fun x => H φ x / φ x)))
    (habove : BddAbove (Set.range (fun x => H φ x / φ x))) :
    sInf (Set.range (fun x => H φ x / φ x)) ≤ E ∧
      E ≤ sSup (Set.range (fun x => H φ x / φ x)) := by
  have henergy :
      (∫ x, ψ x * H φ x ∂μ) =
        E * (∫ x, ψ x * φ x ∂μ) := by
    calc
      (∫ x, ψ x * H φ x ∂μ) =
          ∫ x, H ψ x * φ x ∂μ := hHermitian
      _ = ∫ x, E * (ψ x * φ x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hEigen x]
        ring
      _ = E * (∫ x, ψ x * φ x ∂μ) := by
        rw [integral_const_mul]
  have hlpoint :
      ∀ x,
        sInf (Set.range (fun y => H φ y / φ y)) * (ψ x * φ x) ≤
          ψ x * H φ x := by
    intro x
    have hlocal :
        sInf (Set.range (fun y => H φ y / φ y)) ≤ H φ x / φ x :=
      csInf_le hbelow ⟨x, rfl⟩
    have hbase :
        sInf (Set.range (fun y => H φ y / φ y)) * φ x ≤ H φ x :=
      (le_div_iff₀ (hφ x)).mp hlocal
    have hm := mul_le_mul_of_nonneg_left hbase (hψ x)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hm
  have hupoint :
      ∀ x,
        ψ x * H φ x ≤
          sSup (Set.range (fun y => H φ y / φ y)) * (ψ x * φ x) := by
    intro x
    have hlocal :
        H φ x / φ x ≤ sSup (Set.range (fun y => H φ y / φ y)) :=
      le_csSup habove ⟨x, rfl⟩
    have hbase :
        H φ x ≤ sSup (Set.range (fun y => H φ y / φ y)) * φ x :=
      (div_le_iff₀ (hφ x)).mp hlocal
    have hm := mul_le_mul_of_nonneg_left hbase (hψ x)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hm
  have hlint :
      sInf (Set.range (fun x => H φ x / φ x)) *
          (∫ x, ψ x * φ x ∂μ) ≤
        ∫ x, ψ x * H φ x ∂μ := by
    have hi :
        (∫ x,
            sInf (Set.range (fun y => H φ y / φ y)) *
              (ψ x * φ x) ∂μ) ≤
          ∫ x, ψ x * H φ x ∂μ := by
      apply integral_mono_ae
      · exact hweight.const_mul _
      · exact hHφ
      · filter_upwards [] with x
        exact hlpoint x
    simpa only [integral_const_mul] using hi
  have huint :
      (∫ x, ψ x * H φ x ∂μ) ≤
        sSup (Set.range (fun x => H φ x / φ x)) *
          (∫ x, ψ x * φ x ∂μ) := by
    have hi :
        (∫ x, ψ x * H φ x ∂μ) ≤
          ∫ x,
            sSup (Set.range (fun y => H φ y / φ y)) *
              (ψ x * φ x) ∂μ := by
      apply integral_mono_ae
      · exact hHφ
      · exact hweight.const_mul _
      · filter_upwards [] with x
        exact hupoint x
    simpa only [integral_const_mul] using hi
  constructor
  · have h := hlint
    rw [henergy] at h
    nlinarith
  · have h := huint
    rw [henergy] at h
    nlinarith

end MeasureTheory
