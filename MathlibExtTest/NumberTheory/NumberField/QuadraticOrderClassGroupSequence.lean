/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticOrderClassGroupSequence

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- `ℤ/nℤ → 𝒪_K/n𝒪_K` sends the class of `m` to the class of `m`. -/
example (n : ℕ) (m : ℤ) :
    intQuotientMapSpanNat K n (Ideal.Quotient.mk _ m) =
      Ideal.Quotient.mk _ (m : integralClosure ℤ K) := by
  simp

/-- Distinct classes mod `n` stay distinct in `𝒪_K/n𝒪_K`. -/
example (n : ℕ) {a b : ℤ ⧸ Ideal.span {(n : ℤ)}}
    (h : intQuotientMapSpanNat K n a = intQuotientMapSpanNat K n b) : a = b :=
  intQuotientMapSpanNat_injective n h

/-- The residue map sends the residue of `α` to the class of `α𝒪_K ∩ O`. -/
example (hK : 2 ≤ Module.finrank ℚ K) {n : ℕ} (hn : 0 < n)
    (t : (integralClosure ℤ K ⧸ Ideal.span {(n : integralClosure ℤ K)})ˣ) :
    haveI := (isOrder_orderOfConductor (K := K) n hn).isFractionRing
    classGroupResidueHom K hK n hn t =
      (isOrder_orderOfConductor (K := K) n hn).coprimeClass (Quotient.out t.val) :=
  classGroupResidueHom_apply hK hn t (Ideal.Quotient.mk_out _)

/-- The residue map kills the image of `(ℤ/nℤ)ˣ`. -/
example (hK : 2 ≤ Module.finrank ℚ K) {n : ℕ} (hn : 0 < n)
    (u : (ℤ ⧸ Ideal.span {(n : ℤ)})ˣ) :
    classGroupResidueHom K hK n hn (Units.map (intQuotientMapSpanNat K n).toMonoidHom u) = 1 := by
  rw [← MonoidHom.mem_ker, (classGroup_orderOfConductor_exact hK n hn).2.2]
  exact Subgroup.mem_sup_left ⟨u, rfl⟩

/-- The residue map kills the residues of the units of `𝒪_K`. -/
example (hK : 2 ≤ Module.finrank ℚ K) {n : ℕ} (hn : 0 < n) (u : (integralClosure ℤ K)ˣ) :
    classGroupResidueHom K hK n hn
      (Units.map (Ideal.Quotient.mk (Ideal.span {(n : integralClosure ℤ K)})).toMonoidHom u) =
        1 := by
  rw [← MonoidHom.mem_ker, (classGroup_orderOfConductor_exact hK n hn).2.2]
  exact Subgroup.mem_sup_right ⟨u, rfl⟩

/-- When `𝒪_Kˣ = {±1}`, the kernel is the image of `(ℤ/nℤ)ˣ` alone. -/
example (hK : 2 ≤ Module.finrank ℚ K) {n : ℕ} (hn : 0 < n)
    (hunits : ∀ u : (integralClosure ℤ K)ˣ, u = 1 ∨ u = -1) :
    (classGroupResidueHom K hK n hn).ker =
      (Units.map (intQuotientMapSpanNat K n).toMonoidHom).range :=
  (classGroup_orderOfConductor_exact_of_units hK n hn hunits).2.2
