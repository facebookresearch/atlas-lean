/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Tests for computable subfields in MathlibExt.
-/
module

public import MathlibExt.Computability.ComputableSubfield
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

namespace MathlibExtTest.Computability.ComputableSubfieldTests

/-- **Finite subfields are computable.** A finite subfield is a computable field: number its
elements by an equivalence with `Fin n`; every operation on a finite type is computable. -/
example {K : Type*} [Field K] (k₀ : Subfield K) [Finite k₀] : k₀.IsComputable := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin k₀
  let _ : Primcodable k₀ := Primcodable.ofEquiv (Fin n) e
  exact ⟨inferInstance, (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp,
    (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp⟩

/-- **The field with two elements is computable.** The whole field `ZMod 2`, as a subfield of
itself, is a computable field. -/
example : (⊤ : Subfield (ZMod 2)).IsComputable := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (⊤ : Subfield (ZMod 2))
  let _ : Primcodable (⊤ : Subfield (ZMod 2)) := Primcodable.ofEquiv (Fin n) e
  exact ⟨inferInstance, (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp,
    (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp⟩

/-- **A computable subfield of a field of any size.** In every field `K` of prime characteristic
`p`, which may be uncountable, the prime subfield is finite, so it is a computable subfield. -/
example {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (⊥ : Subfield K).IsComputable := by
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hbot : (⊥ : Subfield K) ≤ f.fieldRange := bot_le
  have : Finite (⊥ : Subfield K) :=
    ((Set.finite_range f).subset fun _ hx => RingHom.mem_fieldRange.mp (hbot hx)).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (⊥ : Subfield K)
  let _ : Primcodable (⊥ : Subfield K) := Primcodable.ofEquiv (Fin n) e
  exact ⟨inferInstance, (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp,
    (Primrec.dom_finite _).to_comp, (Primrec.dom_finite _).to_comp⟩

/-- **Computable subfields are countable.** The numbering of a computable subfield is injective,
so the subfield is countable. -/
example {K : Type*} [Field K] (k₀ : Subfield K) (h : k₀.IsComputable) : Countable k₀ := by
  obtain ⟨_, -⟩ := h
  infer_instance

/-- **The real numbers are not a computable field.** The field `ℝ` is uncountable, so it is not
computable as a subfield of itself. -/
example : ¬ (⊤ : Subfield ℝ).IsComputable := by
  rintro ⟨_, -⟩
  have : Countable ℝ := (Subfield.topEquiv (K := ℝ)).symm.injective.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- **Subtraction and division are computable.** Under the numbering of a computable subfield,
subtraction and division are computable, since `x - y = x + -y` and `x / y = x * y⁻¹`. -/
example {K : Type*} [Field K] (k₀ : Subfield K) (h : k₀.IsComputable) :
    ∃ _ : Primcodable k₀, Computable₂ ((· - ·) : k₀ → k₀ → k₀) ∧
      Computable₂ ((· / ·) : k₀ → k₀ → k₀) := by
  obtain ⟨c, hadd, hmul, hneg, hinv⟩ := h
  exact ⟨c, (hadd.comp .fst (hneg.comp .snd)).of_eq fun _ => (sub_eq_add_neg _ _).symm,
    (hmul.comp .fst (hinv.comp .snd)).of_eq fun _ => (div_eq_mul_inv _ _).symm⟩

end MathlibExtTest.Computability.ComputableSubfieldTests
