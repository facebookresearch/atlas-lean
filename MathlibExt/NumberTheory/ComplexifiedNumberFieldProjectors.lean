/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Interpolation and real descent for a complexified number field

## References

* J. S. Milne, *Algebraic Number Theory*, Example 1.19.
-/

open TensorProduct Polynomial Finset
open scoped TensorProduct ComplexConjugate
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
private abbrev Emb (K : Type*) [Field K] :=
  K →+* ℂ

private abbrev V (K : Type*) [Field K] [NumberField K] :=
  ℂ ⊗[ℚ] K

private noncomputable def ev : V K →ₐ[ℂ] (Emb K → ℂ) :=
  AlgHom.liftEquiv ℚ ℂ K _ (AlgHom.pi fun i : Emb K => i.toRatAlgHom)

private lemma evPure (c : ℂ) (x : K) (i : Emb K) : ev (c ⊗ₜ[ℚ] x) i = c * i x :=
  rfl

private noncomputable def elt (b : PowerBasis ℚ K) (i : Emb K) : V K := by
  classical
    exact aeval ((1 : ℂ) ⊗ₜ[ℚ] b.gen) (Lagrange.basis univ (fun j : Emb K => j b.gen) i)

open Classical in
private lemma evElt (b : PowerBasis ℚ K) (i j : Emb K) :
    ev (elt b i) j = if i = j then 1 else 0 := by
  classical
  let h : V K →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : Emb K => ℂ) j).comp ev
  change h ((aeval _) _) = _
  rw [← aeval_algHom_apply]
  have hj : h ((1 : ℂ) ⊗ₜ[ℚ] b.gen) = j b.gen := by change 1 * j b.gen = _; simp
  rw [hj, aeval_def]; change Polynomial.eval (j b.gen) _ = _
  split_ifs with e
  · subst j; apply Lagrange.eval_basis_self _ (mem_univ i); intro x _ y _ h
    exact
      congrArg AlgHom.toRingHom (b.algHom_ext (f := x.toRatAlgHom) (g := y.toRatAlgHom) h)
  · exact Lagrange.eval_basis_of_ne (v := fun i : Emb K => i b.gen) e (mem_univ _)

private lemma eval_sum (b : PowerBasis ℚ K) (z : Emb K → ℂ) :
    ev (∑ i, z i • elt b i) = z := by
  classical
  ext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evElt]; simp

private noncomputable def splitEquiv (b : PowerBasis ℚ K) : V K ≃ₐ[ℂ] (Emb K → ℂ) := by
  have sur : Function.Surjective (ev (K := K)) := fun z => ⟨_, eval_sum b z⟩
  refine AlgEquiv.ofBijective _ ⟨?_, sur⟩
  apply
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ev.toLinearMap) _).mpr
      sur
  rw [Module.finrank_baseChange, Module.finrank_pi, Embeddings.card]

private abbrev Mix (K : Type*) [Field K] :=
  mixedEmbedding.mixedSpace K

private noncomputable def value (x : Mix K) (i : mixedEmbedding.index K) : ℂ :=
  match i with
  | .inl w => (x.1 w : ℝ)
  | .inr (w, j) => if j = 0 then x.2 w else conj (x.2 w)

private noncomputable def table : Mix K →ₐ[ℝ] (Emb K → ℂ)
    where
  toFun x i := value x ((mixedEmbedding.indexEquiv K).symm i)
  map_zero' := by
    ext i; obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    simp only [Equiv.symm_apply_apply, Pi.zero_apply]
    cases i with
    | inl w => simp [value]
    | inr q => rcases q with ⟨w, j⟩; fin_cases j <;> simp [value]
  map_one' := by
    ext i; obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    simp only [Equiv.symm_apply_apply, Pi.one_apply]
    cases i with
    | inl w => simp [value]
    | inr q => rcases q with ⟨w, j⟩; fin_cases j <;> simp [value]
  map_add' x
    y := by
    ext i; obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    simp only [Equiv.symm_apply_apply, Pi.add_apply]
    cases i with
    | inl w => simp [value]
    | inr q => rcases q with ⟨w, j⟩; fin_cases j <;> simp [value]
  map_mul' x
    y := by
    ext i; obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    simp only [Equiv.symm_apply_apply, Pi.mul_apply]
    cases i with
    | inl w => simp [value]
    | inr q => rcases q with ⟨w, j⟩; fin_cases j <;> simp [value]
  commutes'
    r := by
    ext i; obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    simp only [Equiv.symm_apply_apply, Pi.algebraMap_apply]
    cases i with
    | inl w => simp [value]
    | inr q => rcases q with ⟨w, j⟩; fin_cases j <;> simp [value]

private lemma tableAt (x : Mix K) (j : mixedEmbedding.index K) :
    table x (mixedEmbedding.indexEquiv K j) = value x j := by
  change
    value x ((mixedEmbedding.indexEquiv K).symm ((mixedEmbedding.indexEquiv K) j)) = _
  rw [Equiv.symm_apply_apply]

private lemma tableReal (x : Mix K) (w : { w : InfinitePlace K // w.IsReal }) :
    table x w.val.embedding = (x.1 w : ℂ) :=
  tableAt x (.inl w)

private lemma tablePlus (x : Mix K) (w : { w : InfinitePlace K // w.IsComplex }) :
    table x w.val.embedding = x.2 w :=
  tableAt x (.inr (w, 0))

private lemma tableMinus (x : Mix K) (w : { w : InfinitePlace K // w.IsComplex }) :
    table x (ComplexEmbedding.conjugate w.val.embedding) = conj (x.2 w) :=
  tableAt x (.inr (w, 1))

private lemma tableInj : Function.Injective (table (K := K)) := by
  intro x y h; apply Prod.ext
  · funext w
    exact
      Complex.ofReal_injective
        ((tableReal x w).symm.trans ((congrFun h _).trans (tableReal y w)))
  · funext w; exact (tablePlus x w).symm.trans ((congrFun h _).trans (tablePlus y w))

private lemma realRange (z : Emb K → ℂ) :
    z ∈ (table (K := K)).range ↔ ∀ i, z (ComplexEmbedding.conjugate i) = conj (z i) := by
  constructor
  · rintro ⟨x, rfl⟩ i; change table x (ComplexEmbedding.conjugate i) = conj (table x i)
    obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    cases i with
    | inl w =>
      rw [mixedEmbedding.indexEquiv_apply_isReal,
        ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp w.property),
        tableReal, Complex.conj_ofReal]
    | inr q =>
      obtain ⟨w, j⟩ := q; fin_cases j
      · change
          table x (ComplexEmbedding.conjugate w.val.embedding) =
            conj (table x w.val.embedding)
        rw [tablePlus, tableMinus]
      · change
          table x
              (ComplexEmbedding.conjugate (ComplexEmbedding.conjugate w.val.embedding)) =
            conj (table x (ComplexEmbedding.conjugate w.val.embedding))
        rw [ComplexEmbedding.involutive_conjugate, tablePlus, tableMinus,
          Complex.conj_conj]
  · intro h
    let x : Mix K := (fun w => (z w.val.embedding).re, fun w => z w.val.embedding)
    refine ⟨x, ?_⟩; change table x = z; ext i
    obtain ⟨i, rfl⟩ := (mixedEmbedding.indexEquiv K).surjective i
    cases i with
    | inl w =>
      rw [mixedEmbedding.indexEquiv_apply_isReal, tableReal]
      apply Complex.conj_eq_iff_re.mp
      rw [← h, ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp w.property)]
    | inr q =>
      obtain ⟨w, j⟩ := q; fin_cases j
      · exact tablePlus x w
      · change
          table x (ComplexEmbedding.conjugate w.val.embedding) =
            z (ComplexEmbedding.conjugate w.val.embedding)
        rw [tableMinus, h]

private noncomputable def conjugation : (Emb K → ℂ) ≃ₐ[ℝ] (Emb K → ℂ)
    where
  toFun z i := conj (z (ComplexEmbedding.conjugate i))
  invFun z i := conj (z (ComplexEmbedding.conjugate i))
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  map_mul' := by intro x y; ext; simp
  map_add' := by intro x y; ext; simp
  commutes' := by intro r; ext; simp

private lemma jfixed (z : Emb K → ℂ) : conjugation z = z ↔ z ∈ (table (K := K)).range := by
  rw [realRange]; constructor
  · intro h i; have e := congrFun h (ComplexEmbedding.conjugate i)
    change conj (z (ComplexEmbedding.conjugate (ComplexEmbedding.conjugate i))) = _ at e
    rw [ComplexEmbedding.involutive_conjugate] at e; exact e.symm
  · intro h; ext i; change conj (z (ComplexEmbedding.conjugate i)) = _
    rw [h, Complex.conj_conj]

private lemma primitive (b : PowerBasis ℚ K) (i : Emb K) (y : V K) (idp : y * y = y)
    (sub : y * elt b i = y) : y = 0 ∨ y = elt b i := by
  classical
  let e := splitEquiv b; have hv (j) := congrFun (congrArg e idp) j
  have hs (j) := congrFun (congrArg e sub) j
  have zero (j : Emb K) (ne : i ≠ j) : ev y j = 0 := by
    have h := hs j; rw [map_mul] at h
    change ev y j * ev (elt b i) j = ev y j at h; simpa [evElt, ne] using h.symm
  have hi := hv i; rw [map_mul] at hi; change ev y i * ev y i = ev y i at hi
  have roots : (ev y i - 1) * ev y i = 0 := by linear_combination hi
  rcases mul_eq_zero.mp roots with h | h
  · right; apply e.injective; ext j; change ev y j = ev (elt b i) j; rw [evElt]
    split_ifs with eq
    · subst j; exact sub_eq_zero.mp h
    · exact zero j eq
  · left; apply e.injective; ext j; rw [map_zero]; change ev y j = 0; by_cases eq : i = j
    · subst j; exact h
    · exact zero j eq

open Classical in
/-- **Primitive projectors for a complexified number field and its real form.**
Evaluation at the complex embeddings identifies the complexified field with a product of
copies of the complex numbers. Lagrange interpolation at the conjugates of a primitive
element gives the primitive coordinate idempotents and the inverse evaluation map.
Conjugation on the complex scalar permutes these idempotents by conjugating the embeddings.
Its fixed real algebra has a real factor per real place and a complex factor per complex place.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 1.19, p. 24. The interpolation formula and real descent are derived here.
-/
public theorem complexified_number_field_lagrange_projectors_and_descent
    (b : PowerBasis ℚ K) :
    let W := ℂ ⊗[ℚ] K
    ∃ (e : W ≃ₐ[ℂ] ((K →+* ℂ) → ℂ)) (J : W ≃ₐ[ℝ] W) (r :
      mixedEmbedding.mixedSpace K →ₐ[ℝ] W),
      let P := fun i : K →+* ℂ =>
        aeval ((1 : ℂ) ⊗ₜ[ℚ] b.gen) (Lagrange.basis univ (fun j : K →+* ℂ => j b.gen) i)
      (∀ c x i, e (c ⊗ₜ[ℚ] x) i = c * i x) ∧
        (∀ i j, e (P i) j = if i = j then 1 else 0) ∧
          (∀ z, e.symm z = ∑ i, z i • P i) ∧
            (∑ i, P i) = 1 ∧
              (∀ i,
                  P i ≠ 0 ∧
                    P i * P i = P i ∧
                      (∀ j, i ≠ j → P i * P j = 0) ∧
                        (∀ y, y * y = y → y * P i = y → y = 0 ∨ y = P i)) ∧
                (∀ c x, J (c ⊗ₜ[ℚ] x) = conj c ⊗ₜ[ℚ] x) ∧
                  (∀ i, J (P i) = P (ComplexEmbedding.conjugate i)) ∧
                    Function.Injective r ∧ (∀ w, J w = w ↔ w ∈ r.range) := by
  classical
  intro W
  let e := splitEquiv b
  let j := (e.restrictScalars ℝ).trans (conjugation.trans (e.symm.restrictScalars ℝ))
  let r := (e.symm.restrictScalars ℝ).toAlgHom.comp table
  refine ⟨e, j, r, ?_⟩; intro P
  have je (z : V K) (i : Emb K) : e (j z) i = conj (e z (ComplexEmbedding.conjugate i)) :=
    by change e (e.symm _) i = _; rw [e.apply_symm_apply]; rfl
  have coord (i k) : e (P i) k = if i = k then 1 else 0 := evElt b i k
  have inverse (z) : e.symm z = ∑ i, z i • P i := by
    apply e.injective
    rw [e.apply_symm_apply]; exact (eval_sum b _).symm
  refine ⟨evPure, coord, inverse, ?_, ?_, ?_, ?_, e.symm.injective.comp tableInj, ?_⟩
  · simpa using (inverse 1).symm
  · intro i; refine ⟨?_, ?_, ?_, primitive b i⟩
    · intro h; have k := coord i i; rw [h, map_zero] at k; simp at k
    · apply e.injective; ext k; rw [map_mul]; simp [coord]
    · intro k neq; apply e.injective; ext s; rw [map_mul, map_zero]
      change e (P i) s * e (P k) s = 0; rw [coord, coord]; split_ifs <;> simp_all
  · intro c x; apply e.injective; ext i; rw [je]
    change conj (c * (ComplexEmbedding.conjugate i) x) = conj c * i x
    simp [ComplexEmbedding.conjugate_coe_eq]
  · intro i; apply e.injective; ext k; rw [je, coord, coord]
    have eq : i = ComplexEmbedding.conjugate k ↔ ComplexEmbedding.conjugate i = k := by
      constructor
      · rintro rfl; exact ComplexEmbedding.involutive_conjugate K _
      · rintro rfl; exact (ComplexEmbedding.involutive_conjugate K _).symm
    split_ifs <;> simp_all
  · intro w
    rw [show j w = w ↔ conjugation (e w) = e w by
        change e.symm _ = w ↔ _
        exact e.symm_apply_eq,
      jfixed]
    change (∃ x, table x = e w) ↔ ∃ x, e.symm (table x) = w; simp only [e.symm_apply_eq]


end NumberField
