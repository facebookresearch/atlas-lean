/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FrobeniusSchurIndicator
public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The transpose trace and the character-square average -/

@[expose] public section

open Module LinearMap

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Frobenius–Schur type trichotomy.** Exactly one of the three types holds for an irreducible
finite-dimensional complex representation. Its integer indicator is `0` for complex type,
`1` for real type, and `-1` for quaternionic type. This bundles the existing type
characterizations and does not need finiteness of the group.

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/replect.pdf),
10 January 2011, §4.1, Definition 4.3, p. 47;
V. Serganova, [*Representation theory*, week 5](https://math.berkeley.edu/~serganov/math252/notes5.pdf),
Lemmas 1.1 and 1.3, pp. 1–2.

The disjoint case statement is derived here from the existing characterization theorems. -/
theorem frobeniusSchurIndicator_type_trichotomy (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    (ρ.IsComplexType ∧ ¬ρ.IsRealType ∧ ¬ρ.IsQuaternionicType ∧
      ρ.frobeniusSchurIndicator = 0) ∨
    (ρ.IsRealType ∧ ¬ρ.IsComplexType ∧ ¬ρ.IsQuaternionicType ∧
      ρ.frobeniusSchurIndicator = 1) ∨
    (ρ.IsQuaternionicType ∧ ¬ρ.IsComplexType ∧ ¬ρ.IsRealType ∧
      ρ.frobeniusSchurIndicator = -1) := by
  rw [← ρ.frobeniusSchurIndicator_eq_zero_iff, ← ρ.frobeniusSchurIndicator_eq_one_iff,
    ← ρ.frobeniusSchurIndicator_eq_neg_one_iff]
  rcases ρ.frobeniusSchurIndicator_eq_zero_or_eq_one_or_eq_neg_one with h | h | h <;> simp [h]

private abbrev Forms (V : Type*) [AddCommGroup V] [Module ℂ V] := LinearMap.BilinForm ℂ V

open scoped Matrix in
/-- On the space of bilinear forms, the trace of pullback by `A` in both slots followed
by transposition is the trace of `A²`. This is the trace difference between the symmetric
and alternating contributions, without requiring a diagonalization of `A`.

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/replect.pdf),
10 January 2011, §4.1, proof of Theorem 4.4, pp. 47–48.

The matrix-unit proof of the transpose trace is derived here. -/
theorem trace_flip_bilin_eq_trace_sq (A : V →ₗ[ℂ] V)
    (T : LinearMap.BilinForm ℂ V →ₗ[ℂ] LinearMap.BilinForm ℂ V)
    (hT : ∀ B x y, T B x y = B (A y) (A x)) :
    LinearMap.trace ℂ (LinearMap.BilinForm ℂ V) T = LinearMap.trace ℂ V (A * A) := by
  classical
  let ι := Fin (Module.finrank ℂ V)
  let b : Basis ι ℂ V := Module.finBasis ℂ V
  let E := LinearMap.BilinForm.toMatrix b
  let db := Matrix.stdBasis ℂ ι ι
  let B := db.map E.symm
  let M := LinearMap.toMatrix b b A
  have hrepr (S : Matrix ι ι ℂ) (i j : ι) : db.repr S (i, j) = S i j := by
    simp [db, Matrix.stdBasis, Module.Basis.repr_reindex]
  have hdiag (i j : ι) :
      B.repr (T (B (i,j))) (i,j) = M i j * M j i := by
    have he : E (B (i,j)) = Matrix.single i j 1 := by
      simp [B, db, Matrix.stdBasis_eq_single]
    have hb : (B (i,j)).flip = E.symm (Matrix.single j i 1) := by
      apply E.injective
      ext a c
      have h := congrArg (fun N : Matrix ι ι ℂ => N c a) he
      rw [E.apply_symm_apply]
      change (LinearMap.BilinForm.toMatrix b (B (i, j)).flip) a c = _
      rw [LinearMap.BilinForm.toMatrix_apply]
      change (B (i, j)) (b c) (b a) = _
      simpa only [E, LinearMap.BilinForm.toMatrix_apply, Matrix.single_apply, and_comm] using h
    have hf : T (B (i,j)) = (B (i,j)).flip.comp A A := by
      ext x y
      exact hT _ _ _
    change db.repr (E (T (B (i,j)))) (i,j) = _
    rw [hrepr, hf, hb]
    change (LinearMap.BilinForm.toMatrix b ((E.symm (Matrix.single j i 1)).comp A A)) i j = _
    rw [LinearMap.BilinForm.toMatrix_comp b b]
    change (Mᵀ * E (E.symm (Matrix.single j i 1)) * M) i j = _
    rw [E.apply_symm_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
    · intro a _ ha
      rw [Matrix.single_mul_apply_of_ne (1 : ℂ) j i a j ha M, mul_zero]
    · rw [Matrix.single_mul_apply_same, Matrix.transpose_apply, one_mul, mul_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ B, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_mul]
  rw [Fintype.sum_prod_type]
  simp only [hdiag, ← Matrix.mul_apply, M]

private abbrev pullback (ρ : Representation ℂ G V) : Representation ℂ G (Forms V) :=
  linHom ρ ρ.dual

private abbrev flipMap : Forms V →ₗ[ℂ] Forms V :=
  LinearMap.BilinForm.flipHom.toLinearMap

private theorem trace_flip_pullback (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ (Forms V) (flipMap.comp (pullback ρ g)) = ρ.character (g⁻¹ * g⁻¹) := by
  rw [Representation.character, map_mul]
  apply trace_flip_bilin_eq_trace_sq
  intro B x y
  rfl

private theorem intertwiner_zero_or_equiv (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (f : IntertwiningMap ρ ρ.dual) : Function.Bijective f ∨ f = 0 := by
  rcases IsIrreducible.injective_or_eq_zero f with hi | hz
  · have hd : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) := by
      rw [Subspace.dual_finrank_eq]
    exact Or.inl ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hd).mp hi⟩
  · exact Or.inr hz

private theorem invariant_flip (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (B : Forms V) (hB : B ∈ (pullback ρ).invariants) :
    flipMap B = (ρ.frobeniusSchurIndicator : ℂ) • B := by
  classical
  let f := invariantsEquivIntertwiningMap ρ ρ.dual ⟨B, hB⟩
  have hcoe : f.toLinearMap = B := rfl
  have hcase (e : Equiv ρ ρ.dual) (s : ℂ) (he : ∀ x y : V, e y x = s * e x y)
      (hs : (ρ.frobeniusSchurIndicator : ℂ) = s) :
      flipMap B = (ρ.frobeniusSchurIndicator : ℂ) • B := by
    obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective (e.symm.toIntertwiningMap.comp f)
    have hf (x : V) : B x = c • e x := by
      have hx : c • x = e.symm (B x) := by
        have hx' : c • x = e.symm (f x) := by
          simpa [IntertwiningMap.smul_apply] using
            congrArg (fun u : IntertwiningMap ρ ρ => u x) hc
        change c • x = e.symm (f.toLinearMap x) at hx'
        rwa [hcoe] at hx'
      rw [← map_smul, hx, e.apply_symm_apply]
    ext x y
    change B y x = (ρ.frobeniusSchurIndicator : ℂ) * B x y
    rw [hf y, hf x, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      he, hs, mul_left_comm]
  rcases ρ.frobeniusSchurIndicator_eq_zero_or_eq_one_or_eq_neg_one with hz | ho | hn
  · have hcomplex := (ρ.frobeniusSchurIndicator_eq_zero_iff).mp hz
    have hf : f = 0 := (intertwiner_zero_or_equiv ρ f).resolve_left
      (fun h => hcomplex ⟨f.ofBijective h⟩)
    have hzero : B = 0 := hcoe.symm.trans (by simp [hf])
    simp [hzero]
  · obtain ⟨e, he⟩ := (ρ.frobeniusSchurIndicator_eq_one_iff).mp ho
    exact hcase e 1 (fun x y => by rw [he y x, one_mul]) (by simp [ho])
  · obtain ⟨e, he⟩ := (ρ.frobeniusSchurIndicator_eq_neg_one_iff).mp hn
    exact hcase e (-1) (fun x y => by rw [he y x, neg_one_mul]) (by simp [hn])

/-- **The Frobenius–Schur indicator as an average of character values at squares.** For
an irreducible finite-dimensional complex representation of a finite group, the mean of
`χ(g²)` equals the integer type indicator embedded in `ℂ`.

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/replect.pdf),
10 January 2011, §4.1, Definition 4.3 and proof of Theorem 4.4, pp. 47–48;
V. Serganova, [*Representation theory*, week 5](https://math.berkeley.edu/~serganov/math252/notes5.pdf),
Lemma 1.3, pp. 1–2.

The proof via the trace of transpose on the averaging projection is derived here. -/
theorem frobeniusSchurIndicator_eq_average_squares (ρ : Representation ℂ G V)
    [IsIrreducible ρ] [Fintype G] :
    (ρ.frobeniusSchurIndicator : ℂ) = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character (g ^ 2) := by
  classical
  let R := pullback ρ
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let _ : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hcard
  let P := R.averageMap
  have hflip : flipMap.comp P = (ρ.frobeniusSchurIndicator : ℂ) • P := by
    apply LinearMap.ext
    intro B
    exact invariant_flip ρ (P B) (R.averageMap_invariant B)
  have havg : P = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, R g := by
    simp [P, Representation.averageMap, GroupAlgebra.average, invOf_eq_inv,
      MonoidAlgebra.of_apply]
  have htrace : LinearMap.trace ℂ (Forms V) (flipMap.comp P) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character (g ^ 2) := by
    rw [havg, LinearMap.comp_smul]
    simp only [map_smul, smul_eq_mul]
    congr 1
    have hsum : flipMap.comp (∑ g : G, R g) = ∑ g : G, flipMap.comp (R g) := by
      apply LinearMap.ext
      intro B
      simp [LinearMap.sum_apply, map_sum]
    rw [hsum, map_sum]
    change (∑ g : G, LinearMap.trace ℂ (Forms V) (flipMap.comp (pullback ρ g))) = _
    simp_rw [trace_flip_pullback]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp [pow_two])
  have hprojTrace : LinearMap.trace ℂ (Forms V) P = (Module.finrank ℂ R.invariants : ℂ) := by
    have hnat : (Nat.card G : ℂ) ≠ 0 := by simpa only [Nat.card_eq_fintype_card] using hcard
    let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hnat
    rw [havg, map_smul, smul_eq_mul, map_sum]
    simpa only [Nat.card_eq_fintype_card, Representation.character] using
      (card_inv_mul_sum_char_eq_finrank R)
  rw [← htrace, hflip, map_smul, smul_eq_mul, hprojTrace]
  change (ρ.frobeniusSchurIndicator : ℂ) = _ *
    (Module.finrank ℂ (linHom ρ ρ.dual).invariants : ℂ)
  rw [(invariantsEquivIntertwiningMap ρ ρ.dual).finrank_eq]
  by_cases h : ρ.IsComplexType
  · rw [(ρ.frobeniusSchurIndicator_eq_zero_iff).mpr h, Int.cast_zero, zero_mul]
  · obtain ⟨e⟩ : Nonempty (Equiv ρ ρ.dual) := not_not.mp h
    let E : IntertwiningMap ρ ρ.dual ≃ₗ[ℂ] IntertwiningMap ρ ρ :=
      { toFun := fun f => e.symm.toIntertwiningMap.comp f
        invFun := fun f => e.toIntertwiningMap.comp f
        map_add' := fun f g => by ext x; simp
        map_smul' := fun c f => by ext x; simp
        left_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun x => e.apply_symm_apply _)
        right_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun x => e.symm_apply_apply _) }
    rw [E.finrank_eq, IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one, mul_one]

end Representation
