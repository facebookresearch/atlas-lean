/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.KTheory.CStar.Projection.Monoid

/-!
# Functoriality of finite matrix projection classes

A nonunital complex star-algebra homomorphism acts entrywise on finite
matrices. It preserves star projections, rectangular Murray--von Neumann
equivalence and block sums, and hence induces an additive map on projection
classes.

The induced maps preserve identity and composition of coefficient maps.
Zero coefficient maps induce zero maps. Identity projections are preserved
when the coefficient map preserves the unit. Coefficient universes are
independent throughout.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapter 3.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarKTheory

noncomputable section

universe u v w

/-- **Entrywise star homomorphisms preserve rectangular matrix multiplication.** -/
theorem cStarMatrix_map_mul
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B)
    {m n k : Type*} [Fintype n]
    (U : CStarMatrix m n A) (V : CStarMatrix n k A) :
    CStarMatrix.map (U * V) phi =
      CStarMatrix.map U phi * CStarMatrix.map V phi := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, map_sum, map_mul]

/-- **Entrywise star homomorphisms commute with rectangular conjugate transpose.** -/
theorem cStarMatrix_map_conjTranspose
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B)
    {m n : Type*} (U : CStarMatrix m n A) :
    CStarMatrix.map (CStarMatrix.conjTranspose U) phi =
      CStarMatrix.conjTranspose (CStarMatrix.map U phi) := by
  apply CStarMatrix.ext
  intro i j
  simp [CStarMatrix.map_apply, CStarMatrix.conjTranspose_apply, map_star]

/-- **Entrywise maps commute with rectangular block diagonals.** -/
@[simp]
theorem blockDiagonal_map
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B)
    {m₁ n₁ m₂ n₂ : ℕ}
    (U : CStarMatrix (Fin m₁) (Fin n₁) A)
    (V : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix.map (blockDiagonal U V) phi =
      blockDiagonal (CStarMatrix.map U phi) (CStarMatrix.map V phi) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i, rfl⟩ :=
    (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)).surjective i
  obtain ⟨j, rfl⟩ :=
    (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)).surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp

namespace MatrixProjection

/-- **Apply a nonunital complex star-algebra homomorphism entrywise to a finite matrix
projection.** -/
def map
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A) :
    MatrixProjection B where
  size := p.size
  matrix := CStarMatrix.mapₙₐ phi p.matrix
  isProjection := p.isProjection.map (CStarMatrix.mapₙₐ phi)

/-- **Size under a coefficient map.** Entrywise application of a complex star homomorphism
preserves the finite projection size. -/
@[simp]
theorem map_size
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A) :
    (map phi p).size = p.size :=
  rfl

/-- **Matrix under a coefficient map.** The underlying finite projection matrix is obtained by
entrywise application of the given homomorphism. -/
@[simp]
theorem map_matrix
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A) :
    (map phi p).matrix = CStarMatrix.mapₙₐ phi p.matrix :=
  rfl

/-- **Mapped projection entries.** Every entry is the given coefficient homomorphism applied to
the original entry. -/
@[simp]
theorem map_matrix_apply
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A)
    (i j : Fin p.size) :
    (map phi p).matrix i j = phi (p.matrix i j) :=
  rfl

/-- **Identity coefficient map.** Mapping a finite projection along the identity coefficient
homomorphism leaves it unchanged. -/
@[simp]
theorem map_id
    (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (p : MatrixProjection A) :
    map (NonUnitalStarAlgHom.id ℂ A) p = p := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i j
    rfl

/-- **Composition of coefficient maps.** Mapping a finite projection along a composite agrees
with applying the two coefficient maps successively. -/
@[simp]
theorem map_comp
    {A : Type u} {B : Type v} {C : Type w}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    (phi : A →⋆ₙₐ[ℂ] B) (psi : B →⋆ₙₐ[ℂ] C)
    (p : MatrixProjection A) :
    map (psi.comp phi) p = map psi (map phi p) := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i j
    rfl

/-- **Mapped zero projection.** The zero finite projection maps to the zero projection of the
same size. -/
@[simp]
theorem map_zero
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (n : ℕ) :
    map phi (zero A n) = zero B n := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i j
    exact _root_.map_zero phi

/-- **A nonunital complex star-algebra homomorphism between unital coefficient rings that
preserves `1` sends identity projections to identity projections.** -/
theorem map_identity_of_map_one
    {A : Type u} {B : Type v}
    [Ring A] [StarRing A] [Module ℂ A]
    [Ring B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (hphi : phi 1 = 1) (n : ℕ) :
    map phi (identity A n) = identity B n := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    change CStarMatrix.map (1 : CStarMatrix (Fin n) (Fin n) A) phi = 1
    apply CStarMatrix.ext
    intro i j
    by_cases hij : i = j <;>
      simp [CStarMatrix.map_apply, CStarMatrix.one_apply, hij, hphi]

/-- **A unital complex star-algebra homomorphism sends identity projections to identity
projections.** -/
@[simp]
theorem map_toNonUnitalStarAlgHom_identity
    {A : Type u} {B : Type v}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]
    (phi : A →⋆ₐ[ℂ] B) (n : ℕ) :
    map phi.toNonUnitalStarAlgHom (identity A n) = identity B n :=
  map_identity_of_map_one _ (map_one phi) n

/-- **The zero coefficient homomorphism sends every finite matrix projection to the zero
projection of the same size.** -/
@[simp]
theorem map_zeroHom
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (p : MatrixProjection A) :
    map (0 : A →⋆ₙₐ[ℂ] B) p = zero B p.size := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    apply CStarMatrix.ext
    intro i j
    rfl

/-- **Entrywise maps preserve rectangular Murray--von Neumann equivalence.** -/
theorem murrayVonNeumannEquivalent_map
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B)
    {p q : MatrixProjection A}
    (h : MurrayVonNeumannEquivalent p q) :
    MurrayVonNeumannEquivalent (map phi p) (map phi q) := by
  obtain ⟨U, hp, hq⟩ := h
  refine ⟨CStarMatrix.map U phi, ?_, ?_⟩
  · change CStarMatrix.map p.matrix phi =
      CStarMatrix.conjTranspose (CStarMatrix.map U phi) *
        CStarMatrix.map U phi
    calc
      CStarMatrix.map p.matrix phi =
          CStarMatrix.map (CStarMatrix.conjTranspose U * U) phi :=
        congrArg (fun M ↦ CStarMatrix.map M phi) hp
      _ = CStarMatrix.map (CStarMatrix.conjTranspose U) phi *
          CStarMatrix.map U phi := cStarMatrix_map_mul phi _ _
      _ = CStarMatrix.conjTranspose (CStarMatrix.map U phi) *
          CStarMatrix.map U phi := by rw [cStarMatrix_map_conjTranspose]
  · change CStarMatrix.map q.matrix phi =
      CStarMatrix.map U phi *
        CStarMatrix.conjTranspose (CStarMatrix.map U phi)
    calc
      CStarMatrix.map q.matrix phi =
          CStarMatrix.map (U * CStarMatrix.conjTranspose U) phi :=
        congrArg (fun M ↦ CStarMatrix.map M phi) hq
      _ = CStarMatrix.map U phi *
          CStarMatrix.map (CStarMatrix.conjTranspose U) phi :=
        cStarMatrix_map_mul phi _ _
      _ = CStarMatrix.map U phi *
          CStarMatrix.conjTranspose (CStarMatrix.map U phi) := by
        rw [cStarMatrix_map_conjTranspose]

/-- **Entrywise maps preserve block sums exactly.** -/
@[simp]
theorem map_blockSum
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p q : MatrixProjection A) :
    map phi (blockSum p q) = blockSum (map phi p) (map phi q) := by
  apply MatrixProjection.ext
  · rfl
  · apply heq_of_eq
    exact blockDiagonal_map phi p.matrix q.matrix

end MatrixProjection

namespace ProjectionV

/-- **The additive map on finite projection classes induced by a nonunital complex star-algebra
homomorphism.** -/
noncomputable def map
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) : ProjectionV A →+ ProjectionV B where
  toFun := Quotient.map (MatrixProjection.map phi)
    (fun _ _ h ↦ MatrixProjection.murrayVonNeumannEquivalent_map phi h)
  map_zero' := by
    change mk (MatrixProjection.map phi (MatrixProjection.zero A 0)) =
      mk (MatrixProjection.zero B 0)
    rw [MatrixProjection.map_zero]
  map_add' x y := by
    refine inductionOn₂ x y fun p q ↦ ?_
    change mk (MatrixProjection.map phi (MatrixProjection.blockSum p q)) =
      mk (MatrixProjection.blockSum (MatrixProjection.map phi p)
        (MatrixProjection.map phi q))
    rw [MatrixProjection.map_blockSum]

/-- **Induced map on a projection generator.** Mapping the class of a finite projection gives the
class of its entrywise coefficient image. -/
@[simp]
theorem map_mk
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A) :
    map phi (mk p) = mk (MatrixProjection.map phi p) :=
  rfl

/-- **Identity on projection classes.** The identity coefficient homomorphism induces the
identity additive map. -/
@[simp]
theorem map_id (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A] :
    map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (ProjectionV A) := by
  apply AddMonoidHom.ext
  intro x
  refine inductionOn x fun p ↦ ?_
  change mk (MatrixProjection.map (NonUnitalStarAlgHom.id ℂ A) p) = mk p
  rw [MatrixProjection.map_id]

/-- **Composition on projection classes.** The composite coefficient homomorphism induces the
composite of the two additive maps. -/
theorem map_comp
    {A : Type u} {B : Type v} {C : Type w}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    (phi : A →⋆ₙₐ[ℂ] B) (psi : B →⋆ₙₐ[ℂ] C) :
    map (psi.comp phi) = (map psi).comp (map phi) := by
  apply AddMonoidHom.ext
  intro x
  refine inductionOn x fun p ↦ ?_
  change mk (MatrixProjection.map (psi.comp phi) p) =
    mk (MatrixProjection.map psi (MatrixProjection.map phi p))
  rw [MatrixProjection.map_comp]

/-- **Zero under the induced class map.** Every induced additive map on projection classes
preserves zero. -/
@[simp]
theorem map_zero
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) :
    map phi (0 : ProjectionV A) = 0 :=
  (map phi).map_zero

/-- **Addition under the induced class map.** The map induced by a coefficient homomorphism
preserves addition of projection classes. -/
@[simp]
theorem map_add
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (x y : ProjectionV A) :
    map phi (x + y) = map phi x + map phi y :=
  (map phi).map_add x y

/-- **The zero coefficient homomorphism induces the zero map on stable projection classes.** -/
@[simp]
theorem map_zeroHom
    (A : Type u) (B : Type v)
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] :
    map (0 : A →⋆ₙₐ[ℂ] B) = (0 : ProjectionV A →+ ProjectionV B) := by
  apply AddMonoidHom.ext
  intro x
  refine inductionOn x fun p ↦ ?_
  change mk (MatrixProjection.map (0 : A →⋆ₙₐ[ℂ] B) p) = 0
  rw [MatrixProjection.map_zeroHom, mk_zero]

/-- **If two composable coefficient homomorphisms have zero composite, their induced maps on
stable projection classes have zero composite.** -/
theorem map_comp_eq_zero_of_comp_eq_zero
    {A : Type u} {B : Type v} {C : Type w}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    (phi : A →⋆ₙₐ[ℂ] B) (psi : B →⋆ₙₐ[ℂ] C)
    (h : psi.comp phi = 0) :
    (map psi).comp (map phi) = 0 := by
  rw [← map_comp, h, map_zeroHom]

end ProjectionV

end

end CStarKTheory
