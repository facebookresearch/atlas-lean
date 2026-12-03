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

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Basic

/-!
# Algebra and coefficient maps of nonunital Hochschild complexes

Let A and B be nonunital k-algebra rings and M and N coefficient modules with commuting left
and right nonunital actions. A multiplicative k-linear map g : A → B and a k-linear f : M → N
which intertwines both actions define degree maps f ⊗ g^⊗n.

These maps commute with every coefficient Hochschild face and define a morphism of the
semisimplicial bar objects, hence a chain map of their alternating-face complexes. On a pure
tensor, m ⊗ a₁ ⊗ … ⊗ a_n maps to f(m) ⊗ g(a₁) ⊗ … ⊗ g(a_n).

The categorical maps use one carrier universe for A and B and another for M and N; both are
independent of the ground ring's universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct Simplicial

universe u v w

namespace ModuleCat.Algebra.Hochschild.NonUnital

variable {k : Type u} [CommRing k]
  {A B : Type v} [NonUnitalRing A] [NonUnitalRing B] [Module k A] [Module k B]
  [IsScalarTower k A A] [SMulCommClass k A A]
  [IsScalarTower k B B] [SMulCommClass k B B]
  {M N : Type w} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  (lA : A →ₙₐ[k] Module.End k M) (rA : Aᵐᵒᵖ →ₙₐ[k] Module.End k M)
  (hA : ∀ a b m, lA a (rA b m) = rA b (lA a m))
  (lB : B →ₙₐ[k] Module.End k N) (rB : Bᵐᵒᵖ →ₙₐ[k] Module.End k N)
  (hB : ∀ a b m, lB a (rB b m) = rB b (lB a m))
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hl : ∀ a m, f (lA a m) = lB (g a) (f m))
  (hr : ∀ a m, f (rA (MulOpposite.op a) m) = rB (MulOpposite.op (g a)) (f m))

/-- Let k be commutative, A and B nonunital k-algebra rings, M and N k-modules, g : A →ₙₐ[k] B and
f : M →ₗ[k] N. For n : ℕ, degreeMap g f n : M ⊗[k] TensorPower k n A →ₗ[k] N ⊗[k] TensorPower
k n B is TensorProduct.map f (PiTensorProduct.map (fun _ => g)). -/
def degreeMap (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₗ[k] N ⊗[k] TensorPower k n B :=
  TensorProduct.map f (PiTensorProduct.map (fun _ : Fin n => (g : A →ₗ[k] B)))

omit [IsScalarTower k A A] [SMulCommClass k A A] [IsScalarTower k B B]
  [SMulCommClass k B B] in
/-- On a pure coefficient tensor, the degree map applies f to its coefficient and g to each
algebra factor. The ring, algebra and coefficient carrier universes remain independent. -/
theorem degreeMap_tprod (n : ℕ) (m : M) (a : Fin n → A) :
    degreeMap g f n (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i)) := by
  simp only [degreeMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod]
  rfl

include hl hr in
/-- The two compatible coefficient action squares and multiplicativity of g make each
degree map commute with every nonunital Hochschild face. -/
theorem degreeMap_face (n : ℕ) (i : Fin (n + 2)) :
    face lA rA hA n i ≫ ModuleCat.ofHom (degreeMap g f n) =
      ModuleCat.ofHom (degreeMap g f (n + 1)) ≫ face lB rB hB n i := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun q => ?_) j) i
  · rw [face_first_tprod, degreeMap_tprod, degreeMap_tprod, face_first_tprod, hr]
    rfl
  · simp only [Fin.succ_last]
    rw [face_last_tprod, degreeMap_tprod, degreeMap_tprod, face_last_tprod, hl]
    rfl
  · rw [face_inner_tprod, degreeMap_tprod, degreeMap_tprod, face_inner_tprod]
    congr 2
    funext j
    simp only [ModuleCat.Algebra.Hochschild.hochschildMulAdjacent]
    split_ifs <;> simp only [map_mul]

/-- Let k be a commutative ring, A and B nonunital k-algebra rings with k-bilinear multiplication,
and M and N k-modules. Equip M with commuting nonunital actions l_A : A →ₙₐ[k] End_k M and r_A
: Aᵐᵒᵖ →ₙₐ[k] End_k M, and N with commuting actions l_B and r_B. Let g : A →ₙₐ[k] B and f : M
→ₗ[k] N satisfy f(l_A(a)m) = l_B(g(a))f(m) and f(r_A(op a)m) = r_B(op(g(a)))f(m). The degree
maps f ⊗ g^⊗n define barMap from bar(l_A,r_A) to bar(l_B,r_B). Its naturality follows from
commutation with the first right-action face, every inner multiplication face and the last
left-action face. -/
def barMap : bar lA rA hA ⟶ bar lB rB hB :=
  SemiSimplicialObject.homMk (fun n => ModuleCat.ofHom (degreeMap g f n))
    (fun n i => degreeMap_face lA rA hA lB rB hB g f hl hr n i)

/-- Let k be a commutative ring, A and B nonunital k-algebra rings with k-bilinear multiplication,
and M and N k-modules. Equip M with commuting nonunital actions l_A : A →ₙₐ[k] End_k M and r_A
: Aᵐᵒᵖ →ₙₐ[k] End_k M, and N with commuting actions l_B and r_B. Let g : A →ₙₐ[k] B and f : M
→ₗ[k] N satisfy f(l_A(a)m) = l_B(g(a))f(m) and f(r_A(op a)m) = r_B(op(g(a)))f(m). Applying the
semisimplicial alternating-face functor to barMap defines complexMap between the two nonunital
coefficient Hochschild complexes. Its degree-n map is f ⊗ g^⊗n. -/
def complexMap : complex lA rA hA ⟶ complex lB rB hB :=
  (AlgebraicTopology.semiSimplicialAlternatingFaceMapComplex _).map
    (barMap lA rA hA lB rB hB g f hl hr)

/-- Let k be a commutative ring, A and B nonunital k-algebra rings with k-bilinear multiplication,
and M and N k-modules. Equip M with commuting nonunital actions l_A : A →ₙₐ[k] End_k M and r_A
: Aᵐᵒᵖ →ₙₐ[k] End_k M, and N with commuting actions l_B and r_B. Let g : A →ₙₐ[k] B and f : M
→ₗ[k] N satisfy f(l_A(a)m) = l_B(g(a))f(m) and f(r_A(op a)m) = r_B(op(g(a)))f(m). For n : ℕ,
complexMap.f n = ModuleCat.ofHom (TensorProduct.map f (PiTensorProduct.map (fun _ : Fin n =>
g))). -/
theorem complexMap_f (n : ℕ) :
    (complexMap lA rA hA lB rB hB g f hl hr).f n =
      ModuleCat.ofHom (TensorProduct.map f
        (PiTensorProduct.map (fun _ : Fin n => (g : A →ₗ[k] B)))) := rfl

/-- Let k be a commutative ring, A and B nonunital k-algebra rings with k-bilinear multiplication,
and M and N k-modules. Equip M with commuting nonunital actions l_A : A →ₙₐ[k] End_k M and r_A
: Aᵐᵒᵖ →ₙₐ[k] End_k M, and N with commuting actions l_B and r_B. Let g : A →ₙₐ[k] B and f : M
→ₗ[k] N satisfy f(l_A(a)m) = l_B(g(a))f(m) and f(r_A(op a)m) = r_B(op(g(a)))f(m). For n : ℕ, m
: M and a : Fin n → A, complexMap.f n sends m ⊗ₜ[k] tprod a to f(m) ⊗ₜ[k] tprod(i ↦ g(a_i)). -/
theorem complexMap_f_tprod (n : ℕ) (m : M) (a : Fin n → A) :
    ((complexMap lA rA hA lB rB hB g f hl hr).f n).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i)) :=
  degreeMap_tprod g f n m a


/-- Identity algebra and coefficient maps give the identity semisimplicial bar map. -/
theorem barMap_id :
    barMap lA rA hA lA rA hA (NonUnitalAlgHom.id k A) LinearMap.id
      (fun _ _ => rfl) (fun _ _ => rfl) = 𝟙 (bar lA rA hA) := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  change degreeMap (NonUnitalAlgHom.id k A) (LinearMap.id : M →ₗ[k] M) a.unop.len =
    (LinearMap.id : M ⊗[k] TensorPower k a.unop.len A →ₗ[k] _)
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m b
  rw [degreeMap_tprod]
  rfl

/-- Identity algebra and coefficient maps give the identity nonunital Hochschild chain map. -/
theorem complexMap_id :
    complexMap lA rA hA lA rA hA (NonUnitalAlgHom.id k A) LinearMap.id
      (fun _ _ => rfl) (fun _ _ => rfl) = 𝟙 (complex lA rA hA) := by
  change (AlgebraicTopology.semiSimplicialAlternatingFaceMapComplex _).map
    (barMap lA rA hA lA rA hA (NonUnitalAlgHom.id k A) LinearMap.id
      (fun _ _ => rfl) (fun _ _ => rfl)) = _
  rw [barMap_id]
  exact (AlgebraicTopology.semiSimplicialAlternatingFaceMapComplex
    (ModuleCat.{max u v w} k)).map_id (bar lA rA hA)

variable {C : Type v} [NonUnitalRing C] [Module k C]
  [IsScalarTower k C C] [SMulCommClass k C C]
  {P : Type w} [AddCommGroup P] [Module k P]
  (lC : C →ₙₐ[k] Module.End k P) (rC : Cᵐᵒᵖ →ₙₐ[k] Module.End k P)
  (hC : ∀ a b m, lC a (rC b m) = rC b (lC a m))
  (g' : B →ₙₐ[k] C) (f' : N →ₗ[k] P)
  (hl' : ∀ a m, f' (lB a m) = lC (g' a) (f' m))
  (hr' : ∀ a m, f' (rB (MulOpposite.op a) m) = rC (MulOpposite.op (g' a)) (f' m))

/-- Composing compatible algebra and coefficient maps composes their semisimplicial bar maps.
The two action squares for the composite follow from those of its factors. -/
theorem barMap_comp :
    barMap lA rA hA lC rC hC (g'.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hl a m)).trans (hl' (g a) (f m)))
      (fun a m => (congrArg f' (hr a m)).trans (hr' (g a) (f m))) =
    barMap lA rA hA lB rB hB g f hl hr ≫
      barMap lB rB hB lC rC hC g' f' hl' hr' := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  change degreeMap (g'.comp g) (f'.comp f) a.unop.len =
    (degreeMap g' f' a.unop.len).comp (degreeMap g f a.unop.len)
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m b
  rw [LinearMap.comp_apply, degreeMap_tprod, degreeMap_tprod, degreeMap_tprod]
  rfl

/-- Composing compatible algebra and coefficient maps composes their nonunital Hochschild
chain maps, by functoriality of the semisimplicial alternating-face construction. -/
theorem complexMap_comp :
    complexMap lA rA hA lC rC hC (g'.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hl a m)).trans (hl' (g a) (f m)))
      (fun a m => (congrArg f' (hr a m)).trans (hr' (g a) (f m))) =
    complexMap lA rA hA lB rB hB g f hl hr ≫
      complexMap lB rB hB lC rC hC g' f' hl' hr' := by
  change (AlgebraicTopology.semiSimplicialAlternatingFaceMapComplex _).map
    (barMap lA rA hA lC rC hC (g'.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hl a m)).trans (hl' (g a) (f m)))
      (fun a m => (congrArg f' (hr a m)).trans (hr' (g a) (f m)))) = _
  rw [barMap_comp
    (lA := lA) (rA := rA) (hA := hA) (lB := lB) (rB := rB) (hB := hB)
    (g := g) (f := f) (hl := hl) (hr := hr)
    (lC := lC) (rC := rC) (hC := hC) (g' := g') (f' := f') (hl' := hl') (hr' := hr')]
  exact (AlgebraicTopology.semiSimplicialAlternatingFaceMapComplex
    (ModuleCat.{max u v w} k)).map_comp
      (barMap lA rA hA lB rB hB g f hl hr)
      (barMap lB rB hB lC rC hC g' f' hl' hr')

end ModuleCat.Algebra.Hochschild.NonUnital
