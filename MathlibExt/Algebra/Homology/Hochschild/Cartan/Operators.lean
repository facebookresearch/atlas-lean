/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.LieDerivative
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricDegreeOneDerivations

/-!
# Derivation contraction and the first Cartan homotopy component

Contraction is formed from the canonical signed rotation, D on the
coefficient head, and the first face. On a word of degree n+1 its value
is (-1)^(n+2)(D(a_(n+1))a_0,a_1,...,a_n). The first upward Cartan
homotopy component is the same rotation/head operation followed by the
native front-unit insertion. It has value (1,D(a_1),a_0).

These are explicit chain-level operators. The connective b/B identities
and the required normalization of their unit-tail terms are proved in
the following module, without imposing Cartan identities as fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- A regular Hochschild tensor word with its coefficient head retained. -/
abbrev word (n : ℕ) (m : A) (a : Fin n → A) : NonUnital.chainLevel k A A n :=
  m ⊗ₜ[k] PiTensorProduct.tprod k a

/-- The degree-zero coefficient word. -/
abbrev wordZero (a : A) : NonUnital.chainLevel k A A 0 :=
  word k A 0 a (fun i => Fin.elim0 i)

/-- A degree-one regular word. -/
abbrev wordOne (a b : A) : NonUnital.chainLevel k A A 1 :=
  word k A 1 a (fun _ => b)

/-- A degree-two regular word in its source tensor order. -/
abbrev wordTwo (a b c : A) : NonUnital.chainLevel k A A 2 :=
  word k A 2 a (Fin.cons b (fun _ => c))

/-- Apply D in the coefficient head of the existing regular tensor term. -/
def headDerivative (D : Derivation k A A) (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k A A n :=
  ModuleCat.ofHom (TensorDerivation.head D.toLinearMap n)

/-- Derivation contraction uses the existing signed rotation and first face. -/
def contraction (D : Derivation k A A) (n : ℕ) :
    NonUnital.chainLevel k A A (n + 1) ⟶ NonUnital.chainLevel k A A n :=
  -(NonUnital.cyclicMap k A (n + 1) ≫ headDerivative k A D (n + 1) ≫
    NonUnital.regularFace k A n 0)

/-- The upward homotopy component in degree zero is the empty sum. -/
def homotopyZero (_D : Derivation k A A) :
    NonUnital.chainLevel k A A 0 ⟶ NonUnital.chainLevel k A A 1 := 0

/-- The first upward Cartan homotopy component uses native front-unit insertion. -/
def homotopyOne (D : Derivation k A A) :
    NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 2 :=
  -(NonUnital.cyclicMap k A 1 ≫ headDerivative k A D 1 ≫ NonUnital.extraDegeneracy k A 1)

/-- Contraction in degree one is the degree-one derivation evaluation with its scalar tail retained. -/
@[simp]
theorem contraction_zero_tprod (D : Derivation k A A) (a b : A) :
    (contraction k A D 0).hom (wordOne k A a b) = wordZero k A (D b * a) := by
  simp only [contraction, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    LinearMap.comp_apply, NonUnital.cyclicMap]
  rw [NonUnital.consCyclic_pair_value]
  simp [headDerivative, TensorDerivation.head, NonUnital.regularFace_first_tprod,
    wordOne, wordZero, word, hochschildDropFirst]

/-- Contraction in degree two has the negative sign and last-factor derivative. -/
@[simp]
theorem contraction_one_tprod (D : Derivation k A A) (a b c : A) :
    (contraction k A D 1).hom (wordTwo k A a b c) = -wordOne k A (D c * a) b := by
  simp only [contraction, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    LinearMap.comp_apply, NonUnital.cyclicMap]
  rw [NonUnital.consCyclic_triple_value]
  simp [headDerivative, TensorDerivation.head, NonUnital.regularFace_first_tprod,
    wordTwo, wordOne, word, hochschildDropFirst]

/-- The first Cartan homotopy has its explicit word formula before normalization. -/
@[simp]
theorem homotopyOne_tprod (D : Derivation k A A) (a b : A) :
    (homotopyOne k A D).hom (wordOne k A a b) = wordTwo k A 1 (D b) a := by
  simp only [homotopyOne, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    LinearMap.comp_apply, NonUnital.cyclicMap]
  rw [NonUnital.consCyclic_pair_value]
  simp [headDerivative, TensorDerivation.head, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, wordTwo, wordOne, word]

/-- The coefficient-head derivative has its original pure tensor value. -/
@[simp]
theorem headDerivative_tprod (D : Derivation k A A) (n : ℕ) (m : A) (a : Fin n → A) :
    (headDerivative k A D n).hom (word k A n m a) = word k A n (D m) a := by
  simp [headDerivative, TensorDerivation.head, word]

/-- The degree-zero Lie derivative is D on the coefficient word. -/
@[simp]
theorem lieDerivative_zero_tprod (D : Derivation k A A) (a : A) :
    (lieDerivative k A D 0).hom (wordZero k A a) = wordZero k A (D a) := by
  simp [wordZero, word, lieDerivative_tprod]

/-- The degree-one Lie derivative acts in both original factors. -/
@[simp]
theorem lieDerivative_one_tprod (D : Derivation k A A) (a b : A) :
    (lieDerivative k A D 1).hom (wordOne k A a b) =
      wordOne k A (D a) b + wordOne k A a (D b) := by
  simp [wordOne, word, lieDerivative_tprod, Fin.sum_univ_one]

/-- The native degree-zero B retains its raw unit-tail summand. -/
theorem boundaryB_zero_word (a : A) :
    (NonUnital.connesBoundary k A 0).hom (wordZero k A a) =
      wordOne k A 1 a + wordOne k A a 1 :=
  NonUnital.connesBoundary_zero_tprod k A a

/-- The native degree-one B retains both raw unit-tail corrections. -/
theorem boundaryB_one_word (a b : A) :
    (NonUnital.connesBoundary k A 1).hom (wordOne k A a b) =
      wordTwo k A 1 a b - wordTwo k A 1 b a +
        wordTwo k A a 1 b - wordTwo k A b 1 a :=
  NonUnital.connesBoundary_one_tprod k A a b

/-- The canonical Hochschild boundary has its three-face degree-two value. -/
theorem boundary_two_word (a b c : A) :
    ((NonUnital.bComplex k A).d 2 1).hom (wordTwo k A a b c) =
      wordOne k A (a * b) c - wordOne k A a (b * c) + wordOne k A (c * a) b := by
  rw [NonUnital.bComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fin.sum_univ_three]
  simp [wordTwo, wordOne, word, NonUnital.regularFace_first_tprod,
    NonUnital.regularFace_inner_tprod, NonUnital.regularFace_last_tprod,
    hochschildDropFirst, hochschildDropLast, hochschildMulAdjacent]

variable {A} {B : Type w} [CommRing B] [Algebra k B]

/-- Compatible derivations intertwine coefficient-head operators in every degree. -/
theorem headDerivative_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (headDerivative k A DA n).hom =
      (headDerivative k B DB n).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp [headDerivative, TensorDerivation.head, TensorPower.consLevelMap, hD]

/-- Contraction is natural under intertwining algebra maps. -/
theorem contraction_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (contraction k A DA n).hom =
      (contraction k B DB n).hom.comp (TensorPower.consLevelMap f.toLinearMap (n + 1)) := by
  simp only [contraction, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.comp_neg,
    LinearMap.neg_comp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc, NonUnital.regularFace_natural f.toNonUnitalAlgHom,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc, headDerivative_naturality k f DA DB hD,
    LinearMap.comp_assoc, TensorPower.consCyclicOperator_natural]

/-- The first upward homotopy is natural under intertwining unital algebra maps. -/
theorem homotopyOne_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) :
    (TensorPower.consLevelMap f.toLinearMap 2).comp (homotopyOne k A DA).hom =
      (homotopyOne k B DB).hom.comp (TensorPower.consLevelMap f.toLinearMap 1) := by
  simp only [homotopyOne, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.comp_neg,
    LinearMap.neg_comp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc, NonUnital.extraDegeneracyWith_naturality,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc, headDerivative_naturality k f DA DB hD,
    LinearMap.comp_assoc, TensorPower.consCyclicOperator_natural]
  simp only [map_one]

end ModuleCat.Algebra.Hochschild.Cartan
