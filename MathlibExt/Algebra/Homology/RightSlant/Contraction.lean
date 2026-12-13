/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairing
public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
public import MathlibExt.Algebra.Homology.TensorComponentProjection
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic

/-!
# Evaluation on the right factor of a tensor chain
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex Opposite Preadditive
open scoped TensorProduct MonoidalCategory
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

abbrev cochains (K : ChainComplex (ModuleCat.{u} R) ℕ) :=
  (linearHomCochainComplexFunctor R (ModuleCat R) (ModuleCat.of R R)).obj (op K)

/-- **Right contraction selects a single tensor bidegree.**
For a right-factor cochain $a:L_j\to R$, keep the $(i,j)$ component of total degree $i+j$.
On it send $x\otimes y$ to $a(y)x$; all other components give zero. The cochain is on the
second factor, and there is no sign on this product-cell formula.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for cellular chains. The formula for module complexes
is derived here. -/
def contract (i j n : ℕ) (e : i + j = n) (a : L.X j ⟶ ModuleCat.of R R) :
    (tensorObj K L).X n ⟶ K.X i :=
  linearYonedaPairingDescOfEq (ModuleCat R) (ρ_ (K.X i)).hom i j n e (𝟙 _) a

lemma contract_cell (i j : ℕ) (x : K.X i) (y : L.X j) (a : L.X j ⟶ ModuleCat.of R R) :
    contract K L i j _ rfl a (ιTensorObj K L i j _ rfl (x ⊗ₜ[R] y)) = a y • x := by
  exact ConcreteCategory.congr_hom (ιTensorObj_comp_linearYonedaPairingDesc
    (K₁ := K) (K₂ := L) (ModuleCat R) (ρ_ (K.X i)).hom i j (𝟙 _) a) (x ⊗ₜ[R] y)

lemma contract_other (i j k l : ℕ) (e : k + l = i + j) (hk : k ≠ i)
    (a : L.X j ⟶ ModuleCat.of R R) :
    ιTensorObj K L k l _ e ≫ contract K L i j _ rfl a = 0 :=
  ιTensorObj_comp_linearYonedaPairingDesc_of_ne_left (ModuleCat R) _ _ _ _ _ e _ a hk

private lemma contract_post (i j : ℕ) (a : L.X j ⟶ ModuleCat.of R R) :
    contract K L (i + 1) j _ rfl a ≫ K.d (i + 1) i =
      linearYonedaPairingDesc (ModuleCat R) (ρ_ (K.X i)).hom (i + 1) j (K.d (i + 1) i) a := by
  have h := linearYonedaPairingDesc_coefficient_naturality (K₁ := K) (K₂ := L) (ModuleCat R)
    (K.d (i + 1) i) (𝟙 (ModuleCat.of R R)) (K.d (i + 1) i) (ρ_ (K.X (i + 1))).hom
    (ρ_ (K.X i)).hom (by
      apply ModuleCat.MonoidalCategory.tensor_ext; intro x r
      change r • K.d (i + 1) i x = K.d (i + 1) i (r • x); rw [map_smul]) (i + 1) j (𝟙 _) a
  simpa only [contract, linearYonedaPairingDesc, Category.id_comp, Category.comp_id] using h

/-- **Right contraction has one horizontal and one signed vertical boundary term.**
In output degree $i$, contracting the boundary of a product chain by $a$ equals the boundary
of its contraction plus $(-1)^i$ times contraction by the coboundary of $a$. In particular a
cocycle kills the extra term. The identity holds before passing to homology.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280. The identity spells out the signed tensor differential
of §3.B, printed p. 273, for the right-factor convention. -/
lemma contract_boundary (i j n : ℕ) (e : i + j = n) (a : L.X j ⟶ ModuleCat.of R R) :
    (tensorObj K L).d (n + 1) n ≫ contract K L i j n e a =
      contract K L (i + 1) j (n + 1) (by omega) a ≫ K.d (i + 1) i +
      (-1 : ℤ) ^ i • contract K L i (j + 1) (n + 1) (by omega) (L.d (j + 1) j ≫ a) := by
  subst n
  rw [contract, tensor_d_comp_linearYonedaPairingDescOfEq]
  congr 1
  have h := contract_post K L i j a
  rw [show contract K L (i + 1) j (i + j + 1) (by omega) a =
      ((tensorObj K L).XIsoOfEq (by omega : i + j + 1 = (i + 1) + j)).hom ≫
        contract K L (i + 1) j _ rfl a from by
    have h := XIsoOfEq_comp_linearYonedaPairingDesc (ModuleCat R) (𝟙 (tensorObj K L))
      (ρ_ (K.X (i + 1))).hom (i + 1) j (i + j + 1) (by omega) (𝟙 _) a
    simpa only [contract, linearYonedaPairingDesc, id_f, Category.id_comp] using h.symm]
  rw [Category.assoc, h]
  have h' := XIsoOfEq_comp_linearYonedaPairingDesc (ModuleCat R) (𝟙 (tensorObj K L))
    (ρ_ (K.X i)).hom (i + 1) j (i + j + 1) (by omega) (K.d (i + 1) i) a
  simpa only [Category.id_comp, Category.comp_id, id_f] using h'.symm

-- Partially applying the already bundled Yoneda pairing gives linearity in the cochain.
def contractLinear (i j n : ℕ) (e : i + j = n) : (cochains L).X j →ₗ[R]
    ((tensorObj K L).X n ⟶ K.X i) := by
  subst n
  change (L.X j ⟶ ModuleCat.of R R) →ₗ[R] _
  exact (linearYonedaCochainPairLinearMap R (ModuleCat R) (𝟙 (tensorObj K L))
    (ρ_ (K.X i)).hom i j).comp (TensorProduct.mk R _ _ (𝟙 (K.X i)))

lemma contractLinear_apply (i j n : ℕ) (e : i + j = n) (a : (cochains L).X j) :
    contractLinear K L i j n e a = contract K L i j n e a := by
  subst n
  change (𝟙 ((tensorObj K L).X (i + j))) ≫ _ = _; apply Category.id_comp

end ChainComplex.RightSlant
