/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalCoefficientPerturbation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.Const
public meta import Mathlib.Tactic.NormNum

/-!
# A nonzero actual chosen limit preserved by finite original perturbation

The identity-bonding integer tower has an actual diagonal element in its
native chosen limit. The finite matrix has nonzero value on its product
image, while the perturbed degree-zero coefficient preserves that image
and its actual limit endpoint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteMatrixConstantIntegerLimit

/-- **The original identity-bonding integer tower.**
Here $Z=\operatorname{ModuleCat}_{\mathbb Z}(\mathbb Z)$ and
$A:\mathbb N^{\mathrm{op}}\to\operatorname{ModuleCat}_{\mathbb Z}$ is the native
constant functor at $Z$. Every original bonding map is $1_Z$.

Source: derived here.
-/
def tower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (Functor.const ℕᵒᵖ).obj (ModuleCat.of ℤ ℤ)

/-- **The actual diagonal cone over the original integer tower.**
Here $A,Z$ have the preceding data. The cone with point $Z$ and each leg $1_Z$
is an actual native cone over $A$.

Source: derived here.
-/
def diagonalCone : Cone tower where
  pt := ModuleCat.of ℤ ℤ
  π := { app := fun _ => 𝟙 _, naturality := by intros; simp [tower] }

/-- **A concrete element of the actual native chosen limit.**
Here $A$ is the original constant integer tower and $c$ is its diagonal cone.
Put $\ell=(\operatorname{limit.lift}_A(c))(1)\in\lim A$.

Source: derived here.
-/
def diagonal : limit tower := (limit.lift tower diagonalCone).hom (1 : ℤ)

/-- **Every original coordinate of the actual limit element is one.**
Here $A,\ell$ have the preceding data and $n\in\mathbb N$.
Then $\operatorname{limit.\pi}_{A,n}(\ell)=1\in\mathbb Z$.

Source: derived here.
-/
theorem diagonal_coordinate (n : ℕ) : (limit.π tower (op n)).hom diagonal = (1 : ℤ) := by
  have h := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ tower.obj (op n) => f.hom (1 : ℤ))
    (limit.lift_π (F := tower) diagonalCone (op n))
  exact h

/-- **The actual original chosen limit has a nonzero element.**
Here $A,\ell$ have the preceding data. The original coordinate at zero is one,
so $\ell\ne0$ in the native chosen limit.

Source: derived here.
-/
theorem diagonal_nonzero : diagonal ≠ 0 := by
  intro h
  have e := diagonal_coordinate 0
  rw [h, map_zero] at e
  norm_num at e

/-- **The original product image of the actual diagonal limit element.**
Here $A,\ell$ have the preceding data and $\iota_A:\lim A\to P(A)$ is the native
limit inclusion. Put $d=\iota_A(\ell)\in P(A)$.

Source: derived here.
-/
def diagonalProduct : sequentialProduct tower := (sequentialLimitToProduct tower).hom diagonal

/-- **Every original product coordinate of the actual diagonal image is one.**
Here $A,\ell,d$ have the preceding data and $n\in\mathbb N$. Then $\pi_n^A(d)=1$.

Source: derived here.
-/
theorem diagonalProduct_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom diagonalProduct = (1 : ℤ) := by
  have h := congrArg (fun f : limit tower ⟶ tower.obj (op n) => f.hom diagonal)
    (sequentialLimitToProduct_π tower n)
  exact h.trans (diagonal_coordinate n)

/-- **The actual diagonal product image is nonzero.**
Here $A,\ell,d$ have the preceding data. Since its coordinate at zero is one, $d\ne0$.

Source: derived here.
-/
theorem diagonalProduct_nonzero : diagonalProduct ≠ 0 := by
  intro h
  have e := diagonalProduct_coordinate 0
  rw [h, map_zero] at e
  norm_num at e

/-- **The actual finite homotopy matrix for the constant original tower.**
Here $A$ is the original identity-bonding integer tower. Put
$H=E_{1,0}(3\cdot1_Z):P(A)\to P(A)$.

Source: derived here.
-/
def homotopy : sequentialProduct tower ⟶ sequentialProduct tower :=
  elementaryRoosMatrix 1 0 ((3 : ℕ) • 𝟙 (ModuleCat.of ℤ ℤ))

/-- **The finite homotopy has nonzero value on the actual diagonal product.**
Here $A,\ell,d,H$ have the preceding data. Its original row-one coordinate is
$\pi_1^A(Hd)=3$, so $Hd\ne0$.

Source: derived here.
-/
theorem homotopy_diagonal_coordinate :
    (Pi.π (fun n : ℕ => tower.obj (op n)) 1).hom (homotopy.hom diagonalProduct) = (3 : ℤ) := by
  have h := congrArg (fun f : sequentialProduct tower ⟶ ModuleCat.of ℤ ℤ =>
      f.hom diagonalProduct)
    (elementaryRoosMatrix_row 1 0 ((3 : ℕ) • 𝟙 (ModuleCat.of ℤ ℤ)))
  change (Pi.π (fun n : ℕ => tower.obj (op n)) 1).hom (homotopy.hom diagonalProduct) =
      ((3 : ℕ) • 𝟙 (ModuleCat.of ℤ ℤ)).hom
        ((Pi.π (fun n : ℕ => tower.obj (op n)) 0).hom diagonalProduct) at h
  simpa only [diagonalProduct_coordinate, ModuleCat.hom_nsmul, LinearMap.nsmul_apply,
    ModuleCat.hom_id, LinearMap.id_apply, nsmul_eq_mul, mul_one] using h

/-- **The actual finite homotopy does not vanish on the original limit image.**
Here $A,\ell,d,H$ have the preceding data. Then $H(d)\ne0$ in the original product.

Source: derived here.
-/
theorem homotopy_diagonal_nonzero : homotopy.hom diagonalProduct ≠ 0 := by
  intro h
  have e := homotopy_diagonal_coordinate
  rw [h, map_zero] at e
  norm_num at e

private theorem original_limit_id : limMap (𝟙 tower) = 𝟙 (limit tower) := by
  apply limit.hom_ext
  intro n
  simp only [limMap_π, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- **The actual perturbed degree-zero map preserves the nonzero diagonal image.**
Here $A,\ell,d,H$ have the preceding data. Although $H(d)\ne0$, the original
perturbation satisfies $R(1_A,H)(d)=d$ because $\iota_A;D_A=0$.

Source: derived here.
-/
theorem perturbed_diagonal_preserved :
    (originalCoefficientProduct (𝟙 tower) homotopy).hom diagonalProduct = diagonalProduct := by
  have h := originalCoefficient_limit_square (𝟙 tower) homotopy
  rw [original_limit_id, Category.id_comp] at h
  exact congrArg (fun f : limit tower ⟶ sequentialProduct tower => f.hom diagonal) h

/-- **The actual native limit endpoint retains the nonzero original element.**
Here $A,\ell,d,H$ have the preceding data. For the actual perturbed native diagram
$S(1_A,H)$, its first component maps $\ell$ to $\ell\ne0$ in the original chosen limit.

Source: derived here.
-/
theorem perturbed_actual_limit_nonzero :
    (originalCoefficientLimitMap (𝟙 tower) homotopy).τ₁.hom diagonal = diagonal ∧
      (originalCoefficientLimitMap (𝟙 tower) homotopy).τ₁.hom diagonal ≠ 0 := by
  constructor
  · simpa only [originalCoefficientLimitMap_τ₁, original_limit_id,
      ModuleCat.hom_id, LinearMap.id_apply] using (rfl : diagonal = diagonal)
  · simpa only [originalCoefficientLimitMap_τ₁, original_limit_id,
      ModuleCat.hom_id, LinearMap.id_apply] using diagonal_nonzero

end FiniteMatrixConstantIntegerLimit
