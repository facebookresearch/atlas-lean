/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Adjunction.FiniteCopyMatrixMates
public import MathlibExtTest.Algebra.Category.ModuleCat.ZModFourBothNonexactAdjunctionTests
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
**Noncommuting matrix transformations after the native nonexact residue tensor functor.**

Use $R=\mathbb Z/4$, $N=\mathbb Z/2$, the original finite-copy adjunction
$L\dashv R_2$ and the existing $T=N\otimes_R-\dashv H=\operatorname{Hom}_R(N,-)$.
Native adjunction composition gives $LT\dashv HR_2$.

The two left matrix transformations are the tensor images of $E_{12},E_{21}$
on $L$. Their actual native conjugates are the original transposed product
matrices after $H$. Left coefficient rows are independently constructed from
the original copy projections and the balanced residue product; right coefficient
columns use the original tensor Hom adjunction and copy insertions.

The ordered matrix actions return the original nonzero row and column,
whereas the reversed first action gives zero. These are actual morphism values,
not assumed naturality squares. The tensor--Hom nonexactness controls remain
the original inclusion and quotient maps from the companion client.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ModuleCat.ZModFourResidueAdjunction.FiniteCopyMatrix

/-- **The original ground module category.**

Let $C$ be the native category of modules over $R=\mathbb Z/4$ at height zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} R

/-- **Finite copies followed by the nonexact residue tensor functor.**

Let $F=L\mathbin{\gg}T$ on $C$, using the original two-copy colimit and residue tensor.

Source: derived here.
-/
abbrev F : C ⥤ C := FiniteCopy.left C ⋙ tensorFunctor

/-- **Residue Hom followed by the original finite-copy product.**

Let $G=H\mathbin{\gg}R_2$ on the original ground category.

Source: derived here.
-/
abbrev G : C ⥤ C := homFunctor ⋙ FiniteCopy.right C

/-- **The original native composite adjunction.**

The adjunction $F\dashv G$ is the native composition of finite copies and residue tensor--Hom.

Source: derived here.
-/
abbrev adj : F ⊣ G := (FiniteCopy.adjunction C).comp tensorHomAdjunction

/-- **Tensor image of an original left-copy matrix unit.**

For $i,j\in\operatorname{Fin}2$, let $A_{ij}:F\to F$ be the
whiskered original left-copy matrix unit. It sends input copy $j$ to copy $i$.

Source: derived here.
-/
def leftMatrix (i j : Fin 2) : F ⟶ F :=
  Functor.whiskerRight (FiniteCopy.leftMatrixUnit C i j) tensorFunctor

/-- **Original transposed right-copy matrix after residue Hom.**

For $i,j$, let $B_{ij}:G\to G$ be the original right-copy matrix
$p_i$ followed by $u_j$, whiskered after the residue Hom functor.

Source: derived here.
-/
def rightMatrix (i j : Fin 2) : G ⟶ G :=
  Functor.whiskerLeft homFunctor (FiniteCopy.rightMatrixUnit C i j)

/-- **The actual tensor matrix conjugate is the original transposed Hom matrix.**

Native conjugation of $A_{ij}$ under the original composite adjunction is
$B_{ij}$. The proof uses the native whiskering law and the actual finite-copy mate.

Source: derived here.
-/
theorem conjugate_leftMatrix (i j : Fin 2) : conjugateEquiv adj adj (leftMatrix i j) =
    rightMatrix i j := by
  rw [leftMatrix, conjugateEquiv_whiskerRight, FiniteCopy.conjugateEquiv_leftMatrixUnit]
  rfl

/-- **Original residue product coefficient under its native Hom adjunction.**

Let $h:N\to H(N)$ be the actual tensor--Hom adjoint of the independently
constructed balanced product $N\otimes_RN\to N$.

Source: derived here.
-/
def groundCoefficient : N ⟶ homFunctor.obj N :=
  tensorHomAdjunction.homEquiv N N residueTensorProduct

/-- **Independently constructed left coefficient row.**

For index $i$, let $f_i:F(N)\to N$ be tensoring the original copy
projection $q_i$, followed by the original balanced residue product.

Source: derived here.
-/
def leftCoefficient (i : Fin 2) : F.obj N ⟶ N :=
  tensorFunctor.map (FiniteCopy.leftπ C N i) ≫ residueTensorProduct

/-- **Independently constructed right coefficient column.**

For index $i$, let $g_i:N\to G(N)$ be the original residue Hom
coefficient followed by the original $i$th copy insertion into the product.

Source: derived here.
-/
def rightCoefficient (i : Fin 2) : N ⟶ G.obj N :=
  groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) i

/-- **The native composite Hom adjunction reads the independently constructed row and column.**

For every original index $i$, the actual adjoint of $f_i$ is $g_i$.
Both morphisms were defined using their original projection and insertion maps.

Source: derived here.
-/
theorem leftCoefficient_adjoint (i : Fin 2) : adj.homEquiv N N (leftCoefficient i) =
    rightCoefficient i := by
  rw [adj, Adjunction.comp_homEquiv]
  change (FiniteCopy.adjunction C).homEquiv N (homFunctor.obj N)
    (tensorHomAdjunction.homEquiv ((FiniteCopy.left C).obj N) N (leftCoefficient i)) = _
  rw [leftCoefficient, tensorHomAdjunction.homEquiv_naturality_left]
  change (FiniteCopy.adjunction C).homEquiv N (homFunctor.obj N)
    (FiniteCopy.leftπ C N i ≫ groundCoefficient) =
      groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) i
  apply limit.hom_ext
  intro k
  change (FiniteCopy.adjunction C).homEquiv N (homFunctor.obj N)
      (FiniteCopy.leftπ C N i ≫ groundCoefficient) ≫
        FiniteCopy.rightπ C (homFunctor.obj N) k.as =
    (groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) i) ≫
      FiniteCopy.rightπ C (homFunctor.obj N) k.as
  rw [FiniteCopy.homEquiv_coordinate]
  calc
    _ = (FiniteCopy.leftι C N k.as ≫ FiniteCopy.leftπ C N i) ≫ groundCoefficient :=
      (Category.assoc _ _ _).symm
    _ = (if k.as = i then 𝟙 N else 0) ≫ groundCoefficient := by
      rw [FiniteCopy.leftι_leftπ]
    _ = groundCoefficient ≫ (if k.as = i then 𝟙 (homFunctor.obj N) else 0) := by
      by_cases h : k.as = i <;> simp only [h, if_pos, if_neg, Category.id_comp,
        Category.comp_id, comp_zero, zero_comp]
    _ = groundCoefficient ≫ (FiniteCopy.rightι C (homFunctor.obj N) i ≫
        FiniteCopy.rightπ C (homFunctor.obj N) k.as) := by rw [FiniteCopy.rightι_rightπ]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Actual left row value under a tensor matrix transformation.**

The input transformation $A_{jk}$ sends the row $f_i$ to $f_k$
when $j=i$, and zero otherwise, in the original tensor/copy coordinates.

Source: derived here.
-/
theorem leftMatrix_coefficient (i j k : Fin 2) :
    (leftMatrix j k).app N ≫ leftCoefficient i = if j = i then leftCoefficient k else 0 := by
  change tensorFunctor.map ((FiniteCopy.leftMatrixUnit C j k).app N) ≫
    (tensorFunctor.map (FiniteCopy.leftπ C N i) ≫ residueTensorProduct) = _
  rw [← Category.assoc, ← Functor.map_comp]
  have hm : (FiniteCopy.leftMatrixUnit C j k).app N ≫ FiniteCopy.leftπ C N i =
      FiniteCopy.leftπ C N k ≫ (if j = i then 𝟙 N else 0) := by
    change (FiniteCopy.leftπ C N k ≫ FiniteCopy.leftι C N j) ≫ FiniteCopy.leftπ C N i = _
    rw [Category.assoc, FiniteCopy.leftι_leftπ]
  rw [hm]
  by_cases h : j = i
  · rw [if_pos h, Category.comp_id, if_pos h]
    rfl
  · rw [if_neg h, comp_zero, Functor.map_zero, zero_comp, if_neg h]

/-- **Actual right column value under the transposed native mate.**

The output transformation $B_{jk}$ sends the original column $g_i$
to $g_k$ when $j=i$, and zero otherwise.

Source: derived here.
-/
theorem rightCoefficient_matrix (i j k : Fin 2) :
    rightCoefficient i ≫ (rightMatrix j k).app N = if j = i then rightCoefficient k else 0 := by
  change (groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) i) ≫
    (FiniteCopy.rightπ C (homFunctor.obj N) j ≫ FiniteCopy.rightι C (homFunctor.obj N) k) = _
  have he : (groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) i) ≫
      (FiniteCopy.rightπ C (homFunctor.obj N) j ≫ FiniteCopy.rightι C (homFunctor.obj N) k) =
      groundCoefficient ≫ (FiniteCopy.rightι C (homFunctor.obj N) i ≫
        FiniteCopy.rightπ C (homFunctor.obj N) j) ≫ FiniteCopy.rightι C (homFunctor.obj N) k := by
    simp only [Category.assoc]
  rw [he, FiniteCopy.rightι_rightπ]
  by_cases h : j = i
  · rw [if_pos h, Category.comp_id, if_pos h]
    rfl
  · rw [if_neg h, comp_zero, zero_comp, if_neg h]

/-- **The first noncommuting tensor matrix transformation.**

Let $A=A_{01}$, the tensor image of $E_{12}$.

Source: derived here.
-/
abbrev matrixA := leftMatrix 0 1

/-- **The second noncommuting tensor matrix transformation.**

Let $B=A_{10}$, the tensor image of $E_{21}$.

Source: derived here.
-/
abbrev matrixB := leftMatrix 1 0

/-- **Ordered left coefficient actions return the original first row.**

The row $f_0$ becomes $f_1$ under $A$ and then returns to $f_0$ under $B$.
The source transformations consequently occur in the reverse precomposition order.

Source: derived here.
-/
theorem ordered_left_coefficients : matrixB.app N ≫ (matrixA.app N ≫ leftCoefficient 0) =
    leftCoefficient 0 := by
  rw [leftMatrix_coefficient, if_pos rfl, leftMatrix_coefficient, if_pos rfl]

/-- **The reversed first left coefficient action gives zero.**

The first row $f_0$ is killed by $B$, because its copy-$1$ output cannot
reach the original copy-$0$ projection.

Source: derived here.
-/
theorem reversed_first_left_zero : matrixB.app N ≫ leftCoefficient 0 = 0 := by
  rw [leftMatrix_coefficient, if_neg (by decide)]

/-- **Ordered native mate actions return the original first column.**

The original column $g_0$ becomes $g_1$ under the mate of $A$, then
returns to $g_0$ under the mate of $B$.

Source: derived here.
-/
theorem ordered_right_coefficients :
    (rightCoefficient 0 ≫ (rightMatrix 0 1).app N) ≫ (rightMatrix 1 0).app N =
      rightCoefficient 0 := by
  rw [rightCoefficient_matrix, if_pos rfl, rightCoefficient_matrix, if_pos rfl]

/-- **The reversed first native mate action gives zero.**

The original first column $g_0$ is killed by the mate of $B$.

Source: derived here.
-/
theorem reversed_first_right_zero : rightCoefficient 0 ≫ (rightMatrix 1 0).app N = 0 := by
  rw [rightCoefficient_matrix, if_neg (by decide)]

/-- **The residue Hom coefficient has the original identity unit value.**

At $1\in N$, the original balanced-product Hom adjoint $h$ is the
identity morphism of $N$, because its value at $m$ is $m\cdot1=m$.

Source: derived here.
-/
theorem groundCoefficient_one : groundCoefficient.hom (1 : N) = (𝟙 N : N ⟶ N) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((MonoidalClosed.curry residueTensorProduct).hom (1 : N)).hom m = m
  rw [ModuleCat.monoidalClosed_curry]
  change (m : S) * 1 = m
  exact mul_one m

/-- **The original first right column is nonzero.**

The first product projection of $g_0(1)$ is the actual identity of $N$,
whose unit value is $1\ne0$.

Source: derived here.
-/
theorem rightCoefficient_zero_ne_zero : rightCoefficient 0 ≠ 0 := by
  intro h
  have he := congrArg (fun f : N ⟶ G.obj N => f ≫ FiniteCopy.rightπ C (homFunctor.obj N) 0) h
  rw [zero_comp] at he
  change (groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) 0) ≫
    FiniteCopy.rightπ C (homFunctor.obj N) 0 = 0 at he
  rw [Category.assoc, FiniteCopy.rightι_rightπ, if_pos rfl, Category.comp_id] at he
  have hu := congrArg (fun f : N ⟶ homFunctor.obj N => f.hom (1 : N)) he
  rw [groundCoefficient_one] at hu
  change (𝟙 N : N ⟶ N) = 0 at hu
  have hz := congrArg (fun f : N ⟶ N => f.hom (1 : N)) hu
  change (1 : N) = 0 at hz
  exact one_ne_zero hz

/-- **The independently constructed first left row is nonzero.**

The actual native adjoint of $f_0$ is the nonzero column $g_0$.
The two rows/columns were constructed before this nonvanishing readout.

Source: derived here.
-/
theorem leftCoefficient_zero_ne_zero : leftCoefficient 0 ≠ 0 := by
  intro h
  have he := leftCoefficient_adjoint 0
  rw [h, adj.homAddEquiv_zero] at he
  exact rightCoefficient_zero_ne_zero he.symm

/-- **The ordered left matrix result is genuinely nonzero.**

The ordered two-input coefficient action has value $f_0\ne0$.

Source: derived here.
-/
theorem ordered_left_nonzero : matrixB.app N ≫ (matrixA.app N ≫ leftCoefficient 0) ≠ 0 := by
  rw [ordered_left_coefficients]
  exact leftCoefficient_zero_ne_zero

/-- **The ordered native mate result is genuinely nonzero.**

The two ordered native conjugate actions have value $g_0\ne0$.

Source: derived here.
-/
theorem ordered_right_nonzero :
    (rightCoefficient 0 ≫ (rightMatrix 0 1).app N) ≫ (rightMatrix 1 0).app N ≠ 0 := by
  rw [ordered_right_coefficients]
  exact rightCoefficient_zero_ne_zero

/-- **The original tensor input in the first copy.**

Let $u_0=1\otimes\iota_0(1)$ in the actual source $F(N)$.

Source: derived here.
-/
def firstTensorInput : F.obj N := (1 : N) ⊗ₜ[R] ((FiniteCopy.leftι C N 0).hom (1 : N))

/-- **The independently constructed first row reads the original tensor input as one.**

The actual value of $f_0$ on $u_0$ is $1\in N$, by the original
copy projection and balanced residue product.

Source: derived here.
-/
theorem leftCoefficient_firstTensorInput : (leftCoefficient 0).hom firstTensorInput = (1 : N) := by
  change residueTensorProduct.hom
    ((N ◁ FiniteCopy.leftπ C N 0) ((1 : N) ⊗ₜ[R]
      ((FiniteCopy.leftι C N 0).hom (1 : N)))) = (1 : N)
  rw [ModuleCat.whiskerLeft_apply]
  have hc : FiniteCopy.leftι C N 0 ≫ FiniteCopy.leftπ C N 0 = 𝟙 N := by
    rw [FiniteCopy.leftι_leftπ, if_pos rfl]
  have h := congrArg (fun f : N ⟶ N => f.hom (1 : N)) hc
  change (FiniteCopy.leftπ C N 0).hom ((FiniteCopy.leftι C N 0).hom (1 : N)) = (1 : N) at h
  rw [h, residueTensorProduct_one]

/-- **The original first-copy tensor input is nonzero.**

The actual row value $f_0(u_0)=1$ detects $u_0\ne0$.

Source: derived here.
-/
theorem firstTensorInput_ne_zero : firstTensorInput ≠ 0 := by
  intro h
  have he := leftCoefficient_firstTensorInput
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- **The full composite left functor kills this nonzero original tensor input.**

For the original monomorphism $\nu:N\to A$, its full composite image
on $u_0$ is $1\otimes\iota_0(2)=(2\cdot1)\otimes\iota_0(1)=0$.
The computation uses the actual copy-map naturality and tensor balance.

Source: derived here.
-/
theorem fullFunctor_inclusion_input_zero : (F.map inclusion).hom firstTensorInput = 0 := by
  change (N ◁ ((FiniteCopy.left C).map inclusion))
    ((1 : N) ⊗ₜ[R] ((FiniteCopy.leftι C N 0).hom (1 : N))) = 0
  rw [ModuleCat.whiskerLeft_apply]
  have hc := FiniteCopy.leftι_naturality C inclusion 0
  have h := congrArg (fun f : N ⟶ (FiniteCopy.left C).obj A => f.hom (1 : N)) hc
  change ((FiniteCopy.left C).map inclusion).hom ((FiniteCopy.leftι C N 0).hom (1 : N)) =
    (FiniteCopy.leftι C A 0).hom (inclusion.hom (1 : N)) at h
  rw [h]
  have hv : inclusion.hom (1 : N) = (2 : R) := by rfl
  rw [hv]
  have hs : (FiniteCopy.leftι C A 0).hom (2 : R) =
      (2 : R) • (FiniteCopy.leftι C A 0).hom (1 : R) := by
    simpa only [smul_eq_mul, mul_one] using (FiniteCopy.leftι C A 0).hom.map_smul (2 : R) (1 : R)
  rw [hs, TensorProduct.tmul_smul, twice_residue_zero, TensorProduct.zero_tmul]

/-- **The full composite left adjoint is genuinely nonexact.**

Its image of the original monomorphism $\nu$ is not monic, because
$u_0\ne0$ and $0$ have the same actual image.

Source: derived here.
-/
theorem fullFunctor_inclusion_not_mono : ¬ Mono (F.map inclusion) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  have he : (F.map inclusion).hom firstTensorInput = (F.map inclusion).hom 0 := by
    rw [fullFunctor_inclusion_input_zero, map_zero]
  exact firstTensorInput_ne_zero (hi he)

/-- **The full composite right functor sends the original quotient to zero.**

The residue Hom image of $\pi$ is zero, and the original additive right
copy functor maps this zero morphism to zero.

Source: derived here.
-/
theorem fullRightFunctor_projection_zero : G.map projection = 0 := by
  change (FiniteCopy.right C).map (homFunctor.map projection) = 0
  rw [homFunctor_projection_zero, Functor.map_zero]

/-- **The full composite right adjoint is genuinely nonexact.**

The actual zero image of the original epimorphism $\pi$ cannot reach
$g_0(1)$, whose first projection is the nonzero identity of $N$.

Source: derived here.
-/
theorem fullRightFunctor_projection_not_epi : ¬ Epi (G.map projection) := by
  intro h
  obtain ⟨f, hf⟩ := (ModuleCat.epi_iff_surjective _).1 h ((rightCoefficient 0).hom (1 : N))
  rw [fullRightFunctor_projection_zero] at hf
  change 0 = (rightCoefficient 0).hom (1 : N) at hf
  have hp := congrArg (FiniteCopy.rightπ C (homFunctor.obj N) 0).hom hf
  rw [map_zero] at hp
  change 0 = ((rightCoefficient 0 ≫ FiniteCopy.rightπ C (homFunctor.obj N) 0).hom (1 : N)) at hp
  have hc : rightCoefficient 0 ≫ FiniteCopy.rightπ C (homFunctor.obj N) 0 = groundCoefficient := by
    change (groundCoefficient ≫ FiniteCopy.rightι C (homFunctor.obj N) 0) ≫ _ = _
    rw [Category.assoc, FiniteCopy.rightι_rightπ, if_pos rfl, Category.comp_id]
  rw [hc, groundCoefficient_one] at hp
  have hz := congrArg (fun f : N ⟶ N => f.hom (1 : N)) hp
  change (0 : N) = 1 at hz
  exact zero_ne_one hz

/-- **The actual first matrix square uses the native conjugate transformation.**

The native adjoint of $f_0\circ A_N$ is $g_0$ followed by the actual
native mate of $A$, hence the original transposed product matrix.

Source: derived here.
-/
theorem first_native_matrix_square :
    adj.homEquiv N N (matrixA.app N ≫ leftCoefficient 0) =
      rightCoefficient 0 ≫ (rightMatrix 0 1).app N := by
  rw [Adjunction.homEquiv_conjugate, leftCoefficient_adjoint, conjugate_leftMatrix]

/-- **The ordered two-step native matrix square retains both independently computed values.**

The native adjunction sends $f_0\circ A_N\circ B_N$ to
$B_N^{\vee}\circ A_N^{\vee}\circ g_0$. The statement retains the
original successive coefficient and conjugate-map orders.

Source: derived here.
-/
theorem ordered_native_matrix_square :
    adj.homEquiv N N (matrixB.app N ≫ (matrixA.app N ≫ leftCoefficient 0)) =
      (rightCoefficient 0 ≫ (rightMatrix 0 1).app N) ≫ (rightMatrix 1 0).app N := by
  rw [Adjunction.homEquiv_conjugate, first_native_matrix_square, conjugate_leftMatrix]

end ModuleCat.ZModFourResidueAdjunction.FiniteCopyMatrix
