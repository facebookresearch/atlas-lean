/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.WeightedEndHomology
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

/-!
# Noncommutative regular-module chain operators and original primary projectors

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential
complex of left regular $R$-modules. Right multiplication is $R$-linear and
gives the actual opposite-ring action $R^{\mathrm{op}}\to\operatorname{End}(K)$.
The right $E_{11}$ and $E_{22}$ operators commute, have product zero and sum one,
so structural weighted Bezout data give an actual native kernel decomposition.
The cross operators $E_{12}$ and $E_{21}$ have different ordered composites;
their maps interchange the original primary operators rather than commute with
each of them. No noncommutative functor-linearity or expected splitting is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace WeightedMatrixKernelProjectorTests

abbrev R := Matrix (Fin 2) (Fin 2) ℤ

/-- **The original matrix unit has its single specified entry.** In
$M_2(\mathbb Z)$, the matrix $E_{ij}$ has entry one at $(i,j)$ and zero elsewhere.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def E (i j : Fin 2) : R := fun a b => if a = i ∧ b = j then 1 else 0

/-- **Original matrix units retain their ordered multiplication.** In
$M_2(\mathbb Z)$, one has $E_{ij}E_{kl}=E_{il}$ when $j=k$, and zero otherwise.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem E_mul (i j k l : Fin 2) : E i j * E k l = if j = k then E i l else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases a <;> fin_cases b <;>
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The original diagonal matrix units sum to the identity.**
The matrices $E_{11},E_{22}$ in $M_2(\mathbb Z)$ retain the original decomposition of one.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem E_diagonal_total : E 0 0 + E 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, Matrix.one_apply]

/-- **The original two-cell matrix complex has one allowed cochain edge.**
The positions `false,true` represent degrees zero and one. The shape permits
only the differential between these two original regular-module cells.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def shape : ComplexShape Bool where
  Rel i j := i = false ∧ j = true
  next_eq h k := h.2.trans k.2.symm
  prev_eq h k := h.1.trans k.1.symm

/-- **The original matrix complex has two regular cells and zero differential.**
The positions `false,true` represent degrees zero and one. Both cells are
the left regular module over the noncommutative ring $M_2(\mathbb Z)$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def K : HomologicalComplex (ModuleCat R) shape where
  X _ := ModuleCat.of R R
  d _ _ := 0

/-- **Right matrix multiplication gives original $R$-linear chain operators.**
For the original zero-differential regular-module complex over $R=M_2(\mathbb Z)$,
the chain operator associated to $a\in R$ sends each original cell element $x$ to $xa$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def rightEnd (a : R) : End K := End.of
  { f := fun _ => ModuleCat.ofHom (LinearMap.mulRight R a)
    comm' := by intro i j _; simp [K] }

/-- **The opposite ring acts by the actual original right-multiplication operators.**
On the regular-module complex over $M_2(\mathbb Z)$, the map
$a^{\mathrm{op}}\mapsto(x\mapsto xa)$ is a ring homomorphism into the native chain endomorphisms.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def rightOp : Rᵐᵒᵖ →+* End K where
  toFun a := rightEnd a.unop
  map_zero' := by
    apply End.ext
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_zero x
  map_one' := by
    apply End.ext
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one x
  map_add' a b := by
    apply End.ext
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_add x a.unop b.unop
  map_mul' a b := by
    apply End.ext
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (mul_assoc x b.unop a.unop).symm

/-- **Opposite action retains the actual order of right multiplication.**
For original matrices $a,b$, composition of the right operators in
endomorphism-ring order is the original right operator of $ba$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem rightOp_mul (a b : R) : rightOp (op a) * rightOp (op b) = rightOp (op (b * a)) := by
  simpa only [MulOpposite.op_mul] using (rightOp.map_mul (op a) (op b)).symm

abbrev A : End K := rightOp (op (E 0 0))
abbrev B : End K := rightOp (op (E 1 1))
abbrev F : End K := rightOp (op (E 0 1))
abbrev G : End K := rightOp (op (E 1 0))

/-- **The original primary matrix operators have product zero.**
On the regular-module complex over $M_2(\mathbb Z)$, right $E_{11}$ followed
by right $E_{22}$ is zero in endomorphism-ring order.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem A_mul_B : A * B = 0 := by
  rw [A, B, rightOp_mul]
  simp [E_mul]

/-- **The original primary matrix operators have reverse product zero.**
On the same regular-module complex, the reverse ordered product of the
right $E_{11}$ and $E_{22}$ operators is also zero.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem B_mul_A : B * A = 0 := by
  rw [A, B, rightOp_mul]
  simp [E_mul]

/-- **The original primary matrix operators sum to identity.**
The actual opposite-ring action retains $E_{11}+E_{22}=1$ on both original cells.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem A_add_B : A + B = 1 := by
  simpa only [MulOpposite.op_add, MulOpposite.op_one, map_add, map_one] using
    congrArg rightOp (congrArg MulOpposite.op E_diagonal_total)

/-- **The original primary matrix operators commute.**
Their two ordered products are zero, so the actual original endomorphisms
on the regular-module complex satisfy the structural commutation law.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem A_commute_B : Commute A B := A_mul_B.trans B_mul_A.symm

/-- **Identity coefficients give actual structural weighted Bezout data.**
For the two original right diagonal operators, $1A+1B=1$ in the native
endomorphism ring of the regular-module complex.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem weighted_total : (1 : End K) * A + (1 : End K) * B = 1 := by
  simpa only [one_mul] using A_add_B

/-- **Actual original primary kernel decomposition of the whole matrix complex.**
The original right diagonal operators have product zero, commute and admit
the stated weighted Bezout coefficients. Native zero-kernel comparison and
the earned weighted kernel maps therefore give $K\cong\ker A\oplus\ker B$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def wholeKernelIso : K ≅ kernel A.asHom ⊞ kernel B.asHom :=
  (kernelIsoOfEq (congrArg End.asHom A_mul_B) ≪≫ kernelZeroIsoSource).symm ≪≫
    WeightedKernel.pairIso A B 1 1 A_commute_B (Commute.one_right A)
      (Commute.one_right B) weighted_total

/-- **Actual native homology primary comparison for the original matrix complex.**
For $R=M_2(\mathbb Z)$ and the original regular-module complex, the earned
weighted kernel isomorphism and native additive homology give the original
binary-biproduct comparison in either degree. No $R$-linear functor premise is used.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def wholeHomologyIso (i : Bool) :
    K.homology i ≅ (kernel A.asHom).homology i ⊞ (kernel B.asHom).homology i :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) shape i).mapIso wholeKernelIso ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) shape i).mapBiprod
      (kernel A.asHom) (kernel B.asHom)

/-- **The first cross operator intertwines the original primary operators after swapping.**
On the original regular-module matrix complex, right $E_{12}$ intertwines
right $E_{11}$ with right $E_{22}$, retaining the original ordered matrix products.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem F_swap_A : A.asHom ≫ F.asHom = F.asHom ≫ B.asHom := by
  change (F * A).asHom = (B * F).asHom
  apply congrArg End.asHom
  rw [F, A, B, rightOp_mul, rightOp_mul]
  simp [E_mul]

/-- **The same first cross operator intertwines the reverse primary labels.**
On the original regular-module matrix complex, right $E_{12}$ intertwines
right $E_{22}$ with right $E_{11}$ through their original zero cross products.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem F_swap_B : B.asHom ≫ F.asHom = F.asHom ≫ A.asHom := by
  change (F * B).asHom = (A * F).asHom
  apply congrArg End.asHom
  rw [F, A, B, rightOp_mul, rightOp_mul]
  simp [E_mul]

/-- **The reverse cross operator intertwines the original primary labels after swapping.**
On the original regular-module matrix complex, right $E_{21}$ intertwines
right $E_{11}$ with right $E_{22}$ through the original zero cross products.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem G_swap_A : A.asHom ≫ G.asHom = G.asHom ≫ B.asHom := by
  change (G * A).asHom = (B * G).asHom
  apply congrArg End.asHom
  rw [G, A, B, rightOp_mul, rightOp_mul]
  simp [E_mul]

/-- **The reverse cross operator intertwines the reverse primary labels.**
On the original regular-module matrix complex, right $E_{21}$ intertwines
right $E_{22}$ with right $E_{11}$ through their original ordered matrix products.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem G_swap_B : B.asHom ≫ G.asHom = G.asHom ≫ A.asHom := by
  change (G * B).asHom = (A * G).asHom
  apply congrArg End.asHom
  rw [G, A, B, rightOp_mul, rightOp_mul]
  simp [E_mul]

/-- **The first cross matrix operator gives an actual map of original kernel subcomplexes.**
The original right $E_{12}$ intertwiner induces the native map from
the right $E_{11}$ kernel to the right $E_{22}$ kernel in the matrix complex.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def F_kernel_A_to_B : kernel A.asHom ⟶ kernel B.asHom :=
  kernel.map A.asHom B.asHom F.asHom F.asHom F_swap_A

/-- **The reverse cross matrix operator gives an actual reverse-label kernel map.**
The original right $E_{21}$ intertwiner induces the native map from
the right $E_{22}$ kernel to the right $E_{11}$ kernel in the matrix complex.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def G_kernel_B_to_A : kernel B.asHom ⟶ kernel A.asHom :=
  kernel.map B.asHom A.asHom G.asHom G.asHom G_swap_B

/-- **The actual finite primary matrix family has the original diagonal operators.**
For the regular-module matrix complex, index the original right $E_{11}$ and
right $E_{22}$ operators by $\operatorname{Fin}(2)$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def operators (i : Fin 2) : End K := if i = 0 then A else B

/-- **The actual finite matrix cofactors are the other original diagonal operators.**
For the regular-module matrix complex, the two cofactors are right $E_{22}$
and right $E_{11}$, respectively, with common product zero.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def cofactors (i : Fin 2) : End K := if i = 0 then B else A

private theorem factors_left (i : Fin 2) : operators i * cofactors i = 0 := by
  fin_cases i <;> simp [operators, cofactors, A_mul_B, B_mul_A]

private theorem factors_right (i : Fin 2) : cofactors i * operators i = 0 := by
  fin_cases i <;> simp [operators, cofactors, A_mul_B, B_mul_A]

private theorem factors_divide (i j : Fin 2) (hij : i ≠ j) :
    ∃ D : End K, cofactors j = D * operators i := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨1, by simp [operators, cofactors]⟩
  · exact ⟨1, by simp [operators, cofactors]⟩
  · exact (hij rfl).elim

private theorem cofactors_total : (∑ i : Fin 2, (1 : End K) * cofactors i) = 1 := by
  simp only [Fin.sum_univ_two, one_mul]
  change B + A = 1
  simpa only [add_comm] using A_add_B

/-- **The actual finite weighted operator comparison decomposes the original matrix complex.**
The original diagonal operators and their actual cofactors satisfy the
structural finite weighted conditions with common product zero and identity
weights. Native kernel and bicone constructors give the whole-complex
comparison, without selecting a commutative coefficient-ring representation.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
def finiteWholeKernelIso : K ≅ ⨁ fun i => kernel (operators i).asHom :=
  kernelZeroIsoSource.symm ≪≫
    WeightedKernel.familyIso 0 operators cofactors (fun _ => 1)
      (by exact factors_left) (by exact factors_right)
      (fun i => Commute.one_right (operators i))
      (by exact factors_divide) (by exact cofactors_total)

/-- **The first cross-operator order is the original second primary operator.**
Right $E_{12}$ and right $E_{21}$ on the original regular-module complex
retain the endomorphism-ring product $FG=B$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem F_mul_G : F * G = B := by
  rw [F, G, B, rightOp_mul]
  simp [E_mul]

/-- **The reverse cross-operator order is the original first primary operator.**
The same original right matrix operators retain the reverse product $GF=A$.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem G_mul_F : G * F = A := by
  rw [F, G, A, rightOp_mul]
  simp [E_mul]

/-- **The ordered cross operators distinguish the actual primary components.**
The two original right diagonal operators act differently on the identity matrix,
so $FG\ne GF$ as actual chain endomorphisms of the regular-module complex.

Let $R=M_2(\mathbb Z)$ and let $K$ be the original two-cell zero-differential complex of left
regular $R$-modules. All matrix chain operators below are the actual right-multiplication
operators from $R^{\mathrm{op}}$.

Source: derived here.
-/
theorem cross_order_ne : F * G ≠ G * F := by
  rw [F_mul_G, G_mul_F]
  intro h
  have hx := congrArg (fun f : End K => f.asHom.f false (1 : R)) h
  change (1 : R) * E 1 1 = (1 : R) * E 0 0 at hx
  have hv := congrArg (fun m : R => m 0 0) hx
  norm_num [E] at hv

example : Commute A B := A_commute_B
example : A * B = 0 := A_mul_B
example : B * A = 0 := B_mul_A
example : A + B = 1 := A_add_B
example : F * G = B := F_mul_G
example : G * F = A := G_mul_F
example : F * G ≠ G * F := cross_order_ne
example : A.asHom ≫ F.asHom = F.asHom ≫ B.asHom := F_swap_A
example : B.asHom ≫ F.asHom = F.asHom ≫ A.asHom := F_swap_B
example : A.asHom ≫ G.asHom = G.asHom ≫ B.asHom := G_swap_A
example : B.asHom ≫ G.asHom = G.asHom ≫ A.asHom := G_swap_B

end WeightedMatrixKernelProjectorTests
