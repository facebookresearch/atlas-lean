/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractWeighted
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractTowerKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor
public import MathlibExtTest.CategoryTheory.Abelian.ZModFourAllDegreeYonedaProducts
public import Mathlib.Data.Matrix.Basic
meta import Mathlib.Tactic.FinCases

/-!
# Positive native Ext detects the two off-diagonal source operators

Use the published actual \(R=\mathbb Z/4\)-module `residue` and its nonzero
positive Ext classes \(\epsilon_n=positiveClass\ n\ 1\in Ext^{n+1}(residue,residue)\).
The actual two-coordinate source is `residue ⊞ residue`, with first-coordinate
inclusion and projection. Its operators \(A=E_{01}\), \(B=E_{10}\) have zero
first-coordinate compression, but \(AB=E_{00}\) and \(BA=E_{11}\).

Native source precomposition by `A` moves a nonzero first-coordinate positive
class into the actual restriction kernel; `B` moves it back. Their reverse order
annihilates that class. The same controls hold after positive right Yoneda products.
The coefficient ring and actual positive class are data from the published client.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourPositiveYoneda

namespace MathlibExtTest.PositiveExtKernelBlock

/-- **The source is the actual two-coordinate residue module.**
For the published `R = ZMod 4` and `residue`, set \(V=residue\oplus residue\).

Source: derived here.
-/
abbrev V := residue ⊞ residue

/-- **The original first coordinate is an actual native retract.**
Use \(i(x)=(x,0)\) and \(r(x,y)=x\) on the original biproduct `V`.

Source: derived here.
-/
def firstRetract : Retract residue V where
  i := biprod.inl
  r := biprod.fst

/-- **The actual first-coordinate positive class is its native Ext extension.**
For \(\epsilon_n=positiveClass\ n\ 1\), define \(u_n=[r]\smile\epsilon_n\).

Source: derived here.
-/
def firstClass (n : ℕ) : Ext.{0} V residue (n + 1) :=
  Ext.sourceExtension firstRetract (n + 1) residue (positiveClass n 1)

/-- **The actual second-coordinate positive class uses the other native projection.**
For the same \(\epsilon_n\), define \(v_n=[\pi_1]\smile\epsilon_n\).

Source: derived here.
-/
def secondClass (n : ℕ) : Ext.{0} V residue (n + 1) :=
  (Ext.mk₀ biprod.snd).comp (positiveClass n 1) (zero_add (n + 1))

/-- **The second-coordinate class belongs to the actual source restriction kernel.**
For `n`, the original first-coordinate restriction satisfies \(R(v_n)=0\).

Source: derived here.
-/
theorem secondClass_kernel (n : ℕ) :
    Ext.sourceRestriction firstRetract (n + 1) residue (secondClass n) = 0 := by
  change (Ext.mk₀ biprod.inl).comp
    ((Ext.mk₀ biprod.snd).comp (positiveClass n 1) (zero_add (n + 1)))
    (zero_add (n + 1)) = 0
  rw [Ext.mk₀_comp_mk₀_assoc, biprod.inl_snd, Ext.mk₀_zero, Ext.zero_comp]

/-- **The actual positive kernel element retains the original second-coordinate class.**
For `n`, use \(k_n=(v_n,Rv_n=0)\in\ker R_{n+1}\).

Source: derived here.
-/
def positiveKernel (n : ℕ) : Ext.sourceKernel firstRetract (n + 1) residue :=
  ⟨secondClass n, secondClass_kernel n⟩

/-- **The smaller reader of the original first-coordinate class is the published class.**
For `n`, \(R(u_n)=\epsilon_n\).

Source: derived here.
-/
theorem firstClass_restriction (n : ℕ) :
    Ext.sourceRestriction firstRetract (n + 1) residue (firstClass n) = positiveClass n 1 :=
  Ext.sourceRestriction_extension firstRetract (n + 1) (positiveClass n 1)

/-- **The actual smaller positive class is nonzero in every positive degree.**
For `n`, \(\epsilon_n\ne0\), using the published projective self-extension computation.

Source: derived here.
-/
theorem epsilon_ne_zero (n : ℕ) : positiveClass n 1 ≠ 0 := by
  rw [← selfPower_eq_positiveClass_one]
  exact selfPower_positive_ne_zero n

/-- **The original extended positive class is nonzero.**
For `n`, \(u_n\ne0\), because its original restriction is \(\epsilon_n\ne0\).

Source: derived here.
-/
theorem firstClass_ne_zero (n : ℕ) : firstClass n ≠ 0 := by
  intro h
  have hr := congrArg (Ext.sourceRestriction firstRetract (n + 1) residue) h
  rw [firstClass_restriction, map_zero] at hr
  exact epsilon_ne_zero n hr

/-- **The original second-coordinate positive class is nonzero.**
For `n`, precomposition with the second inclusion reads \(v_n\) as \(\epsilon_n\ne0\).

Source: derived here.
-/
theorem secondClass_ne_zero (n : ℕ) : secondClass n ≠ 0 := by
  intro h
  have hr := congrArg (fun α : Ext.{0} V residue (n + 1) =>
    (Ext.mk₀ biprod.inr).comp α (zero_add (n + 1))) h
  change (Ext.mk₀ biprod.inr).comp
    ((Ext.mk₀ biprod.snd).comp (positiveClass n 1) (zero_add (n + 1)))
    (zero_add (n + 1)) = _ at hr
  rw [Ext.mk₀_comp_mk₀_assoc, biprod.inr_snd, Ext.mk₀_id_comp, Ext.comp_zero] at hr
  exact epsilon_ne_zero n hr

/-- **The actual source kernel contains a nonzero positive native Ext element.**
For `n`, \(k_n\ne0\) follows from the original larger class \(v_n\ne0\).

Source: derived here.
-/
theorem positiveKernel_ne_zero (n : ℕ) : positiveKernel n ≠ 0 := by
  intro h
  exact secondClass_ne_zero n (congrArg Subtype.val h)

/-- **The actual upper off-diagonal operator is the first output of the second input.**
On `V`, use \(A(x,y)=(y,0)\), or \(A=E_{01}\).

Source: derived here.
-/
def upper : End V := End.of (biprod.snd ≫ biprod.inl)

/-- **The actual lower off-diagonal operator is the second output of the first input.**
On `V`, use \(B(x,y)=(0,x)\), or \(B=E_{10}\).

Source: derived here.
-/
def lower : End V := End.of (biprod.fst ≫ biprod.inr)

/-- **The first diagonal operator is the original first-coordinate projector.**
On `V`, use \(P(x,y)=(x,0)\), or \(P=E_{00}\).

Source: derived here.
-/
def firstProjector : End V := End.of (biprod.fst ≫ biprod.inl)

/-- **The second diagonal operator is the complementary original coordinate.**
On `V`, use \(Q(x,y)=(0,y)\), or \(Q=E_{11}\).

Source: derived here.
-/
def secondProjector : End V := End.of (biprod.snd ≫ biprod.inr)

/-- **The ordered product of actual off-diagonal operators is the first projector.**
For the native End multiplication convention, \(AB=P\).

Source: derived here.
-/
theorem upper_lower : upper * lower = firstProjector := by
  apply End.ext
  change (biprod.fst ≫ biprod.inr) ≫ (biprod.snd ≫ biprod.inl) = biprod.fst ≫ biprod.inl
  simp only [Category.assoc, biprod.inr_snd_assoc, Category.id_comp]

/-- **The reverse ordered product is the second projector.**
For the same native multiplication, \(BA=Q\).

Source: derived here.
-/
theorem lower_upper : lower * upper = secondProjector := by
  apply End.ext
  change (biprod.snd ≫ biprod.inl) ≫ (biprod.fst ≫ biprod.inr) = biprod.snd ≫ biprod.inr
  simp only [Category.assoc, biprod.inl_fst_assoc, Category.id_comp]

/-- **The original two-coordinate inclusions give the matrix columns.**
For `V = residue ⊞ residue`, use \(\iota_0(x)=(x,0)\) and \(\iota_1(x)=(0,x)\).

Source: derived here.
-/
def blockInclusion (j : Fin 2) : residue ⟶ V := if j = 0 then biprod.inl else biprod.inr

/-- **The original two-coordinate projections give the matrix rows.**
For the same `V`, use \(\pi_0(x,y)=x\) and \(\pi_1(x,y)=y\).

Source: derived here.
-/
def blockProjection (i : Fin 2) : V ⟶ residue := if i = 0 then biprod.fst else biprod.snd

/-- **The actual matrix records the original End-valued coordinate morphisms.**
For `a : End V`, let \(M(a)_{ij}=\pi_i\circ a\circ\iota_j\in End(residue)\).

Source: derived here.
-/
def blockMatrix (a : End V) : Matrix (Fin 2) (Fin 2) (End residue) :=
  fun i j => End.of (blockInclusion j ≫ a.asHom ≫ blockProjection i)

/-- **The upper operator has the genuine native matrix unit.**
For the original two-coordinate data, \(M(A)=E_{01}\) over `End residue`.

Source: derived here.
-/
theorem upper_matrix : blockMatrix upper = Matrix.single 0 1 (1 : End residue) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply End.ext <;>
    simp [blockMatrix, blockInclusion, blockProjection, upper, Matrix.single, Category.assoc]

/-- **The lower operator has the reverse genuine native matrix unit.**
For the same data, \(M(B)=E_{10}\) over `End residue`.

Source: derived here.
-/
theorem lower_matrix : blockMatrix lower = Matrix.single 1 0 (1 : End residue) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply End.ext <;>
    simp [blockMatrix, blockInclusion, blockProjection, lower, Matrix.single, Category.assoc]

/-- **The ordered source product has the actual first diagonal matrix.**
For native End multiplication, \(M(AB)=E_{00}\).

Source: derived here.
-/
theorem upper_lower_matrix :
    blockMatrix (upper * lower) = Matrix.single 0 0 (1 : End residue) := by
  rw [upper_lower]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply End.ext <;>
    simp [blockMatrix, blockInclusion, blockProjection, firstProjector, Matrix.single,
      Category.assoc]

/-- **The reverse source product has the actual second diagonal matrix.**
For the same native multiplication, \(M(BA)=E_{11}\).

Source: derived here.
-/
theorem lower_upper_matrix :
    blockMatrix (lower * upper) = Matrix.single 1 1 (1 : End residue) := by
  rw [lower_upper]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply End.ext <;>
    simp [blockMatrix, blockInclusion, blockProjection, secondProjector, Matrix.single,
      Category.assoc]

/-- **The canonical compression loses the upper off-diagonal source operator.**
For the actual first retract, \(c(A)=0\).

Source: derived here.
-/
theorem upper_compression : retractEndCompression firstRetract upper = 0 := by
  apply End.ext
  change biprod.inl ≫ (biprod.snd ≫ biprod.inl) ≫ biprod.fst = 0
  simp only [← Category.assoc, biprod.inl_snd, zero_comp]

/-- **The canonical compression also loses the lower off-diagonal source operator.**
For the actual first retract, \(c(B)=0\).

Source: derived here.
-/
theorem lower_compression : retractEndCompression firstRetract lower = 0 := by
  apply End.ext
  change biprod.inl ≫ (biprod.fst ≫ biprod.inr) ≫ biprod.fst = 0
  simp only [Category.assoc, biprod.inr_fst, comp_zero]

/-- **The ordered product survives actual source compression.**
For the same original retract, \(c(AB)=1_{residue}\).

Source: derived here.
-/
theorem upper_lower_compression : retractEndCompression firstRetract (upper * lower) = 1 := by
  rw [upper_lower]
  apply End.ext
  change biprod.inl ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.fst = 𝟙 residue
  simp only [← Category.assoc, biprod.inl_fst, Category.id_comp]

/-- **Upper source precomposition moves an actual positive class into the source kernel.**
For every `n`, \([A]\smile u_n=v_n\).

Source: derived here.
-/
theorem upper_firstClass (n : ℕ) :
    (Ext.mk₀ upper.asHom).comp (firstClass n) (zero_add (n + 1)) = secondClass n := by
  change (Ext.mk₀ (biprod.snd ≫ biprod.inl)).comp
    ((Ext.mk₀ biprod.fst).comp (positiveClass n 1) (zero_add (n + 1)))
    (zero_add (n + 1)) = _
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [Category.assoc, biprod.inl_fst, Category.comp_id] <;> rfl

/-- **Lower source precomposition returns the same nonzero positive class.**
For every `n`, \([B]\smile v_n=u_n\).

Source: derived here.
-/
theorem lower_secondClass (n : ℕ) :
    (Ext.mk₀ lower.asHom).comp (secondClass n) (zero_add (n + 1)) = firstClass n := by
  change (Ext.mk₀ (biprod.fst ≫ biprod.inr)).comp
    ((Ext.mk₀ biprod.snd).comp (positiveClass n 1) (zero_add (n + 1)))
    (zero_add (n + 1)) = _
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [Category.assoc, biprod.inr_snd, Category.comp_id] <;> rfl

/-- **Lower source precomposition annihilates the original first-coordinate class.**
For every `n`, \([B]\smile u_n=0\).

Source: derived here.
-/
theorem lower_firstClass (n : ℕ) :
    (Ext.mk₀ lower.asHom).comp (firstClass n) (zero_add (n + 1)) = 0 := by
  change (Ext.mk₀ (biprod.fst ≫ biprod.inr)).comp
    ((Ext.mk₀ biprod.fst).comp (positiveClass n 1) (zero_add (n + 1)))
    (zero_add (n + 1)) = 0
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [Category.assoc, biprod.inr_fst, comp_zero, Ext.mk₀_zero, Ext.zero_comp]

/-- **The original source-kernel preservation condition is necessary.**
For `n`, \(v_n\in\ker R\) but \(R([B]\smile v_n)=\epsilon_n\ne0\).

Source: derived here.
-/
theorem lower_not_kernel_preserving (n : ℕ) :
    Ext.sourceRestriction firstRetract (n + 1) residue
      ((Ext.mk₀ lower.asHom).comp (positiveKernel n).val (zero_add (n + 1))) ≠ 0 := by
  change Ext.sourceRestriction firstRetract (n + 1) residue
    ((Ext.mk₀ lower.asHom).comp (secondClass n) (zero_add (n + 1))) ≠ 0
  rw [lower_secondClass, firstClass_restriction]
  exact epsilon_ne_zero n

/-- **One order of original off-diagonal maps returns a nonzero positive class.**
For `n`, \([B]\smile([A]\smile u_n)=u_n\ne0\).

Source: derived here.
-/
theorem ordered_source_product_nonzero (n : ℕ) :
    (Ext.mk₀ lower.asHom).comp
      ((Ext.mk₀ upper.asHom).comp (firstClass n) (zero_add (n + 1)))
      (zero_add (n + 1)) ≠ 0 := by
  rw [upper_firstClass, lower_secondClass]
  exact firstClass_ne_zero n

/-- **The reverse original source order annihilates that same positive class.**
For `n`, \([A]\smile([B]\smile u_n)=0\).

Source: derived here.
-/
theorem reverse_source_product_zero (n : ℕ) :
    (Ext.mk₀ upper.asHom).comp
      ((Ext.mk₀ lower.asHom).comp (firstClass n) (zero_add (n + 1)))
      (zero_add (n + 1)) = 0 := by
  rw [lower_firstClass, Ext.comp_zero]

/-- **The original positive kernel is fixed by complementary projection.**
For every `n`, the actual product chart of \(v_n\) is \((0,k_n)\).

Source: derived here.
-/
theorem secondClass_chart (n : ℕ) :
    Ext.sourceSplitEquiv firstRetract (n + 1) residue (secondClass n) =
      (0, positiveKernel n) := by
  apply Prod.ext
  · exact secondClass_kernel n
  · exact Ext.sourceKernelPart_kernel firstRetract (n + 1) (positiveKernel n)

/-- **The original first positive class has no complementary kernel component.**
For `n`, the actual product chart of \(u_n\) is \((\epsilon_n,0)\).

Source: derived here.
-/
theorem firstClass_chart (n : ℕ) :
    Ext.sourceSplitEquiv firstRetract (n + 1) residue (firstClass n) =
      (positiveClass n 1, 0) := by
  apply Prod.ext
  · exact firstClass_restriction n
  · exact Ext.sourceKernelPart_extension firstRetract (n + 1) (positiveClass n 1)

/-- **Weight zero loses an actual nonzero positive kernel class.**
For every `n`, \(W_0(v_n)=0\) although \(v_n\ne0\).

Source: derived here.
-/
theorem weight_zero_noninjective (n : ℕ) :
    ¬ Function.Injective (Ext.sourceWeighted firstRetract (n + 1) residue 0) := by
  intro h
  apply secondClass_ne_zero n
  apply h
  rw [Ext.sourceWeighted_zero, secondClass_kernel, map_zero, map_zero]

/-- **A positive right Yoneda factor preserves the original positive kernel class.**
For `p,q : ℕ`, \(v_p\smile\epsilon_q=v_{p+q+1}\), with the native sum-degree witness.

Source: derived here.
-/
theorem secondClass_positive_product (p q : ℕ) :
    (secondClass p).comp (positiveClass q 1)
      (show (p + 1) + (q + 1) = p + q + 2 by omega) = secondClass (p + q + 1) := by
  change ((Ext.mk₀ biprod.snd).comp (positiveClass p 1) (zero_add (p + 1))).comp
    (positiveClass q 1) (show (p + 1) + (q + 1) = p + q + 2 by omega) = _
  calc
    _ = (Ext.mk₀ biprod.snd).comp
        ((positiveClass p 1).comp (positiveClass q 1)
          (show (p + 1) + (q + 1) = p + q + 2 by omega))
        (zero_add (p + q + 2)) := by
      exact Ext.comp_assoc (Ext.mk₀ biprod.snd) (positiveClass p 1) (positiveClass q 1)
        (zero_add (p + 1)) (by omega) (by omega)
    _ = _ := by rw [positiveClass_one_comp_one]

/-- **The positive-by-positive original kernel product is genuinely nonzero.**
For `p,q : ℕ`, \(v_p\smile\epsilon_q=v_{p+q+1}\ne0\).

Source: derived here.
-/
theorem secondClass_positive_product_nonzero (p q : ℕ) :
    (secondClass p).comp (positiveClass q 1)
      (show (p + 1) + (q + 1) = p + q + 2 by omega) ≠ 0 := by
  rw [secondClass_positive_product]
  exact secondClass_ne_zero (p + q + 1)

/-- **The original coefficient ring has a nonzero element two.**
For the published actual \(R=\mathbb Z/4\), \(2\ne0\).

Source: derived here.
-/
theorem original_two_nonzero : (2 : R) ≠ 0 := by decide

/-- **The same nonzero coefficient has square zero.**
For the actual \(R=\mathbb Z/4\), \(2^2=0\).

Source: derived here.
-/
theorem original_two_square_zero : (2 : R) * 2 = 0 := by decide

/-- **Integer coefficient two acts by zero on the actual residue target.**
For the published `residue` with underlying \(\mathbb Z/2\), \(2\,1_{residue}=0\).

Source: derived here.
-/
theorem coefficient_two_zero : (2 : ℤ) • (𝟙 residue) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • x = 0
  fin_cases x <;> decide

/-- **An arbitrary noninvertible target coefficient annihilates the actual positive kernel.**
For `n` and `k : ker R_{n+1}`, postcomposition with \(2\,1_{residue}\) gives zero.

Source: derived here.
-/
theorem coefficient_two_kernel (n : ℕ) (k : Ext.sourceKernel firstRetract (n + 1) residue) :
    Ext.sourceKernelCoefficient firstRetract (n + 1) ((2 : ℤ) • (𝟙 residue)) k = 0 := by
  rw [coefficient_two_zero]
  apply Subtype.ext
  change k.val.comp (Ext.mk₀ (0 : residue ⟶ residue)) (add_zero (n + 1)) = 0
  rw [Ext.mk₀_zero, Ext.comp_zero]

/-- **The original coefficient map kills a nonzero positive native kernel class.**
For every `n`, \(K(2\,1_{residue})(k_n)=0\) and \(k_n\ne0\).

Source: derived here.
-/
theorem coefficient_two_noninjective (n : ℕ) :
    ¬ Function.Injective
      (Ext.sourceKernelCoefficient firstRetract (n + 1) ((2 : ℤ) • (𝟙 residue))) := by
  intro h
  apply positiveKernel_ne_zero n
  apply h
  rw [coefficient_two_kernel, map_zero]

end MathlibExtTest.PositiveExtKernelBlock
