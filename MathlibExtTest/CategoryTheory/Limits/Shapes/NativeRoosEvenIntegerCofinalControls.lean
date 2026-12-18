/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalHomologyNatIso
public import MathlibExtTest.CategoryTheory.Limits.Shapes.OriginalRoosNativeIntegerHomology
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalIntegerCokernel
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual integer cofinal native equivalence with noninjective and choice-dependent products

The original doubling tower and even cofinal schedule give an actual
native cochain homotopy equivalence. Coordinate restriction has a genuine
kernel. The original alternating native degree-one class has a nonzero
constant-one cokernel readout under the selected multiplication-by-four
model. Least-above and identity back-products differ but their actual
native homology inverses agree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace NativeRoosEvenIntegerCofinalControls

open CofinalIntegerCokernel (Z tower evenIndex even_monotone even_cofinal pulseClass selectedOne)

/-- **The actual native even cofinal integer comparison.**
Here $A$ is the original integer doubling tower, $s(n)=2n$ and $B=s^*A$ has the original
multiplication-by-four bonds. Put $u=\rho_s:\mathcal R(A)\to\mathcal R(B)$.

Source: derived here.
-/
def comparison : originalRoosComplex tower ⟶
    originalRoosComplex (even_monotone.functor.op ⋙ tower) :=
  nativeRoosRestriction evenIndex even_monotone tower

/-- **The actual native even cofinal comparison is a quasi-isomorphism.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u$ have the preceding data. The actual finite native cochain homotopy
equivalence proves that $u$ is a native quasi-isomorphism.

Source: derived here.
-/
theorem comparison_quasiIso : HomologicalComplex.QuasiIso comparison :=
  nativeRoosCofinal_quasiIso evenIndex even_monotone even_cofinal tower

/-- **A genuine original integer product vector omitted by even restriction.**
Here $A$ is the original doubling tower. Let $x\in P(A)$ have original coordinate one
at index one and zero elsewhere, constructed by the native original product chart.

Source: derived here.
-/
def oddVector : sequentialProduct tower :=
  FiniteMatrixIntegerPerturbation.vector (fun n => if n = 1 then 1 else 0)

/-- **The original omitted integer vector is nonzero.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,x$ have the preceding data. Its actual original coordinate at one is one, so $x\ne0$.

Source: derived here.
-/
theorem oddVector_nonzero : oddVector ≠ 0 := by
  intro h
  have e := FiniteMatrixIntegerPerturbation.coords_vector (fun n => if n = 1 then 1 else 0) 1
  change FiniteMatrixIntegerPerturbation.coords oddVector 1 = _ at e
  rw [h] at e
  norm_num [FiniteMatrixIntegerPerturbation.coords] at e

/-- **The actual original even product restriction kills the nonzero omitted vector.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,x$ have the preceding data. The original product map satisfies $R_s(x)=0$,
because no integer of the form $2n$ is one.

Source: derived here.
-/
theorem evenProduct_kills_oddVector :
    (productRestriction even_monotone.functor.op tower).hom oddVector = 0 := by
  let e := (ModuleCat.piIsoPi
    (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n))).toLinearEquiv
  apply e.injective
  rw [map_zero]
  funext n
  have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom oddVector)
    (productRestriction_π even_monotone.functor.op tower n)
  change (Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n).hom
      ((productRestriction even_monotone.functor.op tower).hom oddVector) =
    (Pi.π (fun n : ℕ => tower.obj (op n)) (evenIndex n)).hom oddVector at h
  rw [← FiniteMatrixIntegerPerturbation.coords_projection] at h
  change _ = FiniteMatrixIntegerPerturbation.coords
    (FiniteMatrixIntegerPerturbation.vector (fun n => if n = 1 then 1 else 0)) (evenIndex n) at h
  rw [FiniteMatrixIntegerPerturbation.coords_vector] at h
  have hn : evenIndex n ≠ 1 := by
    simp only [evenIndex]
    omega
  rw [if_neg hn] at h
  have hc := congrArg
    (fun f : sequentialProduct (even_monotone.functor.op ⋙ tower) ⟶ Z =>
      f.hom ((productRestriction even_monotone.functor.op tower).hom oddVector))
    (ModuleCat.piIsoPi_hom_ker_subtype
      (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n)
  exact hc.trans h

/-- **The actual original even product restriction is not injective.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,x$ have the preceding data. Since $x\ne0$ and $R_s(x)=0$,
the original degree-zero product component is not injective.

Source: derived here.
-/
theorem evenProduct_not_injective :
    ¬ Function.Injective (productRestriction even_monotone.functor.op tower).hom := by
  intro h
  apply oddVector_nonzero
  exact h (by rw [evenProduct_kills_oddVector, map_zero])

/-- **A genuine kernel vector in the actual native degree-zero cochain term.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,x$ have the preceding data and $e_0^A:\mathcal R(A)^0\cong P(A)$.
Put $\widetilde x=(e_0^A)^{-1}(x)$ in the actual native source term.

Source: derived here.
-/
def nativeOddVector : (originalRoosComplex tower).X 0 :=
  (originalRoosTermZero tower).toLinearEquiv.symm oddVector

/-- **The actual native omitted source vector is nonzero.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,x,\widetilde x,e_0^A$ have the preceding data. The native term Iso and $x\ne0$
give $\widetilde x\ne0$.

Source: derived here.
-/
theorem nativeOddVector_nonzero : nativeOddVector ≠ 0 := by
  intro h
  apply oddVector_nonzero
  apply (originalRoosTermZero tower).toLinearEquiv.symm.injective
  simpa only [nativeOddVector, map_zero] using h

/-- **The actual native cofinal comparison kills the omitted source vector in degree zero.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\widetilde x$ have the preceding data. The actual original product readout
gives $u^0(\widetilde x)=0$ in the actual selected native cochain term.

Source: derived here.
-/
theorem comparison_zero_kills_nativeOddVector : (comparison.f 0).hom nativeOddVector = 0 := by
  apply (originalRoosTermZero (even_monotone.functor.op ⋙ tower)).toLinearEquiv.injective
  rw [map_zero]
  have h := congrArg
    (fun f : sequentialProduct tower ⟶ sequentialProduct (even_monotone.functor.op ⋙ tower) =>
      f.hom oddVector)
    (nativeRoosRestriction_read_zero evenIndex even_monotone tower)
  exact h.trans evenProduct_kills_oddVector

/-- **The actual native quasi-isomorphism has a noninjective degree-zero component.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\widetilde x$ have the preceding data. The actual nonzero vector
$\widetilde x$ lies in the kernel of $u^0$, although $u$ is a native quasi-isomorphism.

Source: derived here.
-/
theorem comparison_zero_not_injective : ¬ Function.Injective (comparison.f 0).hom := by
  intro h
  apply nativeOddVector_nonzero
  exact h (by rw [comparison_zero_kills_nativeOddVector, map_zero])

/-- **The actual original nonzero native degree-one class in the selected cofinal model.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u$ have the preceding data and $\eta\ne0$ is the published actual source class.
Put $\eta_B=H^1(u)(\eta)$ in the actual selected native homology object.

Source: derived here.
-/
def selectedNativeClass : (originalRoosComplex (even_monotone.functor.op ⋙ tower)).homology 1 :=
  (HomologicalComplex.homologyMap comparison 1).hom OriginalRoosNativeIntegerHomology.nativeClass

/-- **The selected native class has the actual constant-one original cokernel readout.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\eta_B$ have the preceding data, $q_B:P(B)\to L^1(B)$ is the original quotient,
and $\mathbf1\in P(B)$ is the published constant-one vector. Then $\chi_B(\eta_B)=q_B(\mathbf1)$.

Source: derived here.
-/
theorem selectedNativeClass_original_readout :
    (originalRoosHomologyOneCokernel (even_monotone.functor.op ⋙ tower)).hom.hom
        selectedNativeClass =
      (sequentialLimOneπ (even_monotone.functor.op ⋙ tower)).hom selectedOne := by
  have h := congrArg
    (fun f : (originalRoosComplex tower).homology 1 ⟶
        sequentialLimOne (even_monotone.functor.op ⋙ tower) =>
      f.hom OriginalRoosNativeIntegerHomology.nativeClass)
    (nativeRoosCofinalHomologyOne_forward evenIndex even_monotone tower)
  change _ = (limOneRestriction evenIndex even_monotone tower).hom
    ((originalRoosHomologyOneCokernel tower).hom.hom
      OriginalRoosNativeIntegerHomology.nativeClass) at h
  rw [OriginalRoosNativeIntegerHomology.nativeClass_original_readout] at h
  have hξ := CofinalIntegerCokernel.cofinal_class_value
  rw [cofinalLimOneIso_hom] at hξ
  exact h.trans hξ

/-- **The actual selected native cofinal class is nonzero.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\eta_B$ have the preceding data. Its actual original constant-one cokernel
readout is nonzero, hence $\eta_B\ne0$ in the native selected homology object.

Source: derived here.
-/
theorem selectedNativeClass_nonzero : selectedNativeClass ≠ 0 := by
  intro h
  have e := selectedNativeClass_original_readout
  rw [h, map_zero] at e
  exact CofinalIntegerCokernel.selectedOneClass_nonzero e.symm

/-- **The actual least-above native cofinal inverse returns the original nonzero class.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\eta_B$ have the preceding data and $t$ is the least-above schedule.
Then $H^1(\beta_{s,t})(\eta_B)=\eta$ by the actual native homology Iso return law.

Source: derived here.
-/
theorem selectedNativeClass_least_back :
    (HomologicalComplex.homologyMap
      (nativeRoosBack evenIndex (leastCofinalIndex evenIndex even_cofinal) even_monotone
        (leastCofinalIndex_monotone evenIndex even_cofinal)
        (leastCofinalIndex_spec evenIndex even_cofinal) tower) 1).hom selectedNativeClass =
      OriginalRoosNativeIntegerHomology.nativeClass := by
  let e := (nativeRoosCofinalHomologyNatIso evenIndex even_monotone even_cofinal 1).app tower
  exact e.toLinearEquiv.symm_apply_apply OriginalRoosNativeIntegerHomology.nativeClass

private theorem identity_upper : ∀ n, n ≤ evenIndex (id n) := by
  intro n
  simp only [evenIndex, id_eq]
  omega

private theorem selectedOne_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n).hom selectedOne = 1 := by
  exact congrArg (fun f : ModuleCat.of ℤ (ℕ → ℤ) ⟶ Z => f.hom (fun _ => 1))
    (ModuleCat.piIsoPi_inv_kernel_ι
      (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n)

private theorem least_even_two : leastCofinalIndex evenIndex even_cofinal 2 = 1 := by
  have hmin := leastCofinalIndex_selected_le evenIndex even_cofinal 1
  have hspec := leastCofinalIndex_spec evenIndex even_cofinal 2
  norm_num only [evenIndex] at hmin hspec
  omega

/-- **The actual least-above product back-map has value one at original coordinate two.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s$ have the preceding data, $t$ is the least-above schedule and
$\mathbf1\in P(B)$ is the published constant-one vector. Then
$\pi_2^A(R_{\mathrm{back},s,t}(\mathbf1))=1$, since $t(2)=1$ and the remaining bond is identity.

Source: derived here.
-/
theorem least_back_coordinate_two :
    (Pi.π (fun n : ℕ => tower.obj (op n)) 2).hom
      ((cofinalProductBack evenIndex (leastCofinalIndex evenIndex even_cofinal) even_monotone
        (leastCofinalIndex_monotone evenIndex even_cofinal)
        (leastCofinalIndex_spec evenIndex even_cofinal) tower).hom selectedOne) = (1 : ℤ) := by
  have h := congrArg
    (fun f : sequentialProduct (even_monotone.functor.op ⋙ tower) ⟶ Z => f.hom selectedOne)
    (nativeCofinalProductBack_projection evenIndex (leastCofinalIndex evenIndex even_cofinal)
      even_monotone (leastCofinalIndex_monotone evenIndex even_cofinal)
      (leastCofinalIndex_spec evenIndex even_cofinal) tower 2)
  simpa only [ModuleCat.comp_apply, selectedOne_coordinate, least_even_two, evenIndex,
    bonding_self, ModuleCat.hom_id, LinearMap.id_apply] using h

/-- **The actual identity-choice product back-map has value four at original coordinate two.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,\mathbf1$ have the preceding data and the valid upper choice is $t=\mathrm{id}$.
Then $\pi_2^A(R_{\mathrm{back},s,\mathrm{id}}(\mathbf1))=4$ from the two original doubling bonds.

Source: derived here.
-/
theorem identity_back_coordinate_two :
    (Pi.π (fun n : ℕ => tower.obj (op n)) 2).hom
      ((cofinalProductBack evenIndex id even_monotone monotone_id (by
        exact identity_upper) tower).hom
        selectedOne) = (4 : ℤ) := by
  have h := congrArg
    (fun f : sequentialProduct (even_monotone.functor.op ⋙ tower) ⟶ Z => f.hom selectedOne)
    (nativeCofinalProductBack_projection evenIndex id even_monotone monotone_id
      identity_upper tower 2)
  change _ = (bonding tower 2 (evenIndex (id 2)) (identity_upper 2)).hom
    ((Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) (id 2)).hom
      selectedOne) at h
  rw [selectedOne_coordinate] at h
  change _ = (tower.map (homOfLE (by decide : (2 : ℕ) ≤ 4)).op).hom (1 : ℤ) at h
  have hv : (tower.map (homOfLE (by decide : (2 : ℕ) ≤ 4)).op).hom (1 : ℤ) = 4 := by
    change CofinalIntegerCokernel.twice.hom (CofinalIntegerCokernel.twice.hom (1 : ℤ)) = 4
    norm_num [CofinalIntegerCokernel.twice, two_nsmul]
  exact h.trans hv

/-- **The actual original product back-choices are different.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s$ have the preceding data. The least-above and identity upper choices have
different actual product back-maps, because their coordinate-two values on $\mathbf1$ are $1,4$.

Source: derived here.
-/
theorem actual_product_back_choices_differ :
    cofinalProductBack evenIndex id even_monotone monotone_id (by exact identity_upper) tower ≠
      cofinalProductBack evenIndex (leastCofinalIndex evenIndex even_cofinal) even_monotone
        (leastCofinalIndex_monotone evenIndex even_cofinal)
        (leastCofinalIndex_spec evenIndex even_cofinal) tower := by
  intro h
  have e := congrArg (fun f => (Pi.π (fun n : ℕ => tower.obj (op n)) 2).hom (f.hom selectedOne)) h
  rw [identity_back_coordinate_two, least_back_coordinate_two] at e
  norm_num at e

/-- **The actual identity upper choice gives the same native cofinal inverse class.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\eta_B$ have the preceding data. Since $n\le2n$, the original upper choice
$t=\mathrm{id}$ is valid and $H^1(\beta_{s,\mathrm{id}})(\eta_B)=\eta$.

Source: derived here.
-/
theorem selectedNativeClass_identity_back :
    (HomologicalComplex.homologyMap
      (nativeRoosBack evenIndex id even_monotone monotone_id (by exact identity_upper) tower) 1).hom
      selectedNativeClass = OriginalRoosNativeIntegerHomology.nativeClass := by
  rw [nativeRoosBackChoice_homology evenIndex (leastCofinalIndex evenIndex even_cofinal) id
    even_monotone (leastCofinalIndex_monotone evenIndex even_cofinal) monotone_id
    (leastCofinalIndex_spec evenIndex even_cofinal) identity_upper tower 1]
  exact selectedNativeClass_least_back

/-- **The actual integer cofinal comparison is a native Iso on homology but not on its first term.**
$A$ is the original integer doubling tower, $s(n)=2n$, $B=s^*A$ and
$u=\rho_s:\mathcal R(A)\to\mathcal R(B)$ is the actual native cochain comparison.
Here $A,B,s,u,\eta_B$ have the preceding data. The actual cochain map is a native
quasi-isomorphism, its first component is noninjective, and the actual selected class is nonzero.

Source: derived here.
-/
theorem actual_native_even_cofinal_control : HomologicalComplex.QuasiIso comparison ∧
    ¬ Function.Injective (comparison.f 0).hom ∧ selectedNativeClass ≠ 0 :=
  ⟨comparison_quasiIso, comparison_zero_not_injective, selectedNativeClass_nonzero⟩

end NativeRoosEvenIntegerCofinalControls
