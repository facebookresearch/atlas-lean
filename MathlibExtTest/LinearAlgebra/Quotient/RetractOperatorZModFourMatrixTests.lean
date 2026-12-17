/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RetractKernelQuotientAction
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic

/-!
# Original Mod-4 matrix operators across a rank-one retract

Let $R=\mathbb Z/4$, $Y=R^2$, $X=R$, $i(x)=(x,0)$ and $r(y)=y_0$.
The original projector is $E_{00}$. The off-diagonal matrices
$A=2E_{01}$ and $B=E_{10}$ each have zero rank-one reader, while their ordered
product $AB=2E_{00}$ has nonzero reader. The reverse product is $2E_{11}$.
Thus the unrestricted reader is not multiplicative; $A$ also fails to preserve
$\ker r$, so its quotient operator cannot be supplied by a false invariance claim.

The diagonal matrix $D=2E_{00}+E_{11}$ commutes with the projector and has a
native quotient operator. The original nonzero class $[i(1)]$ is sent to
$[i(2)]\ne0$ and then to zero. The chart is the native first-isomorphism map,
and the coefficient-two square-zero behavior is established over $\mathbb Z/4$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits.WeightedKernel

namespace RetractOperatorZModFourMatrixTests

/-- **The original coefficient ring has characteristic four.**
Let $R=\mathbb Z/4$, retaining its native ring and module structures.
Its scalar $2$ is nonzero and has square zero.

Source: derived here.
-/
abbrev R := ZMod 4

/-- **The original ambient coefficient module has two coordinates.**
For $R=\mathbb Z/4$, let $Y=R^2$, indexed by $\operatorname{Fin}(2)$.
Matrix multiplication acts through the native linear matrix action on $Y$.

Source: derived here.
-/
abbrev Y := Fin 2 → R

/-- **The original rank-one inclusion into the Mod-4 coefficient module.**
For $R=\mathbb Z/4$ and $Y=R^2$, let $i:R\to Y$ be $i(x)=(x,0)$.
This is an actual linear map, not a chosen quotient representative.

Source: derived here.
-/
def i : R →ₗ[R] Y where
  toFun x j := if j = 0 then x else 0
  map_add' x y := by
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  map_smul' c x := by
    funext j
    by_cases hj : j = 0 <;> simp [hj]

/-- **The original coordinate reader onto the Mod-4 rank-one module.**
For $Y=(\mathbb Z/4)^2$, let $r:Y\to\mathbb Z/4$ be $r(y)=y_0$.
The reader is the native linear coordinate projection.

Source: derived here.
-/
def r : Y →ₗ[R] R := LinearMap.proj (0 : Fin 2)

/-- **The original rank-one Mod-4 projector matrix.**
For $Y=(\mathbb Z/4)^2$, put $P=E_{00}$. Its native linear action is the
projector $i\circ r$ associated with the original split coordinate reader.

Source: derived here.
-/
def P : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1

/-- **The coefficient-two upper off-diagonal Mod-4 operator.**
Put $A=2E_{01}\in M_2(\mathbb Z/4)$. It sends $(x,y)$ to $(2y,0)$,
so it can send the original reader kernel outside itself.

Source: derived here.
-/
def A : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 2

/-- **The lower off-diagonal Mod-4 operator.**
Put $B=E_{10}\in M_2(\mathbb Z/4)$. It sends $(x,y)$ to $(0,x)$.
Together with $A=2E_{01}$ it detects the order of matrix multiplication.

Source: derived here.
-/
def B : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1

/-- **The diagonal projector-commuting Mod-4 coefficient operator.**
Put $D=2E_{00}+E_{11}\in M_2(\mathbb Z/4)$. It sends $(x,y)$ to
$(2x,y)$ and therefore commutes with the original projector $P=E_{00}$.

Source: derived here.
-/
def D : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 2 + Matrix.single 1 1 1

/-- **The literal original rank-one reader of a Mod-4 matrix.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
For $M\in M_2(\mathbb Z/4)$, put $c_M=r\circ M\circ i$ using the native
matrix-to-linear-map action. This is a client reader; no unrestricted
multiplicative operator factory is asserted.

Source: derived here.
-/
def readMatrix (M : Matrix (Fin 2) (Fin 2) R) : R →ₗ[R] R :=
  r.comp (M.mulVecLin.comp i)

/-- **The original coordinate inclusion and reader are a splitting.**
For $i(x)=(x,0)$ and $r(y)=y_0$, one has $r\circ i=1_R$ over
$R=\mathbb Z/4$. This earns the native quotient chart used below.

Source: derived here.
-/
theorem split : r.comp i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [r, i]

/-- **The original coordinate maps give an actual categorical module retract.**
For $R=\mathbb Z/4$, the maps $i(x)=(x,0)$ and $r(y)=y_0$ give an actual
retract $q:R\triangleleft R^2$ in the native module category. Its identity
is the original linear splitting, not an expected quotient isomorphism.

Source: derived here.
-/
def q : Retract (ModuleCat.of R R) (ModuleCat.of R Y) where
  i := ModuleCat.ofHom i
  r := ModuleCat.ofHom r
  retract := by
    apply ModuleCat.hom_ext
    exact split

/-- **The original matrix reader is the existing generic retract compression.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $q:R\triangleleft Y$ be the module-category retract given by $i,r$.
For $M\in M_2(\mathbb Z/4)$, the literal reader $c_M=r\circ M\circ i$
is the underlying linear map of the existing generic compression on $q$.
This gives the original module interpretation without defining another factory.

Source: derived here.
-/
theorem readMatrix_eq_existingCompression (M : Matrix (Fin 2) (Fin 2) R) :
    readMatrix M =
      (retractEndCompression q (End.of (ModuleCat.ofHom M.mulVecLin))).asHom.hom := by
  simpa only [q, readMatrix] using
    (retractEndCompression_module_hom q (End.of (ModuleCat.ofHom M.mulVecLin))).symm

/-- **The original projector is the native action of its displayed matrix.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
For $P=E_{00}$ and the original splitting $i,r$, the actual linear maps
satisfy $P=i\circ r$. This identifies the projector used in the quotient law.

Source: derived here.
-/
theorem projector_matrix : P.mulVecLin = i.comp r := by
  apply LinearMap.ext
  intro y
  funext j
  fin_cases j <;> simp [P, i, r, Matrix.single_mulVec]

/-- **The Mod-4 upper off-diagonal operator has zero original reader.**
For $A=2E_{01}$, $i(x)=(x,0)$ and $r(y)=y_0$, one has $c_A=0$.
The assertion evaluates the actual maps and assumes no output value.

Source: derived here.
-/
theorem upper_reader_zero : readMatrix A = 0 := by
  apply LinearMap.ext
  intro x
  simp [readMatrix, A, i, r, Matrix.single_mulVec]

/-- **The Mod-4 lower off-diagonal operator has zero original reader.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For $B=E_{10}$ and the original coordinate retract, one has $c_B=0$.
Its nonzero ambient image is discarded by the original reader.

Source: derived here.
-/
theorem lower_reader_zero : readMatrix B = 0 := by
  apply LinearMap.ext
  intro x
  simp [readMatrix, B, i, r, Matrix.single_mulVec]

/-- **The ordered off-diagonal product has the original nonzero rank-one support.**
For $A=2E_{01}$ and $B=E_{10}$ in $M_2(\mathbb Z/4)$, one has
$AB=2E_{00}$. The first coefficient and matrix indices are passed to the
native matrix-unit multiplication law in their original order.

Source: derived here.
-/
theorem upper_lower_product : A * B = Matrix.single 0 0 (2 : R) := by
  simpa only [A, B, mul_one] using
    Matrix.single_mul_single_same (2 : R) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : R)

/-- **The reverse off-diagonal product has a different original support.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use the original matrices $A=2E_{01}$ and $B=E_{10}$ in $M_2(R)$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For the same $A,B$, one has $BA=2E_{11}$. In particular, the original
coordinate reader distinguishes this ordered product from $AB$.

Source: derived here.
-/
theorem lower_upper_product : B * A = Matrix.single 1 1 (2 : R) := by
  simpa only [A, B, one_mul] using
    Matrix.single_mul_single_same (1 : R) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (2 : R)

/-- **The ordered off-diagonal product has coefficient-two original reader.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use the original matrices $A=2E_{01}$ and $B=E_{10}$ in $M_2(R)$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For the genuine matrices $A,B$, the original scalar $1\in\mathbb Z/4$
satisfies $c_{AB}(1)=2$. Both operands have zero reader, so the assertion
retains the contribution lost by separate compression.

Source: derived here.
-/
theorem upper_lower_reader_two : readMatrix (A * B) 1 = 2 := by
  rw [upper_lower_product]
  simp [readMatrix, i, r, Matrix.single_mulVec]

/-- **The reverse off-diagonal product has zero original reader.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use the original matrices $A=2E_{01}$ and $B=E_{10}$ in $M_2(R)$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For $BA=2E_{11}$, the original rank-one reader is $c_{BA}=0$.
This is a map equality rather than only evaluation at one scalar.

Source: derived here.
-/
theorem lower_upper_reader_zero : readMatrix (B * A) = 0 := by
  rw [lower_upper_product]
  apply LinearMap.ext
  intro x
  simp [readMatrix, i, r, Matrix.single_mulVec]

/-- **The discarded off-diagonal coefficients obstruct unrestricted multiplicativity.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For $A=2E_{01}$ and $B=E_{10}$, one has $c_{AB}\ne c_A\circ c_B$.
The original scalar $1$ detects $2\ne0$ in $\mathbb Z/4$, although both
separate original readers vanish.

Source: derived here.
-/
theorem unrestricted_reader_not_multiplicative :
    readMatrix (A * B) ≠ (readMatrix A).comp (readMatrix B) := by
  intro h
  have hx := DFunLike.congr_fun h (1 : R)
  rw [upper_reader_zero, lower_reader_zero, upper_lower_reader_two] at hx
  have h20 : (2 : R) ≠ 0 := by decide
  exact h20 hx

/-- **The original off-diagonal Mod-4 matrices do not commute.**
For $A=2E_{01}$ and $B=E_{10}$, one has $AB\ne BA$.
Applying the original rank-one reader to the products at $1$ gives $2$ and $0$.

Source: derived here.
-/
theorem off_diagonal_noncommuting : A * B ≠ B * A := by
  intro h
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => readMatrix M 1) h
  rw [upper_lower_reader_two, lower_upper_reader_zero] at hx
  have h20 : (2 : R) ≠ 0 := by decide
  exact h20 hx

/-- **The upper off-diagonal operator violates actual kernel invariance.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use the original matrix $A=2E_{01}\in M_2(R)$.
The original vector $e_1=(0,1)$ belongs to $\ker r$, but
$A(e_1)=(2,0)\notin\ker r$. Hence $A(\ker r)\nsubseteq\ker r$;
no native quotient operator for $A$ may be supplied using a false kernel condition.

Source: derived here.
-/
theorem upper_not_kernel_preserving :
    ¬ LinearMap.ker r ≤ (LinearMap.ker r).comap A.mulVecLin := by
  intro h
  have he : (Pi.single (1 : Fin 2) (1 : R)) ∈ LinearMap.ker r := by
    simp [r]
  have hae := h he
  change r (A.mulVecLin (Pi.single (1 : Fin 2) (1 : R))) = 0 at hae
  have h20 : (2 : R) ≠ 0 := by decide
  apply h20
  simpa [r, A, Matrix.single_mulVec] using hae

/-- **The diagonal Mod-4 operator commutes with the original projector.**
For $D=2E_{00}+E_{11}$ and $P=E_{00}$, one has $DP=PD$.
This is the actual matrix equality from which the quotient condition is earned.

Source: derived here.
-/
theorem diagonal_commutes_projector : D * P = P * D := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [D, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

/-- **The diagonal Mod-4 linear action commutes with the actual split projector.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use $D=2E_{00}+E_{11}$ and $P=E_{00}$ in $M_2(R)$.
For the original $i,r$ and $D$, one has
$D\circ(i\circ r)=(i\circ r)\circ D$ as linear maps on $R^2$.
The equality is induced by native matrix multiplication and the original projector law.

Source: derived here.
-/
theorem diagonal_linear_projector :
    D.mulVecLin.comp (i.comp r) = (i.comp r).comp D.mulVecLin := by
  rw [← projector_matrix, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    diagonal_commutes_projector]

/-- **The original diagonal matrix defines a native categorical endomorphism.**
For $D=2E_{00}+E_{11}$ on $R^2$, let $d$ be the native module-category
endomorphism whose underlying linear action is exactly $D$.

Source: derived here.
-/
def diagonalEnd : End (ModuleCat.of R Y) := End.of (ModuleCat.ofHom D.mulVecLin)

/-- **The original diagonal endomorphism commutes with the categorical retract projector.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $q:R\triangleleft Y$ be the retract given by $i,r$, and let $d$ be the native endomorphism
of $Y$ given by $D=2E_{00}+E_{11}$. Its projector is $p_q=i\circ r$.
For the actual retract $q$ and diagonal endomorphism $d$, one has $dp_q=p_qd$.
The equality is the original matrix projector equality interpreted through native
endomorphism multiplication; no opaque centralizer membership is assumed.

Source: derived here.
-/
theorem diagonalEnd_commutes : Commute diagonalEnd (retractEndProjector q) := by
  change diagonalEnd * retractEndProjector q = retractEndProjector q * diagonalEnd
  apply End.ext
  apply ModuleCat.hom_ext
  change D.mulVecLin.comp (i.comp r) = (i.comp r).comp D.mulVecLin
  exact diagonal_linear_projector

/-- **The original diagonal operator is an earned element of the native centralizer.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $q:R\triangleleft Y$ be the retract given by $i,r$, and let $d$ be the native endomorphism
of $Y$ given by $D=2E_{00}+E_{11}$. Its projector is $p_q=i\circ r$.
The endomorphism $d$ belongs to $C_{\operatorname{End}(R^2)}(\{p_q\})$
by its original matrix commutation. It is therefore a genuine input to the
existing centralizer ring action, with no supplied coefficient-action premise.

Source: derived here.
-/
def diagonalCentralizer :
    Subring.centralizer ({retractEndProjector q} : Set (End (ModuleCat.of R Y))) :=
  ⟨diagonalEnd, by
    apply Subring.mem_centralizer_iff.mpr
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact diagonalEnd_commutes.eq.symm⟩

/-- **The diagonal Mod-4 operator earns its original kernel condition.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
For $D=2E_{00}+E_{11}$, one has $D(\ker r)\subseteq\ker r$.
The condition follows from the actual split/projector compatibility theorem,
with the original maps and no assumed quotient action.

Source: derived here.
-/
theorem diagonal_kernel_preserving :
    LinearMap.ker r ≤ (LinearMap.ker r).comap D.mulVecLin :=
  retractEndCompression_kernel_condition q diagonalEnd diagonalEnd_commutes

/-- **The diagonal Mod-4 reader is the original coefficient-two scalar map.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Use the original diagonal matrix $D=2E_{00}+E_{11}$ in $M_2(R)$.
Write $c_M=r\circ M\circ i$ for the original reader of a matrix $M\in M_2(R)$.
For every $x\in\mathbb Z/4$, the original maps satisfy $c_D(x)=2x$.
The formula evaluates $r\circ D\circ i$ using the actual diagonal matrix.

Source: derived here.
-/
theorem diagonal_reader (x : R) : readMatrix D x = 2 * x := by
  simp [readMatrix, D, i, r, Matrix.single_mulVec]

/-- **The existing centralizer action retains the original coefficient-two output.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $q:R\triangleleft Y$ be the retract given by $i,r$, and let $d$ be the native endomorphism
of $Y$ given by $D=2E_{00}+E_{11}$. Its projector is $p_q=i\circ r$.
The existing action is $c_q(a)=r\circ a\circ i$ on $R$.
For the earned input $d\in C_{\operatorname{End}(R^2)}(\{p_q\})$, the
existing ring action on the rank-one module satisfies $c_q(d)(1)=2\ne0$.
This is the same original matrix reader that supplies the genuine quotient action.

Source: derived here.
-/
theorem original_centralizer_output_two :
    (retractCentralizerAction q diagonalCentralizer).asHom.hom (1 : R) = 2 := by
  change (retractEndCompression q diagonalEnd).asHom.hom (1 : R) = 2
  rw [← readMatrix_eq_existingCompression D]
  simpa using diagonal_reader (1 : R)

/-- **The original class of the first coordinate is nonzero in the retract quotient.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
For $\eta=[i(1)]\in R^2/\ker r$, one has $\eta\ne0$.
The native first-isomorphism chart sends this original class to $1\ne0$ in $R$.

Source: derived here.
-/
theorem original_quotient_class_nonzero : (LinearMap.ker r).mkQ (i 1) ≠ 0 := by
  intro h
  have hx := congrArg
    (r.quotKerEquivOfSurjective (LinearMap.surjective_of_comp_eq_id i r split)) h
  have h10 : (1 : R) ≠ 0 := by decide
  apply h10
  simpa [r, i] using hx

/-- **The diagonal quotient operator sends the original unit class to coefficient two.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $\bar D$ be the native operator induced by $D=2E_{00}+E_{11}$ on $Y/\ker r$.
Let $\eta=[i(1)]$. The earned native quotient action of $D$ satisfies
$\bar D(\eta)=[i(2)]$. This follows from original matrix evaluation,
without an expected-value premise or a replacement class.

Source: derived here.
-/
theorem diagonal_quotient_unit :
    (LinearMap.ker r).mapQ (LinearMap.ker r) D.mulVecLin diagonal_kernel_preserving
        ((LinearMap.ker r).mkQ (i 1)) = (LinearMap.ker r).mkQ (i 2) := by
  rw [Submodule.mapQ_apply]
  congr 1
  funext j
  fin_cases j <;> simp [D, i, Matrix.single_mulVec]

/-- **The coefficient-two original quotient class remains nonzero.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
For $R=\mathbb Z/4$ and the original retract quotient, $[i(2)]\ne0$.
The native chart detects the nonzero scalar $2$, although $2^2=0$ in $R$.

Source: derived here.
-/
theorem coefficient_two_quotient_class_nonzero : (LinearMap.ker r).mkQ (i 2) ≠ 0 := by
  intro h
  have hx := congrArg
    (r.quotKerEquivOfSurjective (LinearMap.surjective_of_comp_eq_id i r split)) h
  have h20 : (2 : R) ≠ 0 := by decide
  apply h20
  simpa [r, i] using hx

/-- **The diagonal quotient operator kills the coefficient-two original class.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $\bar D$ be the native operator induced by $D=2E_{00}+E_{11}$ on $Y/\ker r$.
For the same genuine native quotient action, one has $\bar D([i(2)])=0$.
The original matrix sends $i(2)$ to $i(4)=0$ over $\mathbb Z/4$.

Source: derived here.
-/
theorem diagonal_quotient_two :
    (LinearMap.ker r).mapQ (LinearMap.ker r) D.mulVecLin diagonal_kernel_preserving
        ((LinearMap.ker r).mkQ (i 2)) = 0 := by
  rw [Submodule.mapQ_apply]
  have h22 : (2 : R) * (2 : R) = 0 := by decide
  have hz : D.mulVecLin (i 2) = 0 := by
    funext j
    fin_cases j <;> simp [D, i, Matrix.single_mulVec, h22]
  rw [hz, map_zero]

/-- **Two original diagonal quotient steps exhibit a nonzero intermediate image.**
Let $R=\mathbb Z/4$, $Y=\operatorname{Fin}(2)\to R$, $i(x)=(x,0)$ and $r(y)=y_0$.
Let $\bar D$ be the native operator induced by $D=2E_{00}+E_{11}$ on $Y/\ker r$.
Let $\eta=[i(1)]$. Then $\bar D(\eta)\ne0$ and
$\bar D(\bar D(\eta))=0$. The intermediate value is the genuine nonzero
class $[i(2)]$, not an assumed quotient output or an invertible coefficient change.

Source: derived here.
-/
theorem diagonal_quotient_nonzero_then_zero :
    (LinearMap.ker r).mapQ (LinearMap.ker r) D.mulVecLin diagonal_kernel_preserving
        ((LinearMap.ker r).mkQ (i 1)) ≠ 0 ∧
      (LinearMap.ker r).mapQ (LinearMap.ker r) D.mulVecLin diagonal_kernel_preserving
        ((LinearMap.ker r).mapQ (LinearMap.ker r) D.mulVecLin diagonal_kernel_preserving
          ((LinearMap.ker r).mkQ (i 1))) = 0 := by
  rw [diagonal_quotient_unit]
  exact ⟨coefficient_two_quotient_class_nonzero, diagonal_quotient_two⟩

end RetractOperatorZModFourMatrixTests
