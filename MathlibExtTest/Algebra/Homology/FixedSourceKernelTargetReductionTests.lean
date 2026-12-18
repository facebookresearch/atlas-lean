/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractCokernelTargetNaturality
public import MathlibExtTest.Algebra.Homology.NonflatKernelBlockMatrixTests

/-!
# Fixed integral sources and an actual nonflat matrix target reduction

Keep the original source retract on \(R=M_2(\mathbb Z)\) and \(R\times R\).
The actual target morphism is matrix reduction \(R\to S=M_2(\mathbb Z/4)\).
The original opposite source coefficients and source retract are fixed.

A nonzero original kernel map has nonzero target reduction, but its nonzero
multiple by four reduces to zero. The actual coefficient-linear kernel target
map is therefore noninjective. The original weighted source comparison has
a nonzero full kernel at this new target, whose actual kernel coordinates
retain a zero smaller and nonzero source-kernel component.

The native tensor of the original injective matrix multiplication by four
also kills the published nonzero matrix tensor witness.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel
open NonflatSourceRetractCoefficients NonflatKernelBlockMatrix

namespace MathlibExtTest.FixedSourceKernelTargetReduction

/-- **The actual nonzero integral off-diagonal coefficient is the original matrix unit.**
Use \(E_{12}\in M_2(\mathbb Z)\) with entry one in the upper-right coordinate.

Source: derived here.
-/
def integerE12 : R := !![0, 1; 0, 0]

/-- **The original integral source kernel has an actual second-coordinate map.**
Project \((x,y)\) to \(y\), then apply the original integral matrix multiplication
by \(E_{12}\). Its first-coordinate source restriction is zero.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The declared element is \(b \in D_R\), with original underlying \( \mathbb Z\)-linear map \(
\underline b(x,y)=yE_{12}:R \times R \to R\).

Source: derived here.
-/
def beforeKernel :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    (restrictSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)).ker := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  refine ⟨ModuleCat.ofHom ((rightZ (R := R) integerE12).comp (LinearMap.snd ℤ R R)), ?_⟩
  change (pairRetract R).i ≫
    ModuleCat.ofHom ((rightZ (R := R) integerE12).comp (LinearMap.snd ℤ R R)) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change rightZ (R := R) integerE12 0 = 0
  exact map_zero _

/-- **The original integral kernel map reads the actual off-diagonal matrix unit.**
At the source vector \((0,1)\), its value is the original \(E_{12}\).

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The exact original coordinate is \( \underline b(0,1_R)=E_{12} \in R\).

Source: derived here.
-/
theorem beforeKernel_coordinate :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    beforeKernel.val.hom (0, (1 : R)) = integerE12 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  change rightZ (R := R) integerE12 1 = integerE12
  simp only [rightZ, one_mul, mul_one]

/-- **The actual original kernel multiple by four is nonzero integrally.**
Its original \((0,1)\) reader is multiplication by four of \(E_{12}\).
The published integral matrix multiplication map is injective.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The literal nonzero assertion is \(4b \ne0\) in the original \( \Lambda^{
\mathrm{op}}\)-module \(D_R\).

Source: derived here.
-/
theorem four_beforeKernel_ne_zero :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    (4 : ℤ) • beforeKernel ≠ 0 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  let ev : (restrictSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R)
      (diagonalRing R)).ker →+ R :=
    { toFun := fun x => x.val.hom (0, (1 : R))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  intro h
  have hz := congrArg ev h
  rw [map_zsmul, map_zero] at hz
  change (4 : ℤ) • beforeKernel.val.hom (0, (1 : R)) = 0 at hz
  rw [beforeKernel_coordinate] at hz
  have h₀ : integerE12 = 0 := matrixFour_injective
    (hz.trans (map_zero matrixFour).symm)
  exact (by decide : integerE12 ≠ 0) h₀

/-- **The actual target morphism is native integral matrix reduction.**
Use the original integer-linear reduction \(M_2(\mathbb Z)\to M_2(\mathbb Z/4)\).

Source: derived here.
-/
def reductionHom : ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ S :=
  ModuleCat.ofHom reduction.toIntLinearMap

/-- **The new target kernel is the original coefficient-linear image of the fixed source map.**
Apply the actual kernel target map to the same integral source retract,
original source coefficient ring and original kernel element.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The declared element is exactly \(c=J_gb \in D_S\), formed with the same original source
retract and diagonal coefficients.

Source: derived here.
-/
def afterKernel :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    (restrictSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)).ker := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  exact sourceRestrictionKernelTargetMap (pairRetract R) (diagonalRing R)
    reductionHom beforeKernel

/-- **The same original source vector reads a nonzero reduced matrix unit.**
The actual target reduction sends the original \(E_{12}\) to its mod-four matrix unit.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The exact reduced coordinate is \( \underline c(0,1_R)= \overline E_{12} \in S\).

Source: derived here.
-/
theorem afterKernel_coordinate :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    afterKernel.val.hom (0, (1 : R)) = SourceRetractMatrixClasses.E12 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  change reduction (beforeKernel.val.hom (0, (1 : R))) = SourceRetractMatrixClasses.E12
  rw [beforeKernel_coordinate]
  decide

/-- **The actual target kernel element is nonzero while the original source is fixed.**
Its original \((0,1)\) coordinate is the nonzero reduced \(E_{12}\).

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The literal nonzero assertion is \(c \ne0\) in the actual fixed-source restriction kernel
\(D_S\).

Source: derived here.
-/
theorem afterKernel_ne_zero :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    afterKernel ≠ 0 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  intro h
  have hx := congrArg (fun x => x.val.hom (0, (1 : R))) h
  rw [afterKernel_coordinate] at hx
  exact (by decide : SourceRetractMatrixClasses.E12 ≠ 0) hx

private theorem target_four_zero (x : S) : (4 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul, show ((4 : ℤ) : S) = 0 by decide, zero_mul]

private theorem target_four_hom_zero (f : ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ S) :
    (4 : ℤ) • f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let ev : (ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ S) →+ S :=
    { toFun := fun g => g.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev ((4 : ℤ) • f) = 0
  rw [map_zsmul]
  exact target_four_zero (ev f)

/-- **The actual coefficient-linear kernel target map is noninjective.**
It kills the nonzero original kernel multiple by four: its actual new target
values have characteristic four. The source and source coefficients are fixed.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

The literal assertion is that \(J_g:D_R \to_{ \Lambda^{ \mathrm{op}}}D_S\) is not injective,
witnessed by \(4b \ne0\) and \(J_g(4b)=0\).

Source: derived here.
-/
theorem kernel_target_map_not_injective :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    ¬ Function.Injective
      (sourceRestrictionKernelTargetMap (pairRetract R) (diagonalRing R) reductionHom) := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  intro hi
  apply four_beforeKernel_ne_zero
  apply hi
  rw [map_zsmul, map_zero]
  apply Subtype.ext
  exact target_four_hom_zero afterKernel.val

/-- **The actual weighted source kernel block is zero at the new matrix target.**
The source remains the original integral pair. Its actual source projector
formula gives multiplication by four on the source kernel; target values
are killed by four, so the entire original kernel block is zero.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

For the same fixed source, let \(w(x,y)=(x,4y)\), \(h=(1_R,w)\), \(V_T=w^*:H_T \to H_T\),
\(U_T=1_{M_T}\), and \( \kappa_T=V_T|_{D_T}\).

The literal linear-map equality is \( \kappa_S=0:D_S \to_{ \Lambda^{ \mathrm{op}}}D_S\), for
the actual weighted source arrow \(h\).

Source: derived here.
-/
theorem fixed_source_kernel_comparison_zero :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    sourceKernelComparison (ModuleCat.of ℤ S) (weightedPairArrow R)
      (diagonalRing R) (diagonalRing R) (RingHom.id _)
      (weightedPair_coefficient_square R) = 0 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  exact weightedSourceKernelComparison_eq_zero (Z := ModuleCat.of ℤ S)
    (h := weightedPairArrow R) (ρ' := diagonalRing R) (σ := diagonalRing R)
    (χ := RingHom.id _) (hv := weightedPair_coefficient_square R) (n := 4)
    (hw := weightedPairMap_formula R) target_four_hom_zero

/-- **The actual fixed-source full comparison has a nonzero kernel at the new target.**
Its original target-reduced kernel map is killed by the actual zero kernel
block. This creates the native full comparison kernel element.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

For the same fixed source, let \(w(x,y)=(x,4y)\), \(h=(1_R,w)\), \(V_T=w^*:H_T \to H_T\),
\(U_T=1_{M_T}\), and \( \kappa_T=V_T|_{D_T}\).

The declared full kernel element is \( \ell_S=( \underline c,V_S \underline c=0) \in \ker
V_S\), with original underlying map \( \underline c \in H_S\).

Source: derived here.
-/
def fullKernel :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    (largerSourceComparison (weightedPairArrow R) (diagonalRing R) (diagonalRing R)
      (RingHom.id _) (weightedPair_coefficient_square R) (ModuleCat.of ℤ S)).ker := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  refine ⟨afterKernel.val, ?_⟩
  have h := congrArg (fun f => (f afterKernel).val) fixed_source_kernel_comparison_zero
  exact h

/-- **The actual full comparison kernel element remains nonzero.**
Its underlying morphism is the original nonzero target-reduced kernel map.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

For the same fixed source, let \(w(x,y)=(x,4y)\), \(h=(1_R,w)\), \(V_T=w^*:H_T \to H_T\),
\(U_T=1_{M_T}\), and \( \kappa_T=V_T|_{D_T}\).

The literal nonzero assertion is \( \ell_S \ne0\) in the actual full comparison kernel \( \ker
V_S\).

Source: derived here.
-/
theorem fullKernel_ne_zero :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    fullKernel ≠ 0 := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  intro h
  apply afterKernel_ne_zero
  apply Subtype.ext
  exact congrArg Subtype.val h

/-- **The same original matrix injection and kernel target map show the nonflat defect.**
The original matrix multiplication by four is injective. Its actual native
tensor map and the fixed-source coefficient-linear kernel target map are
noninjective, with their original nonzero witnesses retained.

Set \(R=M_2( \mathbb Z)\), \(S=M_2( \mathbb Z/4)\), and \(C= \operatorname{ModuleCat}( \mathbb
Z)\). Keep the original source retract \(r=(i,e):R \hookrightarrow R \times R\),
\(i(x)=(x,0)\), \(e(x,y)=x\). Its diagonal coefficient map is \( \rho: \Lambda \to
\operatorname{Cent}(i \circ e)\), \( \Lambda=R^{ \mathrm{op}} \times R^{ \mathrm{op}}\), with
the original \( \Lambda^{ \mathrm{op}}\)-action.

For \(T=R,S\), write \(H_T= \operatorname{Hom}_{ \mathbb Z}(R \times R,T)\), \(M_T=
\operatorname{Hom}_{ \mathbb Z}(R,T)\), \(R_T(f)=f \circ i\), and \(D_T= \ker R_T\). The
actual target map is matrix reduction \(g:R \to S\); \(J_g:D_R \to D_S\) is its original
kernel target map. Let \(b \in D_R\) be the constructed map \(b(x,y)=yE_{12}\), and \(c=J_gb
\in D_S\).

Let \(F_4:R \to_{ \mathbb Z}R\) be \(x \mapsto4x\), and \(T_4=1_{ \mathbb Z/4} \otimes F_4\)
on \(( \mathbb Z/4) \otimes_{ \mathbb Z}R\). The exact conjunction is: \(F_4\) is injective,
\(T_4\) is not injective, and \(J_g\) is not injective. Its original tensor witness is \(1
\otimes E_{11} \ne0\), killed by \(T_4\).

Source: derived here.
-/
theorem original_matrix_tensor_and_kernel_target_defect :
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
    letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
    Function.Injective matrixFour ∧ ¬ Function.Injective matrixTensorFour ∧
      ¬ Function.Injective
        (sourceRestrictionKernelTargetMap (pairRetract R) (diagonalRing R) reductionHom) := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ S) (diagonalRing R)
  exact ⟨matrixFour_injective, matrixTensorFour_not_injective, kernel_target_map_not_injective⟩

end MathlibExtTest.FixedSourceKernelTargetReduction
