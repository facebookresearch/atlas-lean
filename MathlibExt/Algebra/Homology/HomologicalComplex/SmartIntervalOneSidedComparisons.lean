/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalLocalComparisons
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalStrictSupport

/-!
# A strict endpoint removes one exactness side of the interval comparison

An actual strict upper term bound makes the outgoing differential at that cut
zero, including after the lower cut. An actual strict lower term bound makes the
original incoming differential zero. Every additive functor preserves the kernel
or cokernel of a zero morphism. Thus the interval comparison needs only right
exactness for a strictly upper-bounded source, or only left exactness for a
strictly lower-bounded source. The remaining local diagram can also be specified
individually; no converse or two-sided exactness claim is made.

Source: actual strict interval support, native preservation of the kernel/cokernel
of zero, and the comparison earned from the two literal local diagrams.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Strict upper support kills the actual outgoing interval differential.**
For `K : CochainComplex C ℤ` in the abelian category `C`, assume `K.X i = 0`
for `b < i`. For every lower cut `a`, its outgoing differential at `b` is zero:
\[
 d^b_{\tau_{\ge a}K}: (\tau_{\ge a}K)^b\longrightarrow
   (\tau_{\ge a}K)^{b+1}=0.
\]

Source: derived here from actual term support and the native next-index equality. -/
lemma smartInterval_outgoing_eq_zero (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyLE b] : ((K.truncGE a).sc b).g = 0 := by
  have hn : (ComplexShape.up ℤ).next b = b + 1 :=
    ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl)
  change (K.truncGE a).d b ((ComplexShape.up ℤ).next b) = 0
  rw [hn]
  exact ((K.truncGE a).isZero_of_isStrictlyLE b (b + 1) (by lia)).eq_zero_of_tgt _

/-- **Strict lower support kills the original incoming differential.**
For `K : CochainComplex C ℤ` in the abelian category `C`, assume its actual
terms vanish for `i < a`. The differential entering degree `a` is then zero:
\[
 d^{a-1}_K:K^{a-1}=0\longrightarrow K^a.
\]

Source: derived here from strict term support and the native previous-index equality. -/
lemma smartInterval_incoming_eq_zero (K : CochainComplex C ℤ) (a : ℤ)
    [K.IsStrictlyGE a] : (K.sc a).f = 0 := by
  have hp : (ComplexShape.up ℤ).prev a = a - 1 :=
    ComplexShape.prev_eq' _
      (show (ComplexShape.up ℤ).Rel (a - 1) a from by change a - 1 + 1 = a; lia)
  change K.d ((ComplexShape.up ℤ).prev a) a = 0
  rw [hp]
  exact (K.isZero_of_isStrictlyGE a (a - 1) (by lia)).eq_zero_of_src _

/-- **A strict upper bound earns the interval kernel preservation.**
For additive `F : C ⥤ D` between abelian categories, integer cochain `K`,
cuts `a,b`, and actual strict upper bound `b` on `K`, the outgoing zero map gives
\[
 F\text{ preserves }\ker(d^b_{\tau_{\ge a}K}).
\]

Source: native preservation of a zero-map kernel and the actual outgoing-zero proof. -/
lemma smartInterval_preservesKernel_of_strictlyLE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyLE b] :
    PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F :=
  preservesKernel_zero' F _ (smartInterval_outgoing_eq_zero K a b)

/-- **A strict lower bound earns the original cokernel preservation.**
For additive `F : C ⥤ D` between abelian categories, integer cochain `K`,
and actual strict lower term bound `a`, its incoming zero map gives
\[
 F\text{ preserves }\operatorname{coker}(d^{a-1}_K).
\]

Source: native preservation of a zero-map cokernel and the actual incoming-zero proof. -/
lemma smartInterval_preservesCokernel_of_strictlyGE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a : ℤ) [K.IsStrictlyGE a] :
    PreservesColimit (parallelPair (K.sc a).f 0) F :=
  preservesCokernel_zero' F _ (smartInterval_incoming_eq_zero K a)

/-- **A strict upper bound leaves only the original incoming cokernel condition.**
For additive `F : C ⥤ D`, abelian `C,D`, integer complex `K` strictly upper
bounded by `b`, and lower cut `a`, assume preservation only of `coker(d_K^{a-1})`.
The actual upper-after-lower coefficient comparison is an isomorphism:
\[
 F(\tau_{\le b}\tau_{\ge a}K)\simeq\tau_{\le b}\tau_{\ge a}(FK).
\]

Source: derived here from the earned zero-map kernel and the original local cokernel. -/
noncomputable def smartIntervalIsoOfStrictlyLE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyLE b]
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b) ≅
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b := by
  letI := smartInterval_preservesKernel_of_strictlyLE K F a b
  exact smartIntervalCoefficientIso K F a b

/-- **A strict lower bound leaves only the outgoing interval kernel condition.**
For additive `F : C ⥤ D`, abelian `C,D`, integer complex `K` strictly lower
bounded by `a`, and upper cut `b`, assume preservation only of the outgoing
kernel at `b` of `K.truncGE a`. Then the actual two-cut comparison gives
\[
 F(\tau_{\le b}\tau_{\ge a}K)\simeq\tau_{\le b}\tau_{\ge a}(FK).
\]

Source: derived here from the original local kernel and the earned incoming-zero cokernel. -/
noncomputable def smartIntervalIsoOfStrictlyGE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyGE a]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b) ≅
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b := by
  letI := smartInterval_preservesCokernel_of_strictlyGE K F a
  exact smartIntervalCoefficientIso K F a b

/-- **The upper-supported comparison retains the actual cospan equation.**
For additive `F : C ⥤ D`, abelian categories, integer `K,a,b`, assume strict
upper support at `b` and the original local incoming cokernel preservation. The
one-sided comparison has exactly the same two actual native legs:
\[
 w^{\le b}_{F,K}\,r_{F,K}=\ell_{F,K}.
\]

Source: the characteristic equation of the locally earned comparison. -/
@[reassoc] lemma smartIntervalIsoOfStrictlyLE_hom_comp_right (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyLE b]
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    (smartIntervalIsoOfStrictlyLE K F a b).hom ≫ smartIntervalRightLeg K F a b =
      smartIntervalLeftLeg K F a b := by
  letI := smartInterval_preservesKernel_of_strictlyLE K F a b
  exact smartIntervalCoefficientIso_hom_comp_right K F a b

/-- **The lower-supported comparison retains the actual cospan equation.**
For additive `F : C ⥤ D`, abelian categories, integer `K,a,b`, assume strict
lower support at `a` and the local outgoing kernel preservation at `b` of the
actual lower-cut complex. The comparison satisfies
\[
 w^{\ge a}_{F,K}\,r_{F,K}=\ell_{F,K}.
\]

Source: the characteristic equation of the locally earned comparison. -/
@[reassoc] lemma smartIntervalIsoOfStrictlyGE_hom_comp_right (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyGE a]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F] :
    (smartIntervalIsoOfStrictlyGE K F a b).hom ≫ smartIntervalRightLeg K F a b =
      smartIntervalLeftLeg K F a b := by
  letI := smartInterval_preservesCokernel_of_strictlyGE K F a
  exact smartIntervalCoefficientIso_hom_comp_right K F a b

/-- **One-sided source naturality for an upper-supported interval.**
For `φ : K ⟶ L`, additive `F : C ⥤ D`, abelian categories and cuts `a,b`,
assume both complexes are strictly upper supported at `b` and `F` preserves
their actual incoming cokernels at `a`. Writing `Uφ = τ≤b τ≥a φ`, one has
\[
 F(U\varphi)\,w^{\le b}_{F,L}=w^{\le b}_{F,K}\,U(F\varphi).
\]

Source: derived here from local interval naturality and both earned zero kernels. -/
lemma smartIntervalIsoOfStrictlyLE_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyLE b] [L.IsStrictlyLE b]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesColimit (parallelPair (L.sc a).f 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b) ≫
        (smartIntervalIsoOfStrictlyLE L F a b).hom =
      (smartIntervalIsoOfStrictlyLE K F a b).hom ≫
        truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b := by
  letI := smartInterval_preservesKernel_of_strictlyLE K F a b
  letI := smartInterval_preservesKernel_of_strictlyLE L F a b
  exact smartIntervalCoefficientIso_naturality φ F a b

/-- **One-sided source naturality for a lower-supported interval.**
For `φ : K ⟶ L`, additive `F : C ⥤ D`, abelian categories and cuts `a,b`,
assume both complexes strictly lower supported at `a` and preservation of their
actual outgoing lower-cut kernels at `b`. The original source map satisfies
\[
 F(U\varphi)\,w^{\ge a}_{F,L}=w^{\ge a}_{F,K}\,U(F\varphi).
\]

Source: derived here from local interval naturality and both earned zero cokernels. -/
lemma smartIntervalIsoOfStrictlyGE_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE a]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesLimit (parallelPair ((L.truncGE a).sc b).g 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b) ≫
        (smartIntervalIsoOfStrictlyGE L F a b).hom =
      (smartIntervalIsoOfStrictlyGE K F a b).hom ≫
        truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b := by
  letI := smartInterval_preservesCokernel_of_strictlyGE K F a
  letI := smartInterval_preservesCokernel_of_strictlyGE L F a
  exact smartIntervalCoefficientIso_naturality φ F a b

end CochainComplex
