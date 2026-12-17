/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateRestartTargetCube
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetSuccessiveRestarts
public import MathlibExtTest.Homology.SpectralSequenceCoordinateTranslationModSixTests
public import MathlibExtTest.Homology.NativeInfinityTargetInterchangeModSixTests

/-!
# **Shifted and restarted coefficient squares on the integral residue model**

The existing \(\mathbb Z/6\mathbb Z\) sequence is translated to an arbitrary
integer pole and restarted at any finite page. Its original source map and
the coefficient-two transformation retain the same infinity readout and
commute in both orders. The original residue classes of one and three detect
the nonzero map and its nontrivial kernel.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.CoordinateRestartTargetModSix

open CoordinateTranslationModSix
open NativeInfinityExactForgetModSix
open NativeInfinityTargetCoherenceModSix

local instance : coefficientForget.Additive where
  map_add {X Y} {f g} := rfl

/-- **Original translated sequence restricted to the actual later starting page**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
S_{N,t}=R_N(T_tE),\qquad S_{N,t}\text{ starts at }2+N.
\]

Source: derived here.
-/
def sourceSequence (N : ℕ) (t : ℤ × ℤ) :
    SpectralSequence CoordinateTranslationModSix.C
      (fun r => ComplexShape.up' (r, 1 - r)) (2 + (N : ℤ)) :=
  (shiftedSequence t).restrictStart (by omega)

/-- **Original multiplication-by-two source morphism after translation and restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
u_{N,t}=R_N(T_tu):S_{N,t}\longrightarrow S_{N,t}.
\]

Source: derived here.
-/
def sourceTwoMap (N : ℕ) (t : ℤ × ℤ) : sourceSequence N t ⟶ sourceSequence N t :=
  restrictStartMap (shiftedTwoMap t) (by omega)

/-- **Source infinity readout uses the original restart and shifted readout isomorphisms**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
s_{N,t}=\rho_{T_tE,t,N}^{-1};d_t:(S_{N,t})_\infty^t\overset{\sim}{\longrightarrow}\mathbf
Z/6\mathbf Z.
\]

Source: derived here.
-/
def sourceReadout (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityPage (sourceSequence N t) t ≅ CoordinateTranslationModSix.coefficient :=
  (nativeInfinityRestrictStartIso (shiftedSequence t) t N).symm ≪≫ shiftedInfinityReadout t

/-- **Actual exact-forgetful target of the shifted and restarted sequence**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
\widehat S_{N,t}=U_*S_{N,t}.
\]

Source: derived here.
-/
def targetSequence (N : ℕ) (t : ℤ × ℤ) :
    SpectralSequence AddCommGrpCat.{0} (fun r => ComplexShape.up' (r, 1 - r))
      (2 + (N : ℤ)) :=
  coefficientForget.mapSpectralSequence (sourceSequence N t)

/-- **Mapped original source morphism on the actual target sequence**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
\widehat u_{N,t}=U_*u_{N,t}:\widehat S_{N,t}\longrightarrow\widehat S_{N,t}.
\]

Source: derived here.
-/
def targetSourceTwoMap (N : ℕ) (t : ℤ × ℤ) : targetSequence N t ⟶ targetSequence N t :=
  coefficientForget.mapSpectralSequenceMap (sourceTwoMap N t)

/-- **Coefficient-two transformation on the same actual target sequence**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
\widehat v_{N,t}=(\tau_2)_*(S_{N,t}):\widehat S_{N,t}\longrightarrow\widehat S_{N,t}.
\]

Source: derived here.
-/
def targetCoefficientTwoMap (N : ℕ) (t : ℤ × ℤ) :
    targetSequence N t ⟶ targetSequence N t :=
  Functor.mapSpectralSequenceNatTrans coefficientTwo (sourceSequence N t)

/-- **Target infinity readout uses the canonical exact-target comparison and source readout**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
d_{N,t}=\alpha_{U,S_{N,t},t}^{-1};U(s_{N,t}):(\widehat
S_{N,t})_\infty^t\overset{\sim}{\longrightarrow}U(\mathbf Z/6\mathbf Z).
\]

Source: derived here.
-/
def targetReadout (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityPage (targetSequence N t) t ≅
      coefficientForget.obj CoordinateTranslationModSix.coefficient :=
  (nativeTargetInfinityIso coefficientForget (sourceSequence N t) t).symm ≪≫
    coefficientForget.mapIso (sourceReadout N t)

/-- **Original source map retains its scalar-two readout at every shifted finite restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(u_{N,t})_\infty^t;s_{N,t}=s_{N,t};[2].
\]

Source: derived here.
-/
@[reassoc]
theorem sourceTwoMap_readout (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (sourceTwoMap N t) t ≫ (sourceReadout N t).hom =
      (sourceReadout N t).hom ≫ NativeInfinityModSix.scalarTwo := by
  simp only [sourceTwoMap, sourceReadout, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [nativeInfinityRestrictStartIso_inv_naturality_assoc, shiftedInfinityTwoMap_readout]

/-- **Actual mapped source and coefficient maps agree on every full page**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
\widehat u_{N,t}=\widehat v_{N,t}.
\]

Source: derived here.
-/
theorem targetSourceTwoMap_eq_coefficient (N : ℕ) (t : ℤ × ℤ) :
    targetSourceTwoMap N t = targetCoefficientTwoMap N t := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro p
  change coefficientForget.map
      ((2 : ℤ) • 𝟙 ((CoordinateTranslationModSix.originalPage r).X (p - t))) =
    (2 : ℤ) • 𝟙 (coefficientForget.obj
      ((CoordinateTranslationModSix.originalPage r).X (p - t)))
  rw [coefficientForget.map_zsmul, coefficientForget.map_id]

/-- **Exact target transport retains the original scalar-two readout**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\widehat u_{N,t})_\infty^t;d_{N,t}=d_{N,t};U([2]).
\]

Source: derived here.
-/
@[reassoc]
theorem targetSourceTwoMap_readout (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (targetSourceTwoMap N t) t ≫ (targetReadout N t).hom =
      (targetReadout N t).hom ≫ coefficientForget.map NativeInfinityModSix.scalarTwo := by
  simp only [targetSourceTwoMap, targetReadout, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [nativeTargetInfinityIso_inv_naturality_assoc, ← coefficientForget.map_comp,
    sourceTwoMap_readout, coefficientForget.map_comp]

/-- **Orders of the source and coefficient transformation commute after shift and restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Composition \(a;b\) means first \(a\), then \(b\).

\[
(\widehat u_{N,t})_\infty^t;(\widehat v_{N,t})_\infty^t=(\widehat v_{N,t})_\infty^t;(\widehat
u_{N,t})_\infty^t.
\]

Source: derived here.
-/
theorem shifted_restarted_source_coefficient_square (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (targetSourceTwoMap N t) t ≫
        nativeInfinityMap (targetCoefficientTwoMap N t) t =
      nativeInfinityMap (targetCoefficientTwoMap N t) t ≫
        nativeInfinityMap (targetSourceTwoMap N t) t :=
  nativeInfinityCoefficient_interchange coefficientTwo (sourceTwoMap N t) t

/-- **Complete square retains its twice-composed original scalar-two readout**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\widehat u_{N,t})_\infty^t;(\widehat v_{N,t})_\infty^t;d_{N,t}=d_{N,t};U([2]);U([2]).
\]

Source: derived here.
-/
@[reassoc]
theorem shifted_restarted_square_readout (N : ℕ) (t : ℤ × ℤ) :
    (nativeInfinityMap (targetSourceTwoMap N t) t ≫
        nativeInfinityMap (targetCoefficientTwoMap N t) t) ≫ (targetReadout N t).hom =
      (targetReadout N t).hom ≫ coefficientForget.map NativeInfinityModSix.scalarTwo ≫
        coefficientForget.map NativeInfinityModSix.scalarTwo := by
  rw [← targetSourceTwoMap_eq_coefficient, Category.assoc, targetSourceTwoMap_readout,
    ← Category.assoc, targetSourceTwoMap_readout]
  simp only [Category.assoc]

/-- **Actual shifted and restarted target source map is nonzero**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\widehat u_{N,t})_\infty^t\ne0.
\]

Source: derived here.
-/
theorem targetSourceTwoMap_ne_zero (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (targetSourceTwoMap N t) t ≠ 0 := by
  intro h
  have hs : coefficientForget.map NativeInfinityModSix.scalarTwo = 0 := by
    apply (cancel_epi (targetReadout N t).hom).1
    have hp := targetSourceTwoMap_readout N t
    rw [h, zero_comp] at hp
    simpa only [comp_zero] using hp.symm
  have h₁ := congrArg
    (fun f : coefficientForget.obj CoordinateTranslationModSix.coefficient ⟶
      coefficientForget.obj CoordinateTranslationModSix.coefficient => f.hom (1 : ZMod 6)) hs
  change (2 : ℤ) • (1 : ZMod 6) = 0 at h₁
  norm_num at h₁

/-- **Original nontrivial residue class three in the actual target infinity object**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
c_{3,N,t}=d_{N,t}^{-1}(3)\in(\widehat S_{N,t})_\infty^t.
\]

Source: derived here.
-/
def targetClassThree (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityPage (targetSequence N t) t :=
  (targetReadout N t).inv.hom (3 : ZMod 6)

/-- **Actual class retains its original residue-three readout**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
d_{N,t}(c_{3,N,t})=3\in\mathbf Z/6\mathbf Z.
\]

Source: derived here.
-/
theorem targetClassThree_readout (N : ℕ) (t : ℤ × ℤ) :
    (targetReadout N t).hom.hom (targetClassThree N t) = (3 : ZMod 6) := by
  change ((targetReadout N t).inv ≫ (targetReadout N t).hom).hom (3 : ZMod 6) = _
  rw [Iso.inv_hom_id]
  rfl

/-- **Residue-three class is nonzero in the actual shifted and restarted target**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
c_{3,N,t}\ne0.
\]

Source: derived here.
-/
theorem targetClassThree_ne_zero (N : ℕ) (t : ℤ × ℤ) : targetClassThree N t ≠ 0 := by
  intro h
  have hp := targetClassThree_readout N t
  rw [h, map_zero] at hp
  norm_num at hp

/-- **Original source map kills the actual nonzero residue-three class**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\widehat u_{N,t})_\infty^t(c_{3,N,t})=0.
\]

Source: derived here.
-/
theorem targetClassThree_killed (N : ℕ) (t : ℤ × ℤ) :
    (nativeInfinityMap (targetSourceTwoMap N t) t).hom (targetClassThree N t) = 0 := by
  apply (AddCommGrpCat.mono_iff_injective (targetReadout N t).hom).1 inferInstance
  have hp := congrArg
    (fun f => f.hom (targetClassThree N t)) (targetSourceTwoMap_readout N t)
  change (targetReadout N t).hom.hom
      ((nativeInfinityMap (targetSourceTwoMap N t) t).hom (targetClassThree N t)) =
    (2 : ℤ) • (targetReadout N t).hom.hom (targetClassThree N t) at hp
  rw [targetClassThree_readout] at hp
  simpa only [map_zero] using hp.trans (by norm_num : (2 : ℤ) • (3 : ZMod 6) = 0)

/-- **Original target infinity readout before any restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
d_0:(U_*E)_\infty^0\overset{\sim}{\longrightarrow}U(\mathbf Z/6\mathbf Z).
\]

Source: derived here.
-/
def originalTargetReadout :
    nativeInfinityPage (coefficientForget.mapSpectralSequence
      CoordinateTranslationModSix.originalSequence) (0 : ℤ × ℤ) ≅
      coefficientForget.obj CoordinateTranslationModSix.coefficient :=
  (nativeTargetInfinityIso coefficientForget CoordinateTranslationModSix.originalSequence 0).symm ≪≫
    coefficientForget.mapIso CoordinateTranslationModSix.originalInfinityReadout

/-- **Coefficient two retains the original integral residue readout on the two-index sequence**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\tau_2)_\infty(E,0);d_0=d_0;\tau_2(\mathbf Z/6\mathbf Z).
\]

Source: derived here.
-/
theorem originalTargetCoefficient_readout :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo
        CoordinateTranslationModSix.originalSequence) (0 : ℤ × ℤ) ≫
      originalTargetReadout.hom =
      originalTargetReadout.hom ≫ coefficientTwo.app CoordinateTranslationModSix.coefficient := by
  simpa only [originalTargetReadout, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using
    nativeTargetInfinityIso_coefficient_readout coefficientTwo
      CoordinateTranslationModSix.originalSequence 0
      CoordinateTranslationModSix.originalInfinityReadout.hom

/-- **Coefficient map used in the full three-direction cube is genuinely nonzero**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. Composition
\(a;b\) means first \(a\), then \(b\).

\[
(\tau_2)_\infty(E,0)\ne0.
\]

Source: derived here.
-/
theorem originalTargetCoefficient_ne_zero :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo
      CoordinateTranslationModSix.originalSequence) (0 : ℤ × ℤ) ≠ 0 := by
  intro h
  have hs : coefficientTwo.app CoordinateTranslationModSix.coefficient = 0 := by
    apply (cancel_epi originalTargetReadout.hom).1
    have hp := originalTargetCoefficient_readout
    rw [h, zero_comp] at hp
    simpa only [comp_zero] using hp.symm
  have h₁ := congrArg
    (fun f : coefficientForget.obj CoordinateTranslationModSix.coefficient ⟶
      coefficientForget.obj CoordinateTranslationModSix.coefficient => f.hom (1 : ZMod 6)) hs
  change (2 : ℤ) • (1 : ZMod 6) = 0 at h₁
  norm_num at h₁

/-- **Restart the shifted source, then apply the coefficient and coordinate-target maps**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. The maps
\(a_{N,t},b_{N,t}\) have source \(U((T_tE)_\infty^t)\) and target \((R_NU_*E)_\infty^0\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
a_{N,t} = U(\rho_{T_tE,t,N}); \alpha_{U,S_{N,t},t}; (\tau_2)_\infty(S_{N,t},t);
(\Psi_{U,R_NE,t})_\infty^t; \xi_{U_*R_NE,t,t}.
\]

Source: derived here.
-/
def cubeSourceFirst (N : ℕ) (t : ℤ × ℤ) :
    coefficientForget.obj (nativeInfinityPage (shiftedSequence t) t) ⟶
      nativeInfinityPage
        ((coefficientForget.mapSpectralSequence
          CoordinateTranslationModSix.originalSequence).restrictStart
            (r₁ := 2 + (N : ℤ)) (by omega)) (t - t) :=
  coefficientForget.map (nativeInfinityRestrictStartIso (shiftedSequence t) t N).hom ≫
    (nativeTargetInfinityIso coefficientForget (sourceSequence N t) t).hom ≫
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo
        (sourceSequence N t)) t ≫
      nativeInfinityMap (nativeTargetCoordinateIso coefficientForget
        (CoordinateTranslationModSix.originalSequence.restrictStart
          (r₁ := 2 + (N : ℤ)) (by omega)) t).hom t ≫
      (coordinateTranslateInfinityIso
        (coefficientForget.mapSpectralSequence
          (CoordinateTranslationModSix.originalSequence.restrictStart
            (r₁ := 2 + (N : ℤ)) (by omega))) t t).hom

/-- **Compare the coordinate, then apply coefficient two and the actual mapped restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. The maps
\(a_{N,t},b_{N,t}\) have source \(U((T_tE)_\infty^t)\) and target \((R_NU_*E)_\infty^0\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
b_{N,t}=U(\xi_{E,t,t});\alpha_{U,E,0};(\tau_2)_\infty(E,0);\rho_{U_*E,0,N}.
\]

Source: derived here.
-/
def cubeTargetFirst (N : ℕ) (t : ℤ × ℤ) :
    coefficientForget.obj (nativeInfinityPage (shiftedSequence t) t) ⟶
      nativeInfinityPage
        ((coefficientForget.mapSpectralSequence
          CoordinateTranslationModSix.originalSequence).restrictStart
            (r₁ := 2 + (N : ℤ)) (by omega)) (t - t) :=
  coefficientForget.map
      (coordinateTranslateInfinityIso CoordinateTranslationModSix.originalSequence t t).hom ≫
    (nativeTargetInfinityIso coefficientForget
      CoordinateTranslationModSix.originalSequence (t - t)).hom ≫
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo
        CoordinateTranslationModSix.originalSequence) (t - t) ≫
      (nativeInfinityRestrictStartIso
        (coefficientForget.mapSpectralSequence CoordinateTranslationModSix.originalSequence)
          (t - t) N).hom

/-- **Actual coefficient-two three-direction source-target cube commutes at every pole**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. The maps
\(a_{N,t},b_{N,t}\) have source \(U((T_tE)_\infty^t)\) and target \((R_NU_*E)_\infty^0\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
a_{N,t}=b_{N,t}.
\]

Source: derived here.
-/
theorem cubeSourceFirst_eq_targetFirst (N : ℕ) (t : ℤ × ℤ) :
    cubeSourceFirst N t = cubeTargetFirst N t :=
  nativeCoordinateRestartTargetCube coefficientTwo CoordinateTranslationModSix.originalSequence
    t t N

/-- **Actual cube map is nonzero after every coordinate shift and finite restart**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. The maps
\(a_{N,t},b_{N,t}\) have source \(U((T_tE)_\infty^t)\) and target \((R_NU_*E)_\infty^0\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
b_{N,t}\ne0.
\]

Source: derived here.
-/
theorem cubeTargetFirst_ne_zero (N : ℕ) (t : ℤ × ℤ) : cubeTargetFirst N t ≠ 0 := by
  intro h
  let e := coefficientForget.mapIso
    (coordinateTranslateInfinityIso CoordinateTranslationModSix.originalSequence t t) ≪≫
      nativeTargetInfinityIso coefficientForget CoordinateTranslationModSix.originalSequence (t - t)
  have hs : nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo
      CoordinateTranslationModSix.originalSequence) (t - t) = 0 := by
    apply (cancel_epi e.hom).1
    apply (cancel_mono (nativeInfinityRestrictStartIso
      (coefficientForget.mapSpectralSequence CoordinateTranslationModSix.originalSequence)
        (t - t) N).hom).1
    simpa only [e, cubeTargetFirst, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_zero, zero_comp] using h
  apply originalTargetCoefficient_ne_zero
  simpa only [sub_self] using hs

/-- **Other order has the same genuine nonzero infinity map**

Let \(C=\mathrm{Mod}_{\mathbf Z}\), \(A=\mathbf Z/6\mathbf Z\), and let \(E\) be the existing
single-pole sequence starting at page \(2\). Write \(u=[2]:E\to E\), and let
\(U:C\to\mathrm{Ab}\) be the forgetful functor with the natural coefficient map \(\tau_2\)
given by multiplication by two. Take \(N\in\mathbf N\) and \(t\in\mathbf Z^2\). Here \(R_N\)
restarts at \(2+N\), \(T_t\) translates a degree \(p\) to \(p-t\), \(S_{N,t}=R_NT_tE\),
\(\widehat S_{N,t}=U_*S_{N,t}\), and \(\widehat u_{N,t},\widehat v_{N,t}\) are its source and
coefficient maps. Write \(s_{N,t}\) and \(d_{N,t}\) for the source and target isomorphisms to
\(A\), and \(d_t\) for the translated source readout. The maps \(\rho,\xi,\alpha,\Psi\) are
the canonical restart, translation, target and whole-page interchange comparisons. The maps
\(a_{N,t},b_{N,t}\) have source \(U((T_tE)_\infty^t)\) and target \((R_NU_*E)_\infty^0\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
a_{N,t}\ne0.
\]

Source: derived here.
-/
theorem cubeSourceFirst_ne_zero (N : ℕ) (t : ℤ × ℤ) : cubeSourceFirst N t ≠ 0 := by
  rw [cubeSourceFirst_eq_targetFirst]
  exact cubeTargetFirst_ne_zero N t

example (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (targetSourceTwoMap N t) t ≠ 0 := targetSourceTwoMap_ne_zero N t

example (N : ℕ) (t : ℤ × ℤ) : targetClassThree N t ≠ 0 := targetClassThree_ne_zero N t

example (N : ℕ) (t : ℤ × ℤ) :
    (nativeInfinityMap (targetSourceTwoMap N t) t).hom (targetClassThree N t) = 0 :=
  targetClassThree_killed N t

example (N : ℕ) (t : ℤ × ℤ) :
    nativeInfinityMap (targetSourceTwoMap N t) t ≫
        nativeInfinityMap (targetCoefficientTwoMap N t) t =
      nativeInfinityMap (targetCoefficientTwoMap N t) t ≫
        nativeInfinityMap (targetSourceTwoMap N t) t :=
  shifted_restarted_source_coefficient_square N t

example (N : ℕ) (t : ℤ × ℤ) : cubeSourceFirst N t = cubeTargetFirst N t :=
  cubeSourceFirst_eq_targetFirst N t

example (N : ℕ) (t : ℤ × ℤ) : cubeSourceFirst N t ≠ 0 := cubeSourceFirst_ne_zero N t

end CategoryTheory.SpectralSequence.CoordinateRestartTargetModSix
