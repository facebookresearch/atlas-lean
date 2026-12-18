/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Actual coefficient retractions transport mapped homology and quasi-isomorphisms

Natural coefficient maps with an actual retraction equation induce native retracts
of mapped complexes and their homology. The original mapped-complex maps are also
retracts in the native arrow category, so native quasi-isomorphism transport applies.
Exactness is obtained from the actual homology retract. No assertion that a functor
preserves homology, exactness or projective objects is supplied as an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (ι : F ⟶ G) (π : G ⟶ F) (h : ι ≫ π = 𝟙 F)

include h

/-- **The actual coefficient inverse equation gives a native mapped-complex retract.**
Fix abelian $C,D$ with independent object/Hom worlds, additive $F,G:C\to D$,
natural $\iota:F\to G$, $\pi:G\to F$ and actual $\iota;\pi=\mathrm{id}_F$.
For integer complex $K$, the native maps $\iota_K,\pi_K$ on mapped complexes
give a $\operatorname{Retract}(F_{\mathrm{HC}}K,G_{\mathrm{HC}}K)$.
The retraction equation is obtained by mapping the actual natural coefficient
equation, without exactness or projectivity hypotheses.

Source: derived here. -/
def coefficientMappedComplexRetract (K : CochainComplex C ℤ) :
    Retract ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((G.mapHomologicalComplex (.up ℤ)).obj K) where
  i := (ι.mapHomologicalComplex (.up ℤ)).app K
  r := (π.mapHomologicalComplex (.up ℤ)).app K
  retract := by
    have hh := congrArg (fun θ : F ⟶ F => (θ.mapHomologicalComplex (.up ℤ)).app K) h
    simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app] using hh

/-- **Native homology maps the actual coefficient retract to a homology retract.**
For abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with $\iota;\pi=\mathrm{id}_F$, integer complex $K$ and
$n\in\mathbb Z$, the native homology functor sends the preceding actual retract
to $\operatorname{Retract}(H^n(FK),H^n(GK))$.
Its maps are the original homology maps of $\iota_K,\pi_K$; no comparison
$F(H^nK)\cong H^n(FK)$ is assumed or constructed.

Source: derived here. -/
def coefficientMappedHomologyRetract (K : CochainComplex C ℤ) (n : ℤ) :
    Retract (((F.mapHomologicalComplex (.up ℤ)).obj K).homology n)
      (((G.mapHomologicalComplex (.up ℤ)).obj K).homology n) :=
  (coefficientMappedComplexRetract F G ι π h K).map
    (HomologicalComplex.homologyFunctor D (.up ℤ) n)

/-- **Zero of actual mapped homology passes to the coefficient retract.**
Fix abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with $\iota;\pi=\mathrm{id}_F$, integer complex $K$ and
$n\in\mathbb Z$. If $H^n(GK)$ is zero, then $H^n(FK)$ is zero.
The identity of the actual native homology retract factors through zero;
neither functor is assumed exact, faithful or full.

Source: derived here. -/
lemma coefficientMappedHomology_isZero_of_retract (K : CochainComplex C ℤ) (n : ℤ)
    (hG : IsZero (((G.mapHomologicalComplex (.up ℤ)).obj K).homology n)) :
    IsZero (((F.mapHomologicalComplex (.up ℤ)).obj K).homology n) := by
  let r := coefficientMappedHomologyRetract F G ι π h K n
  apply (IsZero.iff_id_eq_zero _).2
  calc
    _ = r.i ≫ r.r := r.retract.symm
    _ = 0 ≫ r.r := by rw [hG.eq_of_tgt r.i 0]
    _ = 0 := by rw [zero_comp]

/-- **Exactness of an actual mapped complex passes to the coefficient retract.**
For abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with their inverse equation, integer complex $K$ and
$n\in\mathbb Z$, exactness of $GK$ at $n$ implies exactness of $FK$ at $n$.
Native exactness is characterized by zero of actual homology, and the preceding
native homology retract proves the implication without functor exactness assumptions.

Source: derived here. -/
lemma coefficientMappedExactAt_of_retract (K : CochainComplex C ℤ) (n : ℤ)
    (hG : ((G.mapHomologicalComplex (.up ℤ)).obj K).ExactAt n) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hG ⊢
  exact coefficientMappedHomology_isZero_of_retract F G ι π h K n hG

/-- **An actual original map gives a native retract of its two coefficient images.**
Fix abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with $\iota;\pi=\mathrm{id}_F$, integer complexes $K,L$ and
$q:K\to L$. The mapped $Fq$ is a native $\operatorname{RetractArrow}$ of $Gq$.
Its two natural squares are native mapped-complex naturality; the two inverse
equations are the actual coefficient retracts on $K,L$.

Source: derived here. -/
def coefficientMappedArrowRetract {K L : CochainComplex C ℤ} (q : K ⟶ L) :
    RetractArrow ((F.mapHomologicalComplex (.up ℤ)).map q)
      ((G.mapHomologicalComplex (.up ℤ)).map q) where
  i := Arrow.homMk ((ι.mapHomologicalComplex (.up ℤ)).app K)
    ((ι.mapHomologicalComplex (.up ℤ)).app L)
    ((NatTrans.mapHomologicalComplex_naturality ι q).symm)
  r := Arrow.homMk ((π.mapHomologicalComplex (.up ℤ)).app K)
    ((π.mapHomologicalComplex (.up ℤ)).app L)
    ((NatTrans.mapHomologicalComplex_naturality π q).symm)
  retract := by
    apply Arrow.hom_ext
    · exact (coefficientMappedComplexRetract F G ι π h K).retract
    · exact (coefficientMappedComplexRetract F G ι π h L).retract

/-- **Native quasi-isomorphism in one degree passes to the actual coefficient retract.**
For abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with the original inverse equation, integer complexes $K,L$,
$q:K\to L$ and $n\in\mathbb Z$, native quasi-isomorphism of $Gq$ at $n$
implies native quasi-isomorphism of $Fq$ at $n$.
The native arrow retract and existing quasi-isomorphism retraction theorem
earn the output; no mapped homology isomorphism is supplied as a premise.

Source: derived here. -/
lemma coefficientMappedQuasiIsoAt_of_retract {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ)
    [_root_.QuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n] :
    _root_.QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map q) n :=
  _root_.quasiIsoAt_of_retract (coefficientMappedArrowRetract F G ι π h q) n

/-- **All-degree native quasi-isomorphism passes to the actual coefficient retract.**
Fix abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota,\pi$ with $\iota;\pi=\mathrm{id}_F$, unbounded integer complexes $K,L$
and original $q:K\to L$. If the actual mapped $Gq$ is a native quasi-isomorphism,
so is $Fq$. The existing native all-degree arrow-retract theorem applies directly,
without boundedness, exactness or mapped projectivity assumptions.

Source: derived here. -/
lemma coefficientMappedQuasiIso_of_retract {K L : CochainComplex C ℤ} (q : K ⟶ L)
    [_root_.QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map q)] :
    _root_.QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map q) :=
  _root_.quasiIso_of_retractArrow (coefficientMappedArrowRetract F G ι π h q)

end CochainComplex.HomComplex
