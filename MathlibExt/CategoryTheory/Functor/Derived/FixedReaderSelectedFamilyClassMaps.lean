import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderSelectedCoefficientClasses
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderCoefficientClasses

/-!
# Original coefficient classes under selected model families

Two specified target-resolution families give the same original coefficient kernel by
the actual derived-map detection theorem. The native identity quotient map therefore
changes the selected family without changing any original coefficient representative.

These maps preserve self and ordered composition and have actual inverse maps. The map
to the quotient using all native models commutes with family change. No model-comparison
isomorphism or equality of the selected resolutions is supplied as a premise.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime}\) be categories with independent
object and morphism universes. \(E^{\prime}\), and each reader target when present, is
preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
\(A,A^{\prime},C,C^{\prime}\), respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T:C\to E\), \(T^{\prime}:C^{\prime}\to E^{\prime}\), and \(H:E\to E^{\prime}\) are
the coefficient and postcomposition functors.

\(W\) contains identities; \(L:C\to D\) and \(L^{\prime}:C^{\prime}\to D^{\prime}\) localize
\(W,W^{\prime}\). \(B:D\to D^{\prime}\) and \(\omega:L\star B\cong\Gamma\star L^{\prime}\) are
specified. \(\Phi,\Phi^{\prime}\) are right derivability structures.

Retain the witnesses \(h:\Phi.\mathrm{Derives}(T),\
h^{\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime})\). Every named coefficient functor has its
native right-derived functor with respect to its source weak maps.

For a source-target pair, \(G_{i,j}=\operatorname{Nat}(T_i\star H,\Gamma\star T^{\prime}_j)\)
and \(V_{i,j}(\mu)_{I,R}=\mu_{\Phi I}\gg T^{\prime}_j(R.w)\), where \(I\in A\) and
\(R\in\Phi^{\prime}.\mathrm{RightResolution}(\Gamma\Phi I)\). Write \(N_{i,j}=\ker V_{i,j}\) and
\(N_{i,j,P}=\ker(\mu\mapsto P(V_{i,j}(\mu)))\) for an additive reader \(P\).

\(R,S,U\) denote the specified families
\(I\mapsto\Phi^{\prime}.\mathrm{RightResolution}(\Gamma\Phi I)\) occurring in the type. Their
value homomorphisms use the same original coefficients and their actual \(R_I.w,S_I.w,U_I.w\). A
family-change map and the map to all-model classes both send the original representative \(\mu\)
to itself.

Canonical quotient notation: \(q_N:G\to_{+}G/N\) is the native quotient homomorphism.

Notation: \(V,V_P,D,D_P\) are the original model, reader model, derived, and reader-derived
coefficient homomorphisms; \(S_\tau,J_\theta\) are the source and target quotient maps, and
\(\pi_P,\pi_{P,Q}\) the reader projections. \(R_\rho\) is the reader-transformation quotient
map; \(C_{R,S},e_R\) change selected families or pass to all models. \(K^s,K^t\) restrict
source/target maps to lost-class kernels, and \(E_\theta\) is the target quotient equivalence.
\(\ell_f(g)=f\gg g\), \(r_g(f)=f\gg g\), and subgroup comap is inverse image. Map comp is
ordinary function composition. Superscripts specify the actual source/target functors. These are
the named native/class maps imported or defined here. Composition is \(f\gg g=g\circ f\), and
\(F\star G=G\circ F\).

Source: `fixedReaderSelectedModelValues_ker_eq_derived` and
`fixedReaderSelectedModelValues_ker_independentFamily` in
`MathlibExt/CategoryTheory/Functor/Derived/FixedReaderSelectedCoefficientClasses.lean`, with the
native `QuotientAddGroup.map` in `Mathlib/GroupTheory/QuotientGroup/Defs.lean:309`.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (R S U : ∀ I : A, Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)))

include h h' in
/-- The original coefficient quotient map changing one specified native target-model family to
another. Its kernel containment is the earned family-independent kernel law.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
C\colon ((T \star H \longrightarrow \Gamma.\operatorname{functor} \star T') /
\ker(V_{R}^{T,T'})) \to_{+} ((T \star H \longrightarrow \Gamma.\operatorname{functor} \star T')
/ \ker(V_{S}^{T,T'}))
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

def fixedReaderSelectedFamilyClassMap :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' S).ker) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (fixedReaderSelectedModelValues_ker_independentFamily (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T := T) (T' := T') (H := H) (Φ := Φ) (h := h)
      (Φ' := Φ') (h' := h') (R := R) S).le

include h h' in
/-- Changing the specified family leaves the original coefficient representative intact.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\mu : T \star H \longrightarrow \Gamma.\operatorname{functor} \star T'),\quad
C_{R,S}^{T,T'} (q_{\ker(V_{R}^{T,T'})} \mu) = q_{\ker(V_{S}^{T,T'})} \mu
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyClassMap_mk (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R S
      (QuotientAddGroup.mk' (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker μ) =
      QuotientAddGroup.mk' (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' S).ker μ := rfl

include h h' in
/-- Keeping the specified target-resolution family gives the identity quotient map.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
C_{R,R}^{T,T'} = \mathrm{id}
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyClassMap_self :
    fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R R =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

include h h' in
/-- Successive specified-family changes equal the direct original coefficient quotient map.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
C_{S,U}^{T,T'}\circ C_{R,S}^{T,T'} = C_{R,U}^{T,T'}
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyClassMap_comp :
    (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' S U).comp
        (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R S) =
      fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R U := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

include h h' in
/-- The actual reverse family change recovers the original selected-family quotient.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
C_{S,R}^{T,T'}\circ C_{R,S}^{T,T'} = \mathrm{id}
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyClassMap_inverse :
    (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' S R).comp
        (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R S) =
      AddMonoidHom.id _ := by
  rw [fixedReaderSelectedFamilyClassMap_comp, fixedReaderSelectedFamilyClassMap_self]

include h h' in
/-- Specified-family change is a bijection through its two actual quotient maps.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\operatorname{Function.Bijective} (C_{R,S}^{T,T'})
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyClassMap_bijective :
    Function.Bijective (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R S) := by
  have hl := fixedReaderSelectedFamilyClassMap_inverse Γ L L' B ω T T' H Φ h Φ' h' R S
  have hr := fixedReaderSelectedFamilyClassMap_inverse Γ L L' B ω T T' H Φ h Φ' h' S R
  constructor
  · intro x y hxy
    have he := congrArg
      (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' S R) hxy
    exact (congrArg (fun f => f x) hl).symm.trans
      (he.trans (congrArg (fun f => f y) hl))
  · intro x
    exact ⟨fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' S R x,
      congrArg (fun f => f x) hr⟩

include h h' in
/-- The map from specified-family original coefficient classes to the quotient using all native
original target models. Equality of both actual derived kernels earns it.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
e\colon ((T \star H \longrightarrow \Gamma.\operatorname{functor} \star T') /
\ker(V_{R}^{T,T'})) \to_{+} ((T \star H \longrightarrow \Gamma.\operatorname{functor} \star T')
/ \ker(V^{T,T'}))
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

def fixedReaderSelectedFamilyToOriginalClassMap :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    have hs := fixedReaderSelectedModelValues_ker_eq_derived
      (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
      (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (R := R)
    have ht := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
      (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
      (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h')
    exact (hs.trans ht).le)

include h h' in
/-- The all-model quotient map retains the same original coefficient representative.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\mu : T \star H \longrightarrow \Gamma.\operatorname{functor} \star T'),\quad
e_{R}^{T,T'} (q_{\ker(V_{R}^{T,T'})} \mu) = q_{\ker(V^{T,T'})} \mu
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyToOriginalClassMap_mk (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderSelectedFamilyToOriginalClassMap Γ L L' B ω T T' H Φ h Φ' h' R
      (QuotientAddGroup.mk' (fixedReaderSelectedModelValuesHom Γ T T' H Φ Φ' R).ker μ) =
      QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ := rfl

include h h' in
/-- Passing to all native original models commutes with changing the selected family.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
e_{S}^{T,T'}\circ C_{R,S}^{T,T'} = e_{R}^{T,T'}
$$

Source: the actual selected-family kernel equalities and `QuotientAddGroup.map`.
-/

theorem fixedReaderSelectedFamilyToOriginalClassMap_change :
    (fixedReaderSelectedFamilyToOriginalClassMap Γ L L' B ω T T' H Φ h Φ' h' S).comp
        (fixedReaderSelectedFamilyClassMap Γ L L' B ω T T' H Φ h Φ' h' R S) =
      fixedReaderSelectedFamilyToOriginalClassMap Γ L L' B ω T T' H Φ h Φ' h' R := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

end CategoryTheory.Functor
