import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderSourceCoefficientClassMaps
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderTargetCoefficientClassMaps

/-!
# Source and target interchange on original coefficient classes

The source transformation precomposes an original coefficient, whereas the target
transformation postcomposes it. Associativity gives their actual interchange square on
original representatives and hence on the original model coefficient quotient.

The paired map uses those two earned quotient maps. When both transformations are natural
isomorphisms it is a bijection, by the inverse source maps and the actual target quotient
equivalence. No choice of a range representative is needed.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime}\) be categories with independent
object and morphism universes. \(E^{\prime}\), and each reader target when present, is
preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
\(A,A^{\prime},C,C^{\prime}\), respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T,T_0:C\to E\), \(T^{\prime},T^{\prime\prime}:C^{\prime}\to E^{\prime}\), and
\(H:E\to E^{\prime}\) are the coefficient and postcomposition functors.

\(W\) contains identities; \(L:C\to D\) and \(L^{\prime}:C^{\prime}\to D^{\prime}\) localize
\(W,W^{\prime}\). \(B:D\to D^{\prime}\) and \(\omega:L\star B\cong\Gamma\star L^{\prime}\) are
specified. \(\Phi,\Phi^{\prime}\) are right derivability structures.

Retain the witnesses \(h:\Phi.\mathrm{Derives}(T),\ h_0:\Phi.\mathrm{Derives}(T_0),\
h^{\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime}),\
h^{\prime\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime\prime})\). Every named coefficient
functor has its native right-derived functor with respect to its source weak maps.

For a source-target pair, \(G_{i,j}=\operatorname{Nat}(T_i\star H,\Gamma\star T^{\prime}_j)\)
and \(V_{i,j}(\mu)_{I,R}=\mu_{\Phi I}\gg T^{\prime}_j(R.w)\), where \(I\in A\) and
\(R\in\Phi^{\prime}.\mathrm{RightResolution}(\Gamma\Phi I)\). Write \(N_{i,j}=\ker V_{i,j}\) and
\(N_{i,j,P}=\ker(\mu\mapsto P(V_{i,j}(\mu)))\) for an additive reader \(P\).

Source precomposition sends \(\mu\) to \((\tau\star H)\gg\mu\); target postcomposition sends it
to \(\mu\gg(\Gamma\star\theta)\). The projection \(\pi_P:G_{i,j}/N_{i,j}\to G_{i,j}/N_{i,j,P}\)
and further projections retain \(\mu\). Lost-class maps are restrictions to \(\ker\pi_P\).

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

Source: native `Preadditive.leftComp` and `rightComp` in
`Mathlib/CategoryTheory/Preadditive/Basic.lean:146`, and `QuotientAddGroup.map` in
`Mathlib/GroupTheory/QuotientGroup/Defs.lean:309`. Kernel containment and squares use
`relativeRightDerivedMap_source_naturality` and `relativeRightDerivedMap_coefficient_naturality`
in `MathlibExt/CategoryTheory/Functor/Derived/RelativeOriginalCoefficients.lean`, together with
the actual class maps and projections imported here.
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
  (T₀ T : C ⥤ E) (T' T'' : C' ⥤ E')
  [T₀.HasRightDerivedFunctor W] [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] [T''.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h₀ : Φ.Derives T₀) (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'')

include h₀ h h' h'' in
/-- Original source and target transformations commute on the original coefficient quotient. The
square is the associativity square for their literal representatives.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\theta : T' \longrightarrow T''),\quad
J_{\theta}^{T_{0},T',T''}\circ S_{\tau}^{T_{0},T,T'} = S_{\tau}^{T_{0},T,T''}\circ
J_{\theta}^{T,T',T''}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceTargetCoefficientClass_interchange
    (τ : T₀ ⟶ T) (θ : T' ⟶ T'') :
    (fixedReaderTargetCoefficientClassMap Γ L L' B ω T₀ T' T'' H Φ h₀ Φ' h' h'' θ).comp
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ) =
      (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T'' H Φ h₀ h Φ' h'' τ).comp
        (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp only [AddMonoidHom.comp_apply, fixedReaderSourceCoefficientClassMap_mk,
    fixedReaderTargetCoefficientClassMap_mk]
  exact congrArg (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T₀ T'' H Φ Φ').ker)
    (Category.assoc (whiskerRight τ H) μ (whiskerLeft Γ.functor θ))

include h₀ h h' h'' in
/-- The paired original coefficient-class map first uses source precomposition and then target
postcomposition. The interchange theorem identifies the other order.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
M(\tau : T_{0} \longrightarrow T) (\theta : T' \longrightarrow T'')\colon ((T \star H
\longrightarrow \Gamma.\operatorname{functor} \star T') / \ker(V^{T,T'})) \to_{+} ((T_{0} \star
H \longrightarrow \Gamma.\operatorname{functor} \star T'') / \ker(V^{T_{0},T''}))
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderPairedCoefficientClassMap (τ : T₀ ⟶ T) (θ : T' ⟶ T'') :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) →+
      ((T₀ ⋙ H ⟶ Γ.functor ⋙ T'') ⧸ (fixedReaderModelValuesHom Γ T₀ T'' H Φ Φ').ker) :=
  (fixedReaderTargetCoefficientClassMap Γ L L' B ω T₀ T' T'' H Φ h₀ Φ' h' h'' θ).comp
    (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ)

include h₀ h h' h'' in
/-- The paired quotient map retains the original two-sided coefficient representative, with source
and target transformations in their actual order.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\theta : T' \longrightarrow T'') (\mu : T \star H
\longrightarrow \Gamma.\operatorname{functor} \star T'),\quad M_{\tau,\theta}^{T_{0},T,T',T''}
(q_{\ker(V^{T,T'})} \mu) = q_{\ker(V^{T_{0},T''})} ((\tau\star H \gg \mu) \gg
\Gamma.\operatorname{functor}\star \theta)
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPairedCoefficientClassMap_mk (τ : T₀ ⟶ T) (θ : T' ⟶ T'')
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderPairedCoefficientClassMap Γ L L' B ω T₀ T T' T'' H Φ h₀ h Φ' h' h'' τ θ
      (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ) =
      QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T₀ T'' H Φ Φ').ker
        ((whiskerRight τ H ≫ μ) ≫ whiskerLeft Γ.functor θ) := rfl

include h h' in
/-- Pairing the original identity source and target transformations gives the identity on the
original coefficient quotient.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
M_{(𝟙 T),(𝟙 T')}^{T,T,T',T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPairedCoefficientClassMap_id :
    fixedReaderPairedCoefficientClassMap Γ L L' B ω T T T' T' H Φ h h Φ' h' h'
      (𝟙 T) (𝟙 T') = AddMonoidHom.id _ := by
  simp [fixedReaderPairedCoefficientClassMap, fixedReaderSourceCoefficientClassMap_id,
    fixedReaderTargetCoefficientClassMap_id]

include h₀ h h' h'' in
/-- Independent natural isomorphisms of source and target coefficient functors give a bijection of
the original coefficient quotients through the paired map.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \cong T) (\theta : T' \cong T''),\quad \operatorname{Function.Bijective}
(M_{\tau.\operatorname{hom},\theta.\operatorname{hom}}^{T_{0},T,T',T''})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPairedCoefficientClassMap_bijective (τ : T₀ ≅ T) (θ : T' ≅ T'') :
    Function.Bijective
      (fixedReaderPairedCoefficientClassMap Γ L L' B ω T₀ T T' T'' H Φ h₀ h Φ' h' h''
        τ.hom θ.hom) :=
  (fixedReaderTargetCoefficientClassIso Γ L L' B ω T₀ T' T'' H Φ h₀ Φ' h' h'' θ).bijective.comp
    (fixedReaderSourceCoefficientClassMap_bijective Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ)

end CategoryTheory.Functor
