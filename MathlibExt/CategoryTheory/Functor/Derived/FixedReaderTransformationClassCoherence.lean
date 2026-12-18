import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderTransformationClassMaps
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderSourceClassMaps

/-!
# Coherence of original coefficient quotients under reader transformations

Reader-transformation quotient maps preserve original representatives. They preserve
identities and composition, are independent of the particular transformation once the
two reader quotients are fixed, and give inverse maps for a reader natural isomorphism.

Their squares with original coefficient projections, source coefficient transformations
and target coefficient transformations commute on those same representatives. Each
epimorphic-component hypothesis is stated at the actual adapted source images used by
the corresponding original model family.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime},Z\) be categories with independent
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

\(P,Q,S:E^{\prime}\to Z\) are the additive readers that occur, and \(\rho,\sigma\) are the
stated reader transformations or natural isomorphisms. An epimorphism condition is only at
\(\rho_{H(T_i(\Phi I))}\), for the indicated source \(T_i\); a monomorphism condition, when
present, is at \(\rho_{T^{\prime}_j(\Phi^{\prime}R.X_1)}\). The induced coefficient-class map
keeps the representative \(\mu\).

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

Source: native natural-transformation naturality and component isomorphisms, the categorical
`cancel_epi` and `cancel_mono` laws, and `QuotientAddGroup.map` in
`Mathlib/GroupTheory/QuotientGroup/Defs.lean:309`. Relative projection squares use the original
coefficient-class modules imported here.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'}
  (Γ : LocalizerMorphism W W') (T : C ⥤ E) (T' : C' ⥤ E') (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) (Φ' : LocalizerMorphism W_A' W')
  (P Q S : E' ⥤ Z) [P.Additive] [Q.Additive] [S.Additive]

/-- The reader identity induces the identity original model quotient map.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
R_{(𝟙 P)}^{T,T';P,P} = \mathrm{id}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_id :
    fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P P (𝟙 P)
      (fun I => by infer_instance) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

/-- Reader-transformation quotient maps depend on the two original model kernels, while the original
representative map remains identity.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho \sigma : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))) (h\sigma :
\forall I : A, Epi (\sigma.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))),\quad R_{\rho}^{T,T';P,Q} = R_{\sigma}^{T,T';P,Q}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_independent
    (ρ σ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (hσ : ∀ I : A, Epi (σ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ =
      fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q σ hσ := rfl

/-- Successive reader transformations give the direct quotient map for their composite. The
epimorphic composite components are earned from the two original source conditions.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (\sigma : Q \longrightarrow S) (h\rho : \forall I : A, Epi
(\rho.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))) (h\sigma : \forall I : A, Epi (\sigma.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))),\quad
R_{\sigma}^{T,T';Q,S}\circ R_{\rho}^{T,T';P,Q} = R_{(\rho \gg \sigma)}^{T,T';P,S}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_comp (ρ : P ⟶ Q) (σ : Q ⟶ S)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (hσ : ∀ I : A, Epi (σ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' Q S σ hσ).comp
        (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ) =
      fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P S (ρ ≫ σ)
        (fun I => by
          letI := hρ I
          letI := hσ I
          change Epi (ρ.app _ ≫ σ.app _)
          infer_instance) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

/-- A reader natural isomorphism gives a bijective original coefficient quotient map. Both required
original-model component conditions follow from its actual components.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\sigma : P \cong Q),\quad \operatorname{Function.Bijective}
(R_{\sigma.\operatorname{hom}}^{T,T';P,Q})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_bijective_of_iso (σ : P ≅ Q) :
    Function.Bijective (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ'
      P Q σ.hom (fun I => by infer_instance)) :=
  fixedReaderTransformationCoefficientClassMap_bijective Γ T T' H Φ Φ' P Q σ.hom
    (fun I => by infer_instance) (fun I R => by infer_instance)

/-- The inverse original reader transformation recovers the original reader quotient.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\sigma : P \cong Q),\quad R_{\sigma.\operatorname{inv}}^{T,T';Q,P}\circ
R_{\sigma.\operatorname{hom}}^{T,T';P,Q} = \mathrm{id}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_inv_hom (σ : P ≅ Q) :
    (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' Q P σ.inv
      (fun I => by infer_instance)).comp
        (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q σ.hom
          (fun I => by infer_instance)) = AddMonoidHom.id _ := by
  rw [fixedReaderTransformationCoefficientClassMap_comp, σ.hom_inv_id,
    fixedReaderTransformationCoefficientClassMap_id]

section RelativeCoefficientSquares

variable {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  [W.ContainsIdentities] (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  [T.HasRightDerivedFunctor W] [T'.HasRightDerivedFunctor W']
  [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

/-- Reader-transformation maps commute with projection from the original model quotient. The
original coefficient is retained by each route.

Use the common relative data; the local maps and additional hypotheses have the displayed types.

$$
\forall (\rho : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))),\quad
R_{\rho}^{T,T';P,Q}\circ \pi_{P}^{T,T'} = \pi_{Q}^{T,T'}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_originalProjection (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ).comp
        (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) =
      fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' Q := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

/-- Target coefficient maps commute with an original reader-transformation quotient map. Only the
adapted source epimorphism condition is needed for the reader transformation.

Use the common relative data; the local maps and additional hypotheses have the displayed types.

$$
\forall {T'' : C' \to E'} [T''.\operatorname{HasRightDerivedFunctor} W'] (h'' :
\Phi'.\operatorname{Derives} T'') (\theta : T' \longrightarrow T'') (\rho : P \longrightarrow Q)
(h\rho : \forall I : A, Epi (\rho.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))),\quad R_{\rho}^{T,T'';P,Q}\circ J_{\theta,P}^{T,T',T''}
= J_{\theta,Q}^{T,T',T''}\circ R_{\rho}^{T,T';P,Q}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_target
    {T'' : C' ⥤ E'} [T''.HasRightDerivedFunctor W'] (h'' : Φ'.Derives T'')
    (θ : T' ⟶ T'') (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    (fixedReaderTransformationCoefficientClassMap Γ T T'' H Φ Φ' P Q ρ hρ).comp
        (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
          h' h'' P θ) =
      (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
        h' h'' Q θ).comp
          (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

/-- Source coefficient maps commute with the actual reader-transformation quotient maps. The two
source-image epimorphism conditions refer to the two actual original source models.

Use the common relative data; the local maps and additional hypotheses have the displayed types.

$$
\forall {T_{0} : C \to E} [T_{0}.\operatorname{HasRightDerivedFunctor} W] (h_{0} :
\Phi.\operatorname{Derives} T_{0}) (\tau : T_{0} \longrightarrow T) (\rho : P \longrightarrow Q)
(h\rho : \forall I : A, Epi (\rho.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))) (h\rho₀ : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (T_{0}.\operatorname{obj} (\Phi.\operatorname{functor.obj} I))))),\quad
R_{\rho}^{T_{0},T';P,Q}\circ S_{\tau,P}^{T_{0},T,T'} = S_{\tau,Q}^{T_{0},T,T'}\circ
R_{\rho}^{T,T';P,Q}
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_source
    {T₀ : C ⥤ E} [T₀.HasRightDerivedFunctor W] (h₀ : Φ.Derives T₀)
    (τ : T₀ ⟶ T) (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (hρ₀ : ∀ I : A, Epi (ρ.app (H.obj (T₀.obj (Φ.functor.obj I))))) :
    (fixedReaderTransformationCoefficientClassMap Γ T₀ T' H Φ Φ' P Q ρ hρ₀).comp
        (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
          h' P τ) =
      (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
        h' Q τ).comp
          (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

end RelativeCoefficientSquares

end CategoryTheory.Functor
