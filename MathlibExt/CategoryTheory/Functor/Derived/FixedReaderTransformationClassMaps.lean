import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderCoefficientClasses

/-!
# Reader transformations on original model coefficient classes

Naturality of a reader transformation compares its two original model-value families.
Epimorphic components at the adapted source images send one model kernel into the other.
Monomorphic components at the actual replacement targets give the reverse containment.
These are hypotheses on the objects actually occurring in the original models.

The resulting quotient map keeps every original coefficient representative and is
surjective. When both component conditions hold, it is bijective. In particular, an actual
reader natural isomorphism identifies the two original model coefficient kernels. No
derived-functor or exactness hypothesis is needed for these original-model statements.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},E,E^{\prime},Z\) be categories with independent object and
morphism universes. \(E^{\prime}\), and each reader target when present, is preadditive.
\(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on \(A,A^{\prime},C,C^{\prime}\),
respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T:C\to E\), \(T^{\prime}:C^{\prime}\to E^{\prime}\), and \(H:E\to E^{\prime}\) are
the coefficient and postcomposition functors.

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

universe uA vA uA' vA' uC vC uC' vC' uE vE uE' vE' uZ vZ

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'}
  (Γ : LocalizerMorphism W W') (T : C ⥤ E) (T' : C' ⥤ E') (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) (Φ' : LocalizerMorphism W_A' W')
  (P Q : E' ⥤ Z) [P.Additive] [Q.Additive]

/-- Epimorphic reader-transformation components at adapted source images give the original
model-kernel containment. The proof is the actual naturality square for each original
coefficient and target replacement.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))),\quad
\ker(V_{P}^{T,T'}) \le \ker(V_{Q}^{T,T'})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformation_modelKernel_le (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker := by
  intro μ hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q μ = 0
  funext I R
  letI := hρ I
  have hp : P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) = 0 :=
    congrFun (congrFun hμ I) R
  change Q.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) = 0
  apply (cancel_epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))).1
  calc
    ρ.app _ ≫ Q.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) =
        P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) ≫ ρ.app _ :=
      (ρ.naturality _).symm
    _ = 0 := by rw [hp, Limits.zero_comp]
    _ = ρ.app _ ≫ 0 := (Limits.comp_zero).symm

/-- Monomorphic components at the actual original target replacements give the reverse model-kernel
containment for a reader transformation.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (h\rho : \forall (I : A) (R :
\Phi'.\operatorname{RightResolution} (\Gamma.\operatorname{functor.obj}
(\Phi.\operatorname{functor.obj} I))) , Mono (\rho.\operatorname{app} (T'.\operatorname{obj}
(\Phi'.\operatorname{functor.obj} R.X_1)))),\quad \ker(V_{Q}^{T,T'}) \le
\ker(V_{P}^{T,T'})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformation_modelKernel_ge (ρ : P ⟶ Q)
    (hρ : ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      Mono (ρ.app (T'.obj (Φ'.functor.obj R.X₁)))) :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker := by
  intro μ hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P μ = 0
  funext I R
  letI := hρ I R
  have hq : Q.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) = 0 :=
    congrFun (congrFun hμ I) R
  change P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) = 0
  apply (cancel_mono (ρ.app (T'.obj (Φ'.functor.obj R.X₁)))).1
  calc
    P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) ≫ ρ.app _ =
        ρ.app _ ≫ Q.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) := ρ.naturality _
    _ = 0 := by rw [hq, Limits.comp_zero]
    _ = 0 ≫ ρ.app _ := (Limits.zero_comp).symm

/-- The two objectwise component conditions make the original model kernels equal.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (\operatorname{hEpi} : \forall I : A, Epi
(\rho.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))) (\operatorname{hMono} : \forall (I : A) (R :
\Phi'.\operatorname{RightResolution} (\Gamma.\operatorname{functor.obj}
(\Phi.\operatorname{functor.obj} I))) , Mono (\rho.\operatorname{app} (T'.\operatorname{obj}
(\Phi'.\operatorname{functor.obj} R.X_1)))),\quad \ker(V_{P}^{T,T'}) =
\ker(V_{Q}^{T,T'})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformation_modelKernel_eq (ρ : P ⟶ Q)
    (hEpi : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (hMono : ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      Mono (ρ.app (T'.obj (Φ'.functor.obj R.X₁)))) :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker =
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker :=
  le_antisymm (fixedReaderTransformation_modelKernel_le Γ T T' H Φ Φ' P Q ρ hEpi)
    (fixedReaderTransformation_modelKernel_ge Γ T T' H Φ Φ' P Q ρ hMono)

/-- The quotient map induced by the actual reader transformation and its epimorphic adapted-source
components. Its original coefficient representative is unchanged.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
R(\rho : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I)))))\colon ((T
\star H \longrightarrow \Gamma.\operatorname{functor} \star T') / \ker(V_{P}^{T,T'})) \to_{+}
((T \star H \longrightarrow \Gamma.\operatorname{functor} \star T') / \ker(V_{Q}^{T,T'}))
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

def fixedReaderTransformationCoefficientClassMap (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
        (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (fixedReaderTransformation_modelKernel_le Γ T T' H Φ Φ' P Q ρ hρ)

/-- The reader-transformation quotient map keeps the literal original coefficient.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))) (\mu : T
\star H \longrightarrow \Gamma.\operatorname{functor} \star T'),\quad R_{\rho}^{T,T';P,Q}
(q_{\ker(V_{P}^{T,T'})} \mu) = q_{\ker(V_{Q}^{T,T'})} \mu
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_mk (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ
      (QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ) =
      QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker μ := rfl

/-- Every reader-transformation coefficient class has an original representative in the source
reader quotient.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (h\rho : \forall I : A, Epi (\rho.\operatorname{app}
(\operatorname{H.obj} (\operatorname{T.obj} (\Phi.\operatorname{functor.obj} I))))),\quad
\operatorname{Function.Surjective} (R_{\rho}^{T,T';P,Q})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_surjective (ρ : P ⟶ Q)
    (hρ : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I))))) :
    Function.Surjective
      (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hρ) := by
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  exact ⟨QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ, rfl⟩

/-- A reader transformation with both original-model component conditions gives a bijection of the
original coefficient quotients. Equal kernels reduce the native map to the identity quotient
map.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\rho : P \longrightarrow Q) (\operatorname{hEpi} : \forall I : A, Epi
(\rho.\operatorname{app} (\operatorname{H.obj} (\operatorname{T.obj}
(\Phi.\operatorname{functor.obj} I))))) (\operatorname{hMono} : \forall (I : A) (R :
\Phi'.\operatorname{RightResolution} (\Gamma.\operatorname{functor.obj}
(\Phi.\operatorname{functor.obj} I))) , Mono (\rho.\operatorname{app} (T'.\operatorname{obj}
(\Phi'.\operatorname{functor.obj} R.X_1)))),\quad
\operatorname{Function.Bijective} (R_{\rho}^{T,T';P,Q})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderTransformationCoefficientClassMap_bijective (ρ : P ⟶ Q)
    (hEpi : ∀ I : A, Epi (ρ.app (H.obj (T.obj (Φ.functor.obj I)))))
    (hMono : ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      Mono (ρ.app (T'.obj (Φ'.functor.obj R.X₁)))) :
    Function.Bijective
      (fixedReaderTransformationCoefficientClassMap Γ T T' H Φ Φ' P Q ρ hEpi) := by
  have hk := fixedReaderTransformation_modelKernel_eq Γ T T' H Φ Φ' P Q ρ hEpi hMono
  unfold fixedReaderTransformationCoefficientClassMap
  rw [← hk, QuotientAddGroup.map_id]
  exact Function.bijective_id

/-- Actual reader natural isomorphisms make the original model coefficient kernels equal, through
their original source and target components.

Use the original model and additive-reader data; the displayed component conditions are the
actual hypotheses.

$$
\forall (\sigma : P \cong Q),\quad \ker(V_{P}^{T,T'}) = \ker(V_{Q}^{T,T'})
$$

Source: native naturality, component cancellation, and `QuotientAddGroup.map`.
-/

theorem fixedReaderIso_modelKernel_eq (σ : P ≅ Q) :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker =
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' Q).ker :=
  fixedReaderTransformation_modelKernel_eq Γ T T' H Φ Φ' P Q σ.hom
    (fun I => by infer_instance) (fun I R => by infer_instance)

end CategoryTheory.Functor
