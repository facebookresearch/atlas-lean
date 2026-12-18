import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderFurtherCoefficientClassProjection
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderKernelFiltration

/-!
# The actual kernel of the original coefficient-class projection

The original-to-reader quotient projection has kernel equal to the image of the reader
model kernel in the original quotient. Its injectivity is equivalent to reflection of
zero on the actual original relative derived coefficient maps. This is a criterion on
those maps, and is weaker than global faithfulness of the reader.

A further additive reader enlarges the lost-class kernel. A faithful further reader
leaves it unchanged. These comparisons use the actual quotient projections and the
earned original model/derived kernel equalities.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime},Z,Z^{\prime}\) be categories with
independent object and morphism universes. \(E^{\prime}\), and each reader target when present,
is preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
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

\(P:E^{\prime}\to Z\) is additive. \(Q:Z\to Z^{\prime}\) is the additive further reader. Source
precomposition sends \(\mu\) to \((\tau\star H)\gg\mu\); target postcomposition sends it to
\(\mu\gg(\Gamma\star\theta)\). The projection \(\pi_P:G_{i,j}/N_{i,j}\to G_{i,j}/N_{i,j,P}\) and
further projections retain \(\mu\). Lost-class maps are restrictions to \(\ker\pi_P\).

\(\delta_{\mu}\) is the actual original relative derived coefficient map defined by the native
units and the specified \(\omega\); the derived coefficient homomorphism sends \(\mu\) to
\(\delta_{\mu}\), and its postreader version sends it to \(P\delta_{\mu}\).

The functor explicitly marked \(\mathrm{Faithful}\) in the type is faithful; this is the
retained reflection hypothesis for the displayed assertion.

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

Source: native `QuotientAddGroup.ker_map` and `map_injective_iff` in
`Mathlib/GroupTheory/QuotientGroup/Defs.lean:333`, and the earned model/derived kernel
equalities in `FixedReaderCoefficientClasses` and `FixedReaderPostreaderCoefficientClasses`
under `MathlibExt/CategoryTheory/Functor/Derived`.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ uZ' vZ'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {Z' : Type uZ'} [Category.{vZ'} Z'] [Preadditive Z']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (P : E' ⥤ Z) [P.Additive] (Q : Z ⥤ Z') [Q.Additive]

include h h' in
/-- An original coefficient class is lost by the projection exactly when its literal coefficient has
zero original model values after the additive reader.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\mu : T \star H \longrightarrow \Gamma.\operatorname{functor} \star T'),\quad
\pi_{P}^{T,T'} (q_{\ker(V^{T,T'})} \mu) = 0 \Longleftrightarrow \mu
\in \ker(V_{P}^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_mk_eq_zero_iff
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P
      (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ) = 0 ↔
      μ ∈ (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker :=
  QuotientAddGroup.eq_zero_iff μ

include h h' in
/-- The lost original classes are the actual image of the reader model kernel under the original
coefficient quotient homomorphism.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\ker(\pi_{P}^{T,T'}) = \ker(V_{P}^{T,T'}).\operatorname{map} (q_{\ker(V^{T,T'})})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_ker :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker =
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker.map
        (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) := by
  unfold fixedReaderOriginalCoefficientClassProjection
  rw [QuotientAddGroup.ker_map]
  rfl

include h h' in
/-- Injectivity of the actual original-class projection is exactly the reverse original model-kernel
containment. The forward containment has already been earned.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\operatorname{Function.Injective} (\pi_{P}^{T,T'}) \Longleftrightarrow \ker(V_{P}^{T,T'}) \le
\ker(V^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_injective_iff :
    Function.Injective
        (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) ↔
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker ≤
        (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker := by
  unfold fixedReaderOriginalCoefficientClassProjection
  exact QuotientAddGroup.map_injective_iff _ _ _ _

include h h' in
/-- The projection is injective precisely when the two original coefficient model kernels are equal.
This describes information loss without assuming reader faithfulness.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\operatorname{Function.Injective} (\pi_{P}^{T,T'}) \Longleftrightarrow \ker(V_{P}^{T,T'}) =
\ker(V^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_injective_iff_kernel_eq :
    Function.Injective
        (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) ↔
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker =
        (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker := by
  rw [fixedReaderOriginalCoefficientClassProjection_injective_iff]
  constructor
  · intro hp
    exact le_antisymm hp
      (fixedReaderOriginalCoefficient_modelKernel_le_reader Γ L L' B ω T T' H Φ h Φ' h' P)
  · intro hp
    exact hp.le

include h h' in
/-- The injectivity criterion is zero reflection on the actual original relative derived coefficient
homomorphism, after the given additive reader.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\operatorname{Function.Injective} (\pi_{P}^{T,T'}) \Longleftrightarrow \forall \mu : T \star H
\longrightarrow \Gamma.\operatorname{functor} \star T', D_{P}^{T,T'} \mu = 0 \to D^{T,T'} \mu =
0
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_injective_iff_derived_zero_reflection :
    Function.Injective
        (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) ↔
      ∀ μ : T ⋙ H ⟶ Γ.functor ⋙ T',
        fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P μ = 0 →
          fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h μ = 0 := by
  rw [fixedReaderOriginalCoefficientClassProjection_injective_iff]
  have hs := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h')
  have ht := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (P := P)
  rw [← hs, ← ht]
  rfl

include h h' in
/-- A faithful additive reader satisfies the weaker zero-reflection criterion and therefore gives an
injective original coefficient-class projection.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\forall [\operatorname{P.Faithful}],\quad \operatorname{Function.Injective} (\pi_{P}^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_injective_of_faithful [P.Faithful] :
    Function.Injective
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) := by
  rw [fixedReaderOriginalCoefficientClassProjection_injective_iff_derived_zero_reflection]
  intro μ hμ
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)) P = 0 at hμ
  apply NatTrans.ext
  funext X
  apply P.map_injective
  simpa using congrArg (fun η => η.app X) hμ

include h h' in
/-- One further additive reader enlarges the actual lost original coefficient-class kernel.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\ker(\pi_{P}^{T,T'}) \le \ker(\pi_{(P \star Q)}^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_ker_le_further :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker ≤
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q)).ker := by
  intro x hx
  change fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q) x = 0
  rw [← fixedReaderOriginalCoefficientClassProjection_comp]
  change fixedReaderFurtherCoefficientClassProjection Γ T T' H Φ Φ' P Q
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P x) = 0
  rw [hx]
  exact map_zero _

include h h' in
/-- A faithful further reader leaves the lost original coefficient-class kernel unchanged.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
\forall [\operatorname{Q.Faithful}],\quad \ker(\pi_{P}^{T,T'}) = \ker(\pi_{(P \star Q)}^{T,T'})
$$

Source: native `ker_map`/`map_injective_iff` and the actual model/derived kernel equalities.
-/

theorem fixedReaderOriginalCoefficientClassProjection_ker_eq_further [Q.Faithful] :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker =
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q)).ker := by
  rw [fixedReaderOriginalCoefficientClassProjection_ker,
    fixedReaderOriginalCoefficientClassProjection_ker]
  rw [fixedReaderPostreaderModelValues_ker_eq_comp_of_faithful
    (Γ := Γ) (T := T) (T' := T') (H := H) (Φ := Φ) (Φ' := Φ') (P := P) (Q := Q)]

end CategoryTheory.Functor
