import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderOriginalProjectionKernel
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderSourceTargetClassInterchange
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderSourceClassMaps

/-!
# Naturality on the actual lost coefficient-class kernels

The original source and target coefficient quotient maps preserve the kernels of the
actual reader projections. This follows from their projection squares, with no assumed
map of kernels. Restricting the original quotient maps therefore gives actual additive
maps between the lost coefficient-class groups.

The restrictions retain their original underlying classes, preserve target identity,
and satisfy source/target interchange. They describe how information lost by an additive
reader behaves under original coefficient transformations.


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

\(P:E^{\prime}\to Z\) is additive. Source precomposition sends \(\mu\) to \((\tau\star
H)\gg\mu\); target postcomposition sends it to \(\mu\gg(\Gamma\star\theta)\). The projection
\(\pi_P:G_{i,j}/N_{i,j}\to G_{i,j}/N_{i,j,P}\) and further projections retain \(\mu\).
Lost-class maps are restrictions to \(\ker\pi_P\).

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

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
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
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'') (P : E' ⥤ Z) [P.Additive]

include h h' h'' in
/-- The actual original target coefficient quotient map carries lost classes to lost classes, by its
earned square with the two reader projections.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T''),\quad \ker(\pi_{P}^{T,T'}) \le
\ker(\pi_{P}^{T,T''}).\operatorname{comap} (J_{\theta}^{T,T',T''})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderTargetCoefficientClassMap_lostKernel_le (θ : T' ⟶ T'') :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker ≤
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T'' H Φ h Φ' h'' P).ker.comap
        (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ) := by
  intro x hx
  change fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P x = 0 at hx
  have hc := congrArg (fun f => f x)
    (fixedReaderTargetCoefficientClassMap_projection Γ L L' B ω T T' T'' H Φ h Φ'
      h' h'' P θ)
  change fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T'' H Φ h Φ' h'' P
    (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ x) = 0
  exact hc.trans (by rw [hx]; exact map_zero _)

include h₀ h h' in
/-- Original source coefficient precomposition carries lost classes to lost classes through the
actual source projection square.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T),\quad \ker(\pi_{P}^{T,T'}) \le
\ker(\pi_{P}^{T_{0},T'}).\operatorname{comap} (S_{\tau}^{T_{0},T,T'})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_lostKernel_le (τ : T₀ ⟶ T) :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker ≤
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T₀ T' H Φ h₀ Φ' h' P).ker.comap
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ) := by
  intro x hx
  change fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P x = 0 at hx
  have hc := congrArg (fun f => f x)
    (fixedReaderSourceCoefficientClassMap_projection Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' P τ)
  change fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T₀ T' H Φ h₀ Φ' h' P
    (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ x) = 0
  exact hc.trans (by rw [hx]; exact map_zero _)

include h h' h'' in
/-- Restriction of the actual target coefficient quotient map to the two lost-class groups. The
projection square supplies the subtype property.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
K^t(\theta : T' \longrightarrow T'')\colon \ker(\pi_{P}^{T,T'}) \to_{+} \ker(\pi_{P}^{T,T''})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderTargetLostClassMap (θ : T' ⟶ T'') :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker →+
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T'' H Φ h Φ' h'' P).ker where
  toFun x := ⟨fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ x,
    fixedReaderTargetCoefficientClassMap_lostKernel_le Γ L L' B ω T T' T'' H Φ h Φ'
      h' h'' P θ x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

include h₀ h h' in
/-- Restriction of the actual source coefficient quotient map to the original lost-class groups,
retaining its original underlying source-precomposed class.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
K^s(\tau : T_{0} \longrightarrow T)\colon \ker(\pi_{P}^{T,T'}) \to_{+} \ker(\pi_{P}^{T_{0},T'})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderSourceLostClassMap (τ : T₀ ⟶ T) :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker →+
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T₀ T' H Φ h₀ Φ' h' P).ker where
  toFun x := ⟨fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ x,
    fixedReaderSourceCoefficientClassMap_lostKernel_le Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
      h' P τ x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

include h h' h'' in
/-- The restricted target lost-class map has the original quotient map as its literal
underlying-class readout.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T'') (x : \ker(\pi_{P}^{T,T'})),\quad
(K^{t;T,T',T''}_{\theta,P} x) .\operatorname{val} = J_{\theta}^{T,T',T''} x
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderTargetLostClassMap_coe (θ : T' ⟶ T'')
    (x : (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P).ker) :
    (fixedReaderTargetLostClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' P θ x).val =
      fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ x := rfl

include h h' in
/-- The original identity target transformation gives identity on the actual lost-class group.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
K^{t;T,T',T'}_{(𝟙 T'),P} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderTargetLostClassMap_id :
    fixedReaderTargetLostClassMap Γ L L' B ω T T' T' H Φ h Φ' h' h' P (𝟙 T') =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f => f x)
    (fixedReaderTargetCoefficientClassMap_id Γ L L' B ω T T' H Φ h Φ' h')

include h₀ h h' h'' in
/-- Source and target transformations commute on the actual lost-class groups. The subtype equality
is their original quotient interchange square.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\theta : T' \longrightarrow T''),\quad
K^{t;T_{0},T',T''}_{\theta,P}\circ K^{s;T_{0},T,T'}_{\tau,P} = K^{s;T_{0},T,T''}_{\tau,P}\circ
K^{t;T,T',T''}_{\theta,P}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceTargetLostClassMap_interchange (τ : T₀ ⟶ T) (θ : T' ⟶ T'') :
    (fixedReaderTargetLostClassMap Γ L L' B ω T₀ T' T'' H Φ h₀ Φ' h' h'' P θ).comp
        (fixedReaderSourceLostClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' P τ) =
      (fixedReaderSourceLostClassMap Γ L L' B ω T₀ T T'' H Φ h₀ h Φ' h'' P τ).comp
        (fixedReaderTargetLostClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' P θ) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f => f x)
    (fixedReaderSourceTargetCoefficientClass_interchange Γ L L' B ω T₀ T T' T'' H Φ h₀ h
      Φ' h' h'' τ θ)

end CategoryTheory.Functor
