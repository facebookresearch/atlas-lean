/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMoritaNaturality
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.CyclicWorkingHeight
public import MathlibExt.Algebra.Homology.ExactColimits
public import MathlibExt.Algebra.Homology.NatIsoOfQuasiIsoAt
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Connected exact colimits of matrix cyclic totals

For a commutative ring k and a possibly noncommutative unital k-algebra A, the
positive-size diagram sends r to the cyclic total of Mat_(r+1)(A). Its maps are
the actual top-left zero extensions, which are multiplicative but generally
nonunital. All complexes are transported by the native module-carrier lift to
height H = max(u,v,t), with an independent extra height t.

The generalized traces form a map from this diagram to the constant lifted
cyclic total of A. For G : J → ℕ, they therefore define a trace on the colimit
of G's matrix stages. When J is connected and its module colimits are exact,
the stable trace induces an isomorphism on every homology object. This follows
from the proved finite cyclic Morita quasi-isomorphisms and the canonical
homology-of-exact-colimits comparison.

Stage injections, changes of the size diagram and entrywise algebra maps are
identified with their actual chain and homology maps. The object and morphism
universes of J are independent of the ground ring, algebra and carrier height.
No flatness of A over k or stable-homology comparison is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v t j j'

namespace ModuleCat.Algebra.Hochschild.Matrix.StableCyclicMorita

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- Native total of the cyclic bicomplex after the independent module-carrier lift. -/
abbrev cyclicComplexAt : ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  ((((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (NonUnital.cyclicBicomplex k A)).total (ComplexShape.down ℕ)

/-- The positive matrix stage of size r+1, at independent carrier height t. -/
abbrev finiteComplexAt (r : ℕ) : ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  cyclicComplexAt.{u, v, t} k (Matrix (Fin (r + 1)) (Fin (r + 1)) A)

/-- The finite transition is totalization of the native lifted zero-extension bicomplex map. -/
def finiteTransitionAt {r s : ℕ} (h : r ≤ s) :
    finiteComplexAt.{u, v, t} k A r ⟶ finiteComplexAt.{u, v, t} k A s :=
  HomologicalComplex₂.total.map
    ((((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (NonUnital.cyclicBicomplexHom
          (Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h))))
    (ComplexShape.down ℕ)

/-- Zero extension at equal positive sizes induces the identity cyclic chain map. -/
theorem finite_transition_self (r : ℕ) :
    finiteTransitionAt.{u, v, t} k A (le_rfl : r ≤ r) =
      𝟙 (finiteComplexAt.{u, v, t} k A r) := by
  let L := ((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  have hz : Matrix.zeroExtendAlgHom (k := k) (A := A)
      (Nat.succ_le_succ (le_rfl : r ≤ r)) =
      NonUnitalAlgHom.id k (Matrix (Fin (r + 1)) (Fin (r + 1)) A) := by
    ext X : 1
    exact Matrix.zeroExtend_self X
  change HomologicalComplex₂.total.map (L.map _) (ComplexShape.down ℕ) = 𝟙 _
  rw [hz, NonUnital.cyclicBicomplexHom_id, L.map_id]
  exact HomologicalComplex₂.total.map_id _ (ComplexShape.down ℕ)

/-- Positive-size zero extension preserves composition of the actual cyclic chain maps. -/
theorem finite_transition_comp {r s q : ℕ} (h : r ≤ s) (h' : s ≤ q) :
    finiteTransitionAt.{u, v, t} k A h ≫ finiteTransitionAt.{u, v, t} k A h' =
      finiteTransitionAt.{u, v, t} k A (h.trans h') := by
  let L := ((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let f := Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h)
  let g := Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h')
  have hz : g.comp f =
      Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ (h.trans h')) := by
    ext X : 1
    exact Matrix.zeroExtend_comp (Nat.succ_le_succ h) (Nat.succ_le_succ h') X
  change HomologicalComplex₂.total.map (L.map (NonUnital.cyclicBicomplexHom f))
      (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (L.map (NonUnital.cyclicBicomplexHom g))
        (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map (L.map (NonUnital.cyclicBicomplexHom _))
      (ComplexShape.down ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← L.map_comp,
    ← NonUnital.cyclicBicomplexHom_comp, hz]

/-- The matrix cyclic diagram has only positive sizes and actual zero-padding transitions. -/
def finiteDiagramAt : ℕ ⥤ ChainComplex (ModuleCat.{max u v t} k) ℕ where
  obj r := finiteComplexAt.{u, v, t} k A r
  map h := finiteTransitionAt.{u, v, t} k A (leOfHom h)
  map_id r := finite_transition_self.{u, v, t} k A r
  map_comp f g := (finite_transition_comp.{u, v, t} k A (leOfHom f) (leOfHom g)).symm

/-- Lifted generalized trace on the actual total of the size-(r+1) cyclic bicomplex. -/
def finiteTraceAt (r : ℕ) :
    finiteComplexAt.{u, v, t} k A r ⟶ cyclicComplexAt.{u, v, t} k A :=
  cyclicTotalTraceAtHeight.{u, v, t} k A (r + 1)

/-- Every positive finite-stage trace is a quasi-isomorphism at the independent lift height. -/
theorem finite_trace_quasiIso (r : ℕ) : QuasiIso (finiteTraceAt.{u, v, t} k A r) := by
  exact cyclicTotalTraceAtHeight_quasiIso k A (r + 1) 0

/-- Generalized trace is unchanged by a positive matrix-size transition. -/
@[reassoc]
theorem finite_transition_comp_trace {r s : ℕ} (h : r ≤ s) :
    finiteTransitionAt.{u, v, t} k A h ≫ finiteTraceAt.{u, v, t} k A s =
      finiteTraceAt.{u, v, t} k A r := by
  let L := ((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  change HomologicalComplex₂.total.map (L.map _) (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (L.map _) (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map (L.map _) (ComplexShape.down ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← L.map_comp,
    cyclicBicomplex_zeroExtend_trace]

/-- The compatible finite cyclic traces form a natural transformation to a constant complex. -/
def traceNatAt : finiteDiagramAt.{u, v, t} k A ⟶
    (Functor.const ℕ).obj (cyclicComplexAt.{u, v, t} k A) where
  app r := finiteTraceAt.{u, v, t} k A r
  naturality := by
    intro r s h
    change finiteTransitionAt.{u, v, t} k A (leOfHom h) ≫
        finiteTraceAt.{u, v, t} k A s = finiteTraceAt.{u, v, t} k A r ≫ 𝟙 _
    rw [Category.comp_id]
    exact finite_transition_comp_trace.{u, v, t} k A (leOfHom h)

variable {J : Type j} [Category.{j'} J]

/-- Homology of every finite stage is naturally the constant lifted cyclic homology.
 Connectedness or colimit exactness is not needed for this stagewise statement. -/
def traceHomologyNatIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    (G ⋙ finiteDiagramAt.{u, v, t} k A) ⋙
        homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n ≅
      (Functor.const J).obj ((cyclicComplexAt.{u, v, t} k A).homology n) :=
  (HomologicalComplex.homologyNatIsoOfQuasiIsoAt
    (Functor.whiskerLeft G (traceNatAt.{u, v, t} k A)) n (fun r => by
      letI : QuasiIso (finiteTraceAt.{u, v, t} k A (G.obj r)) :=
        finite_trace_quasiIso.{u, v, t} k A (G.obj r)
      change QuasiIsoAt (finiteTraceAt.{u, v, t} k A (G.obj r)) n
      infer_instance)) ≪≫
    Functor.constComp J (cyclicComplexAt.{u, v, t} k A)
      (homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n)

@[simp]
theorem trace_homology_nat_iso_hom_app (G : J ⥤ ℕ) (n : ℕ) (r : J) :
    (traceHomologyNatIsoAt.{u, v, t} k A G n).hom.app r =
      homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n := by
  change homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n ≫ 𝟙 _ = _
  exact Category.comp_id _

variable [HasColimitsOfShape J (ModuleCat.{max u v t} k)]

/-- The stable cyclic model is a colimit of actual positive finite matrix totals. -/
abbrev stableComplexAt (G : J ⥤ ℕ) : ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  colimit (G ⋙ finiteDiagramAt.{u, v, t} k A)

private def traceCoconeAt (G : J ⥤ ℕ) : Cocone (G ⋙ finiteDiagramAt.{u, v, t} k A) where
  pt := cyclicComplexAt.{u, v, t} k A
  ι := Functor.whiskerLeft G (traceNatAt.{u, v, t} k A)

/-- The colimit trace is induced by the compatible generalized traces on the finite stages. -/
def stableTraceAt (G : J ⥤ ℕ) :
    stableComplexAt.{u, v, t} k A G ⟶ cyclicComplexAt.{u, v, t} k A :=
  colimit.desc _ (traceCoconeAt.{u, v, t} k A G)

/-- Composing a stage injection with stable trace gives that stage's generalized trace. -/
@[reassoc]
theorem ι_stable_trace (G : J ⥤ ℕ) (r : J) :
    colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r ≫
        stableTraceAt.{u, v, t} k A G = finiteTraceAt.{u, v, t} k A (G.obj r) :=
  colimit.ι_desc (traceCoconeAt.{u, v, t} k A G) r

/-- The universal property determines stable trace uniquely from its genuine finite-stage maps. -/
theorem stable_trace_unique (G : J ⥤ ℕ)
    (f : stableComplexAt.{u, v, t} k A G ⟶ cyclicComplexAt.{u, v, t} k A)
    (hf : ∀ r : J, colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r ≫ f =
      finiteTraceAt.{u, v, t} k A (G.obj r)) :
    f = stableTraceAt.{u, v, t} k A G := by
  apply colimit.hom_ext
  intro r
  rw [hf, ι_stable_trace]

/-- A transformation of size diagrams induces the actual zero-extension map on colimits. -/
def stableMapAt {G G' : J ⥤ ℕ} (τ : G ⟶ G') :
    stableComplexAt.{u, v, t} k A G ⟶ stableComplexAt.{u, v, t} k A G' :=
  colimMap (Functor.whiskerRight τ (finiteDiagramAt.{u, v, t} k A))

/-- The colimit map follows each diagram component by its actual finite zero extension. -/
@[reassoc]
theorem ι_stable_map {G G' : J ⥤ ℕ} (τ : G ⟶ G') (r : J) :
    colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r ≫
        stableMapAt.{u, v, t} k A τ =
      finiteTransitionAt.{u, v, t} k A (leOfHom (τ.app r)) ≫
        colimit.ι (G' ⋙ finiteDiagramAt.{u, v, t} k A) r := by
  exact ι_colimMap (Functor.whiskerRight τ (finiteDiagramAt.{u, v, t} k A)) r

/-- Changing the positive size diagram preserves the actual stable trace. -/
@[reassoc]
theorem stable_map_comp_trace {G G' : J ⥤ ℕ} (τ : G ⟶ G') :
    stableMapAt.{u, v, t} k A τ ≫ stableTraceAt.{u, v, t} k A G' =
      stableTraceAt.{u, v, t} k A G := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_map_assoc, ι_stable_trace, ι_stable_trace]
  exact finite_transition_comp_trace.{u, v, t} k A (leOfHom (τ.app r))

/-- The actual colimit map of the identity size transformation is the identity. -/
theorem stable_map_id (G : J ⥤ ℕ) :
    stableMapAt.{u, v, t} k A (𝟙 G) = 𝟙 (stableComplexAt.{u, v, t} k A G) := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_map, Category.comp_id]
  change finiteTransitionAt.{u, v, t} k A (le_rfl : G.obj r ≤ G.obj r) ≫ _ = _
  rw [finite_transition_self, Category.id_comp]

/-- Stable size maps preserve the composition of actual positive-size transformations. -/
theorem stable_map_comp {G G' G'' : J ⥤ ℕ} (τ : G ⟶ G') (σ : G' ⟶ G'') :
    stableMapAt.{u, v, t} k A τ ≫ stableMapAt.{u, v, t} k A σ =
      stableMapAt.{u, v, t} k A (τ ≫ σ) := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_map_assoc, ι_stable_map, ι_stable_map]
  change finiteTransitionAt.{u, v, t} k A (leOfHom (τ.app r)) ≫
      (finiteTransitionAt.{u, v, t} k A (leOfHom (σ.app r)) ≫ _) =
    finiteTransitionAt.{u, v, t} k A
      ((leOfHom (τ.app r)).trans (leOfHom (σ.app r))) ≫ _
  rw [← Category.assoc, finite_transition_comp]

section ExactConnected

variable [IsConnected J] [HasExactColimitsOfShape J (ModuleCat.{max u v t} k)]

/-- Connected exact colimits of positive matrix cyclic totals have the cyclic homology of A.
 The comparison is derived from the finite trace quasi-isomorphisms and exact colimits. -/
def stableHomologyIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    (stableComplexAt.{u, v, t} k A G).homology n ≅
      (cyclicComplexAt.{u, v, t} k A).homology n :=
  let K := G ⋙ finiteDiagramAt.{u, v, t} k A
  let H := homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n
  let X : ModuleCat.{max u v t} k := (cyclicComplexAt.{u, v, t} k A).homology n
  let e : K ⋙ H ≅ (Functor.const J).obj X := traceHomologyNatIsoAt.{u, v, t} k A G n
  let c : ColimitCocone ((Functor.const J).obj X) :=
    ⟨constCocone J X, isColimitConstCocone J X⟩
  letI : HasColimit (K ⋙ H) :=
    HasColimitsOfShape.has_colimit (J := J) (C := ModuleCat.{max u v t} k) (K ⋙ H)
  letI : HasColimit ((Functor.const J).obj X) := HasColimit.mk c
  letI : PreservesFiniteLimits (colim (J := J) (C := ModuleCat.{max u v t} k)) :=
    HasExactColimitsOfShape.preservesFiniteLimits (J := J) (C := ModuleCat.{max u v t} k)
  letI : (colim (J := J) (C := ModuleCat.{max u v t} k)).PreservesHomology :=
    Functor.preservesHomologyOfExact (colim (J := J) (C := ModuleCat.{max u v t} k))
  homologyColimitIso (C := ModuleCat.{max u v t} k) K n ≪≫
    HasColimit.isoOfNatIso e ≪≫ colimit.isoColimitCocone c

/-- The stable homology isomorphism's forward map is homology of the actual stable trace. -/
@[simp]
theorem stable_homology_iso_hom (G : J ⥤ ℕ) (n : ℕ) :
    (stableHomologyIsoAt.{u, v, t} k A G n).hom =
      homologyMap (stableTraceAt.{u, v, t} k A G) n := by
  let K := G ⋙ finiteDiagramAt.{u, v, t} k A
  let H := homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n
  let X : ModuleCat.{max u v t} k := (cyclicComplexAt.{u, v, t} k A).homology n
  let e : K ⋙ H ≅ (Functor.const J).obj X := traceHomologyNatIsoAt.{u, v, t} k A G n
  let c : ColimitCocone ((Functor.const J).obj X) :=
    ⟨constCocone J X, isColimitConstCocone J X⟩
  letI : HasColimit (K ⋙ H) :=
    HasColimitsOfShape.has_colimit (J := J) (C := ModuleCat.{max u v t} k) (K ⋙ H)
  letI : HasColimit ((Functor.const J).obj X) := HasColimit.mk c
  letI : PreservesFiniteLimits (colim (J := J) (C := ModuleCat.{max u v t} k)) :=
    HasExactColimitsOfShape.preservesFiniteLimits (J := J) (C := ModuleCat.{max u v t} k)
  letI : (colim (J := J) (C := ModuleCat.{max u v t} k)).PreservesHomology :=
    Functor.preservesHomologyOfExact (colim (J := J) (C := ModuleCat.{max u v t} k))
  change (homologyColimitIso (C := ModuleCat.{max u v t} k) K n ≪≫
    HasColimit.isoOfNatIso e ≪≫ colimit.isoColimitCocone c).hom = _
  apply (cancel_epi (homologyColimitIso (C := ModuleCat.{max u v t} k) K n).inv).1
  simp only [Iso.trans_hom, Iso.inv_hom_id_assoc]
  apply colimit.hom_ext
  intro r
  have hl : colimit.ι (K ⋙ H) r ≫ (HasColimit.isoOfNatIso e).hom ≫
      (colimit.isoColimitCocone c).hom =
      homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n := by
    rw [HasColimit.ι_isoOfNatIso_hom_assoc, colimit.isoColimitCocone_ι_hom,
      constCocone_ι, NatTrans.id_app, Category.comp_id]
    exact trace_homology_nat_iso_hom_app.{u, v, t} k A G n r
  have hr : colimit.ι (K ⋙ H) r ≫
      (homologyColimitIso (C := ModuleCat.{max u v t} k) K n).inv ≫
      homologyMap (stableTraceAt.{u, v, t} k A G) n =
      homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n := by
    rw [← Category.assoc, ι_comp_homologyColimitIso_inv]
    change homologyMap (colimit.ι K r) n ≫
      homologyMap (stableTraceAt.{u, v, t} k A G) n = _
    rw [← homologyMap_comp, ι_stable_trace] <;> rfl
  exact hl.trans hr.symm

/-- The connected exact-colimit trace is a quasi-isomorphism, proved in every homology degree. -/
theorem stable_trace_quasiIso (G : J ⥤ ℕ) : QuasiIso (stableTraceAt.{u, v, t} k A G) where
  quasiIsoAt n := by
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).2
    rw [← stable_homology_iso_hom]
    infer_instance

/-- The actual homology of a stage injection is its finite trace followed by the
 inverse stable comparison. No representative is chosen through that inverse. -/
@[reassoc]
theorem homology_ι_comp_stable_iso (G : J ⥤ ℕ) (r : J) (n : ℕ) :
    homologyMap (colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r) n ≫
        (stableHomologyIsoAt.{u, v, t} k A G n).hom =
      homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n := by
  rw [stable_homology_iso_hom, ← homologyMap_comp, ι_stable_trace]

/-- Every stage injection is a quasi-isomorphism of the actual cyclic complexes. -/
theorem stage_injection_quasiIso (G : J ⥤ ℕ) (r : J) :
    QuasiIso (colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r) := by
  letI : QuasiIso (stableTraceAt.{u, v, t} k A G) := stable_trace_quasiIso k A G
  letI : QuasiIso (colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r ≫
      stableTraceAt.{u, v, t} k A G) := by
    rw [ι_stable_trace]
    exact finite_trace_quasiIso k A (G.obj r)
  exact quasiIso_of_comp_right
    (colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r) (stableTraceAt.{u, v, t} k A G)

/-- Every change of positive size diagram induces a quasi-isomorphism on the stable totals. -/
theorem stable_map_quasiIso {G G' : J ⥤ ℕ} (τ : G ⟶ G') :
    QuasiIso (stableMapAt.{u, v, t} k A τ) := by
  letI : QuasiIso (stableTraceAt.{u, v, t} k A G') := stable_trace_quasiIso k A G'
  letI : QuasiIso (stableMapAt.{u, v, t} k A τ ≫ stableTraceAt.{u, v, t} k A G') := by
    rw [stable_map_comp_trace]
    exact stable_trace_quasiIso k A G
  exact quasiIso_of_comp_right (stableMapAt.{u, v, t} k A τ)
    (stableTraceAt.{u, v, t} k A G')

/-- The earned stable cyclic homology comparison is natural for changes of size diagram. -/
@[reassoc]
theorem stable_homology_iso_naturality {G G' : J ⥤ ℕ} (τ : G ⟶ G') (n : ℕ) :
    homologyMap (stableMapAt.{u, v, t} k A τ) n ≫
        (stableHomologyIsoAt.{u, v, t} k A G' n).hom =
      (stableHomologyIsoAt.{u, v, t} k A G n).hom := by
  rw [stable_homology_iso_hom, stable_homology_iso_hom,
    ← homologyMap_comp, stable_map_comp_trace]

/-- Inverses of the earned stable comparisons satisfy the same naturality square. -/
@[reassoc]
theorem stable_homology_iso_inv_naturality {G G' : J ⥤ ℕ} (τ : G ⟶ G') (n : ℕ) :
    (stableHomologyIsoAt.{u, v, t} k A G n).inv ≫
        homologyMap (stableMapAt.{u, v, t} k A τ) n =
      (stableHomologyIsoAt.{u, v, t} k A G' n).inv := by
  apply (cancel_mono (stableHomologyIsoAt.{u, v, t} k A G' n).hom).1
  rw [Category.assoc, stable_homology_iso_naturality, Iso.inv_hom_id, Iso.inv_hom_id]

/-- The stable comparison identifies the colimit homology with the actual cyclic
 homology of A, transported to the independent native module-carrier height. -/
def stableCyclicHomologyIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    (stableComplexAt.{u, v, t} k A G).homology n ≅
      (ModuleCat.uliftFunctor.{t, max u v} k).obj (NonUnital.cyclicHomology k A n) :=
  stableHomologyIsoAt.{u, v, t} k A G n ≪≫
    (NonUnital.cyclicHomologyLiftIso.{t} k A n).symm

/-- The actual stable cyclic comparison is homology of trace followed by the
 canonical native lift/homology comparison. -/
@[simp]
theorem stable_cyclic_homology_iso_hom (G : J ⥤ ℕ) (n : ℕ) :
    (stableCyclicHomologyIsoAt.{u, v, t} k A G n).hom =
      homologyMap (stableTraceAt.{u, v, t} k A G) n ≫
        (NonUnital.cyclicHomologyLiftIso.{t} k A n).inv := by
  rw [stableCyclicHomologyIsoAt, Iso.trans_hom, stable_homology_iso_hom] <;> rfl

/-- A genuine stage class is traced into lifted HC_n(A/k) by the finite trace,
 regardless of the stage through which it entered the colimit. -/
@[reassoc]
theorem homology_ι_comp_stable_cyclic_iso (G : J ⥤ ℕ) (r : J) (n : ℕ) :
    homologyMap (colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) r) n ≫
        (stableCyclicHomologyIsoAt.{u, v, t} k A G n).hom =
      homologyMap (finiteTraceAt.{u, v, t} k A (G.obj r)) n ≫
        (NonUnital.cyclicHomologyLiftIso.{t} k A n).inv := by
  rw [stable_cyclic_homology_iso_hom, ← Category.assoc,
    ← homologyMap_comp, ι_stable_trace]

/-- Changes of the positive size diagram preserve the comparison to actual cyclic homology. -/
@[reassoc]
theorem stable_cyclic_homology_iso_naturality {G G' : J ⥤ ℕ} (τ : G ⟶ G') (n : ℕ) :
    homologyMap (stableMapAt.{u, v, t} k A τ) n ≫
        (stableCyclicHomologyIsoAt.{u, v, t} k A G' n).hom =
      (stableCyclicHomologyIsoAt.{u, v, t} k A G n).hom := by
  rw [stable_cyclic_homology_iso_hom, stable_cyclic_homology_iso_hom,
    ← Category.assoc, ← homologyMap_comp, stable_map_comp_trace]

end ExactConnected

section CoefficientNaturality

universe w

variable {B : Type w} [Ring B] [Algebra k B]

/-- The existing cyclic coefficient map between independent algebra-carrier worlds,
 with every object placed at the common extra height max(u,v,w,t). -/
abbrev coefficientMapAt (f : A →ₐ[k] B) :
    cyclicComplexAt.{u, v, max u v w t} k A ⟶
      cyclicComplexAt.{u, w, max u v w t} k B :=
  NonUnital.cyclicTotalMapAtHeight.{u, v, w, t} f.toNonUnitalAlgHom

private theorem coefficient_bicomplex_zero_extension (f : A →ₐ[k] B)
    {r s : ℕ} (h : r ≤ s) :
    let UA := ModuleCat.uliftFunctor.{max u v w t, max u v} k
    let UB := ModuleCat.uliftFunctor.{max u v w t, max u w} k
    let LA := (UA.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
      (ComplexShape.down ℕ)
    let LB := (UB.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
      (ComplexShape.down ℕ)
    LA.map (NonUnital.cyclicBicomplexHom
        (Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h))) ≫
        NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
          (f.mapMatrix (m := Fin (s + 1))).toNonUnitalAlgHom =
      NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
          (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom ≫
        LB.map (NonUnital.cyclicBicomplexHom
          (Matrix.zeroExtendAlgHom (k := k) (A := B) (Nat.succ_le_succ h))) := by
  let UA := ModuleCat.uliftFunctor.{max u v w t, max u v} k
  let UB := ModuleCat.uliftFunctor.{max u v w t, max u w} k
  let ZA := ((UA.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).map (NonUnital.cyclicBicomplexHom
      (Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h)))
  let ZB := ((UB.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).map (NonUnital.cyclicBicomplexHom
      (Matrix.zeroExtendAlgHom (k := k) (A := B) (Nat.succ_le_succ h)))
  let zA := Matrix.zeroExtendLinear (k := k) (A := A) (Nat.succ_le_succ h)
  let zB := Matrix.zeroExtendLinear (k := k) (A := B) (Nat.succ_le_succ h)
  let fr := (f.mapMatrix (m := Fin (r + 1))).toLinearMap
  let fs := (f.mapMatrix (m := Fin (s + 1))).toLinearMap
  have hz : zB.comp fr = fs.comp zA := by
    ext X i l
    change (Matrix.zeroExtend (Nat.succ_le_succ h) (X.map f)) i l =
      f (Matrix.zeroExtend (Nat.succ_le_succ h) X i l)
    by_cases hi : i.val < r + 1 <;> by_cases hl : l.val < r + 1 <;>
      simp only [Matrix.zeroExtend_apply, hi, hl, ↓reduceDIte, Matrix.map_apply, map_zero]
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  have hA : (ZA.f p).f q = UA.map (ModuleCat.ofHom (TensorPower.consLevelMap zA q)) := by
    change UA.map (((NonUnital.cyclicBicomplexHom _).f p).f q) = _
    rw [NonUnital.cyclicBicomplexHom_f_f] <;> rfl
  have hB : (ZB.f p).f q = UB.map (ModuleCat.ofHom (TensorPower.consLevelMap zB q)) := by
    change UB.map (((NonUnital.cyclicBicomplexHom _).f p).f q) = _
    rw [NonUnital.cyclicBicomplexHom_f_f] <;> rfl
  change (ZA.f p).f q ≫ _ = _ ≫ (ZB.f p).f q
  rw [hA, hB]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change (((NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
      (f.mapMatrix (m := Fin (s + 1))).toNonUnitalAlgHom).f p).f q).hom
      (ULift.up (TensorPower.consLevelMap zA q x)) =
    ULift.up (TensorPower.consLevelMap zB q
      ((((NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
        (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom).f p).f q).hom
          (ULift.up x)).down)
  rw [NonUnital.cyclicBicomplexMapAtHeight_f_f_up,
    NonUnital.cyclicBicomplexMapAtHeight_f_f_up]
  apply ULift.ext
  change TensorPower.consLevelMap fs q (TensorPower.consLevelMap zA q x) =
    TensorPower.consLevelMap zB q (TensorPower.consLevelMap fr q x)
  calc
    _ = TensorPower.consLevelMap (fs.comp zA) q x :=
      LinearMap.congr_fun (TensorPower.consLevelMap_comp zA fs q) x
    _ = TensorPower.consLevelMap (zB.comp fr) q x :=
      congrArg (fun g => TensorPower.consLevelMap g q x) hz.symm
    _ = _ := (LinearMap.congr_fun (TensorPower.consLevelMap_comp fr zB q) x).symm

/-- Entrywise coefficient maps form a natural transformation of the positive matrix diagrams.
 The algebra carrier worlds v,w and the extra carrier height t remain independent. -/
def coefficientNatAt (f : A →ₐ[k] B) :
    finiteDiagramAt.{u, v, max u v w t} k A ⟶
      finiteDiagramAt.{u, w, max u v w t} k B where
  app r := coefficientMapAt.{u, v, t, w} k (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (f.mapMatrix (m := Fin (r + 1)))
  naturality := by
    intro r s h
    change HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) ≫
        HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) =
      HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) ≫
        HomologicalComplex₂.total.map _ (ComplexShape.down ℕ)
    rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
    exact congrArg (fun g => HomologicalComplex₂.total.map g (ComplexShape.down ℕ))
      (coefficient_bicomplex_zero_extension.{u, v, t, w} k A f (leOfHom h))

private theorem coefficient_bicomplex_trace (f : A →ₐ[k] B) (r : ℕ) :
    NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
        (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicBicomplexTraceAtHeight.{u, w, max u v w t} k B r =
      cyclicBicomplexTraceAtHeight.{u, v, max u v w t} k A r ≫
        NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t} f.toNonUnitalAlgHom := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change (((cyclicBicomplexTraceAtHeight.{u, w, max u v w t} k B r).f p).f q).hom
      ((((NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t}
        (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom).f p).f q).hom (ULift.up x)) =
    (((NonUnital.cyclicBicomplexMapAtHeight.{u, v, w, t} f.toNonUnitalAlgHom).f p).f q).hom
      ((((cyclicBicomplexTraceAtHeight.{u, v, max u v w t} k A r).f p).f q).hom
        (ULift.up x))
  rw [NonUnital.cyclicBicomplexMapAtHeight_f_f_up,
    cyclicBicomplexTraceAtHeight_f_f_up, cyclicBicomplexTraceAtHeight_f_f_up,
    NonUnital.cyclicBicomplexMapAtHeight_f_f_up]
  apply ULift.ext
  exact (LinearMap.congr_fun
    (generalizedTrace_naturality k (Fin r) q f.toLinearMap f.toLinearMap) x).symm

/-- Generalized trace commutes with the coefficient map at every positive matrix stage. -/
@[reassoc]
theorem coefficient_map_comp_trace (f : A →ₐ[k] B) (r : ℕ) :
    (coefficientNatAt.{u, v, t, w} k A f).app r ≫
        finiteTraceAt.{u, w, max u v w t} k B r =
      finiteTraceAt.{u, v, max u v w t} k A r ≫ coefficientMapAt.{u, v, t, w} k A f := by
  change HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map _ (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map _ (ComplexShape.down ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
  exact congrArg (fun g => HomologicalComplex₂.total.map g (ComplexShape.down ℕ))
    (coefficient_bicomplex_trace.{u, v, t, w} k A f (r + 1))

variable [HasColimitsOfShape J (ModuleCat.{max u v w t} k)]

/-- The actual entrywise coefficient maps induce a map of the stable cyclic totals. -/
def stableCoefficientMapAt (f : A →ₐ[k] B) (G : J ⥤ ℕ) :
    stableComplexAt.{u, v, max u v w t} k A G ⟶
      stableComplexAt.{u, w, max u v w t} k B G :=
  colimMap (Functor.whiskerLeft G (coefficientNatAt.{u, v, t, w} k A f))

/-- On each genuine colimit leg, stable coefficient transport is the finite coefficient map. -/
@[reassoc]
theorem ι_stable_coefficient_map (f : A →ₐ[k] B) (G : J ⥤ ℕ) (r : J) :
    colimit.ι (G ⋙ finiteDiagramAt.{u, v, max u v w t} k A) r ≫
        stableCoefficientMapAt.{u, v, t, w} k A f G =
      (coefficientNatAt.{u, v, t, w} k A f).app (G.obj r) ≫
        colimit.ι (G ⋙ finiteDiagramAt.{u, w, max u v w t} k B) r :=
  ι_colimMap (Functor.whiskerLeft G (coefficientNatAt.{u, v, t, w} k A f)) r

/-- Stable trace is natural for unital coefficient maps between independent carrier worlds. -/
@[reassoc]
theorem stable_coefficient_map_comp_trace (f : A →ₐ[k] B) (G : J ⥤ ℕ) :
    stableCoefficientMapAt.{u, v, t, w} k A f G ≫
        stableTraceAt.{u, w, max u v w t} k B G =
      stableTraceAt.{u, v, max u v w t} k A G ≫ coefficientMapAt.{u, v, t, w} k A f := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_coefficient_map_assoc, ι_stable_trace, ← Category.assoc, ι_stable_trace]
  exact coefficient_map_comp_trace.{u, v, t, w} k A f (G.obj r)

/-- Coefficient transport commutes with a genuine change of the positive-size diagram. -/
@[reassoc]
theorem stable_size_coefficient_naturality (f : A →ₐ[k] B)
    {G G' : J ⥤ ℕ} (τ : G ⟶ G') :
    stableMapAt.{u, v, max u v w t} k A τ ≫
        stableCoefficientMapAt.{u, v, t, w} k A f G' =
      stableCoefficientMapAt.{u, v, t, w} k A f G ≫
        stableMapAt.{u, w, max u v w t} k B τ := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_map_assoc, ι_stable_coefficient_map, ι_stable_coefficient_map_assoc,
    ι_stable_map, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun g => g ≫
      colimit.ι (G' ⋙ finiteDiagramAt.{u, w, max u v w t} k B) r)
    ((coefficientNatAt.{u, v, t, w} k A f).naturality (τ.app r))

variable [IsConnected J] [HasExactColimitsOfShape J (ModuleCat.{max u v w t} k)]

/-- The earned stable homology comparisons are natural for the actual coefficient maps. -/
@[reassoc]
theorem stable_homology_iso_coefficient_naturality (f : A →ₐ[k] B) (G : J ⥤ ℕ) (n : ℕ) :
    homologyMap (stableCoefficientMapAt.{u, v, t, w} k A f G) n ≫
        (stableHomologyIsoAt.{u, w, max u v w t} k B G n).hom =
      (stableHomologyIsoAt.{u, v, max u v w t} k A G n).hom ≫
        homologyMap (coefficientMapAt.{u, v, t, w} k A f) n := by
  rw [stable_homology_iso_hom, stable_homology_iso_hom, ← homologyMap_comp,
    ← homologyMap_comp, stable_coefficient_map_comp_trace]

/-- The inverse stable homology comparisons preserve actual coefficient transport as well. -/
@[reassoc]
theorem stable_homology_iso_coefficient_inv_naturality
    (f : A →ₐ[k] B) (G : J ⥤ ℕ) (n : ℕ) :
    (stableHomologyIsoAt.{u, v, max u v w t} k A G n).inv ≫
        homologyMap (stableCoefficientMapAt.{u, v, t, w} k A f G) n =
      homologyMap (coefficientMapAt.{u, v, t, w} k A f) n ≫
        (stableHomologyIsoAt.{u, w, max u v w t} k B G n).inv := by
  apply (cancel_mono (stableHomologyIsoAt.{u, w, max u v w t} k B G n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [stable_homology_iso_coefficient_naturality, Iso.inv_hom_id_assoc]

/-- The stable comparison to actual lifted cyclic homology is coefficient-natural.
 The right side uses the existing common-height cyclic homology map. -/
@[reassoc]
theorem stable_cyclic_iso_coefficient_naturality (f : A →ₐ[k] B) (G : J ⥤ ℕ) (n : ℕ) :
    homologyMap (stableCoefficientMapAt.{u, v, t, w} k A f G) n ≫
        (stableCyclicHomologyIsoAt.{u, w, max u v w t} k B G n).hom =
      (stableCyclicHomologyIsoAt.{u, v, max u v w t} k A G n).hom ≫
        NonUnital.cyclicHomologyMapAtHeight.{u, v, w, t} f.toNonUnitalAlgHom n := by
  let eA := NonUnital.cyclicHomologyLiftIso.{max u v w t} k A n
  let eB := NonUnital.cyclicHomologyLiftIso.{max u v w t} k B n
  apply (cancel_mono eB.hom).1
  change homologyMap (stableCoefficientMapAt.{u, v, t, w} k A f G) n ≫
      ((stableHomologyIsoAt.{u, w, max u v w t} k B G n).hom ≫ eB.inv) ≫ eB.hom =
    ((stableHomologyIsoAt.{u, v, max u v w t} k A G n).hom ≫ eA.inv) ≫
      NonUnital.cyclicHomologyMapAtHeight.{u, v, w, t} f.toNonUnitalAlgHom n ≫ eB.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [NonUnital.cyclicHomologyMapAtHeight_lift, ← Category.assoc, Iso.inv_hom_id_assoc]
  exact stable_homology_iso_coefficient_naturality.{u, v, t, w} k A f G n

end CoefficientNaturality

section Reindexing

universe i i'

variable {I : Type i} [Category.{i'} I]
  [HasColimitsOfShape I (ModuleCat.{max u v t} k)]

/-- A change of indexing category gives the canonical map of the actual matrix colimits. -/
def stableReindexAt (G : J ⥤ ℕ) (F : I ⥤ J) :
    stableComplexAt.{u, v, t} k A (F ⋙ G) ⟶ stableComplexAt.{u, v, t} k A G :=
  colimit.pre (G ⋙ finiteDiagramAt.{u, v, t} k A) F

/-- Reindexing follows a genuine diagram injection into the original colimit. -/
@[reassoc]
theorem ι_stable_reindex (G : J ⥤ ℕ) (F : I ⥤ J) (r : I) :
    colimit.ι ((F ⋙ G) ⋙ finiteDiagramAt.{u, v, t} k A) r ≫
        stableReindexAt.{u, v, t} k A G F =
      colimit.ι (G ⋙ finiteDiagramAt.{u, v, t} k A) (F.obj r) :=
  colimit.ι_pre (G ⋙ finiteDiagramAt.{u, v, t} k A) F r

/-- Stable generalized trace commutes with the canonical reindexing map. -/
@[reassoc]
theorem stable_reindex_comp_trace (G : J ⥤ ℕ) (F : I ⥤ J) :
    stableReindexAt.{u, v, t} k A G F ≫ stableTraceAt.{u, v, t} k A G =
      stableTraceAt.{u, v, t} k A (F ⋙ G) := by
  apply colimit.hom_ext
  intro r
  rw [ι_stable_reindex_assoc, ι_stable_trace, ι_stable_trace] <;> rfl

variable [IsConnected I] [IsConnected J]
  [HasExactColimitsOfShape I (ModuleCat.{max u v t} k)]
  [HasExactColimitsOfShape J (ModuleCat.{max u v t} k)]

/-- Connected exact reindexings preserve the stable cyclic quasi-isomorphism.
 No cofinality hypothesis is needed: both colimits have the same proved trace comparison. -/
theorem stable_reindex_quasiIso (G : J ⥤ ℕ) (F : I ⥤ J) :
    QuasiIso (stableReindexAt.{u, v, t} k A G F) := by
  letI : QuasiIso (stableTraceAt.{u, v, t} k A G) := stable_trace_quasiIso k A G
  letI : QuasiIso (stableReindexAt.{u, v, t} k A G F ≫
      stableTraceAt.{u, v, t} k A G) := by
    rw [stable_reindex_comp_trace]
    exact stable_trace_quasiIso k A (F ⋙ G)
  exact quasiIso_of_comp_right (stableReindexAt.{u, v, t} k A G F)
    (stableTraceAt.{u, v, t} k A G)

/-- The stable homology comparison identifies canonical reindexing with the identity. -/
@[reassoc]
theorem stable_homology_iso_reindex (G : J ⥤ ℕ) (F : I ⥤ J) (n : ℕ) :
    homologyMap (stableReindexAt.{u, v, t} k A G F) n ≫
        (stableHomologyIsoAt.{u, v, t} k A G n).hom =
      (stableHomologyIsoAt.{u, v, t} k A (F ⋙ G) n).hom := by
  rw [stable_homology_iso_hom, stable_homology_iso_hom,
    ← homologyMap_comp, stable_reindex_comp_trace]

/-- Reindexing also preserves the comparison with the actual native lifted cyclic homology. -/
@[reassoc]
theorem stable_cyclic_iso_reindex (G : J ⥤ ℕ) (F : I ⥤ J) (n : ℕ) :
    homologyMap (stableReindexAt.{u, v, t} k A G F) n ≫
        (stableCyclicHomologyIsoAt.{u, v, t} k A G n).hom =
      (stableCyclicHomologyIsoAt.{u, v, t} k A (F ⋙ G) n).hom := by
  rw [stable_cyclic_homology_iso_hom, stable_cyclic_homology_iso_hom,
    ← Category.assoc, ← homologyMap_comp, stable_reindex_comp_trace]

end Reindexing

end ModuleCat.Algebra.Hochschild.Matrix.StableCyclicMorita
