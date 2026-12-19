/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SingularCohomology.PairSequence
public import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Relative degree-zero cohomology and components missed by the subspace -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology
namespace AlgebraicTopology.ComponentSupport
universe u
variable (G : AddCommGrpCat.{u})

private def proj (X : TopCat.{u}) :=
  let K := singularIntegralChainFunctor.obj X
  K.pOpcycles 0 ≫ K.isoHomologyι₀.inv

private def repr₀ (X : TopCat.{u}) :=
  let L := (singularCochainComplexFunctor G).obj (op X)
  L.isoHomologyπ₀.inv ≫ L.iCycles 0

private lemma repr_inv (X : TopCat.{u}) (f : singularIntegralHomology 0 X ⟶ G) :
    (repr₀ G X) ((singularCohomologyZeroIsoHom G X).inv f) = proj X ≫ f := by
  let L := (singularCochainComplexFunctor G).obj (op X)
  let S := L.sc' 0 0 1
  let c : S.g.hom.ker := ((singularCohomologyZeroIsoKernel G X).hom
    ((singularCohomologyZeroIsoHom G X).inv f))
  have fac : c.val = proj X ≫ f := by
    change (((singularCohomologyZeroIsoKernel G X).hom
      ((singularCohomologyZeroIsoKernel G X).inv _)) : S.g.hom.ker).val = _
    rw [Iso.inv_hom_id_apply]; rfl
  rw [← fac, ← S.abCyclesIso_inv_apply_iCycles c]
  change _ = S.iCycles (S.abCyclesIso.inv (S.abCyclesIso.hom _))
  rw [Iso.hom_inv_id_apply]
  let z := L.isoHomologyπ₀.inv ((singularCohomologyZeroIsoHom G X).inv f)
  exact (ConcreteCategory.congr_hom (L.cyclesIsoSc'_hom_iCycles 0 0 1 (by simp) (by simp)) z).symm

private lemma dual_naturality {X Y : TopCat.{u}} (f : X ⟶ Y)
    (a : (singularCohomologyFunctor G 0).obj (op Y)) :
    (singularCohomologyZeroIsoHom G X).hom ((singularCohomologyFunctor G 0).map f.op a) =
      (singularIntegralHomologyFunctor 0).map f ≫ (singularCohomologyZeroIsoHom G Y).hom a := by
  have hr (T : TopCat.{u}) (x : (singularCohomologyFunctor G 0).obj (op T)) :
      proj T ≫ (singularCohomologyZeroIsoHom G T).hom x = repr₀ G T x := by
    rw [← repr_inv, Iso.hom_inv_id_apply]
  let K := singularIntegralChainFunctor.map f
  let L := (singularCochainComplexFunctor G).map f.op
  have e : homologyMap L 0 ≫ repr₀ G X = repr₀ G Y ≫ L.f 0 := by
    simp only [repr₀, CochainComplex.isoHomologyπ₀_inv_naturality_assoc, cyclesMap_i,
      Category.assoc]
  have ep : Epi (proj X) := by unfold proj; infer_instance
  apply (cancel_epi (proj X)).mp
  rw [hr, ← Category.assoc]
  have hp : proj X ≫ (singularIntegralHomologyFunctor 0).map f = K.f 0 ≫ proj Y := by
    change (_ ≫ _) ≫ homologyMap K 0 = _ ≫ _
    simp only [proj, Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality,
      p_opcyclesMap_assoc]
  rw [hp, Category.assoc, hr]
  exact ConcreteCategory.congr_hom e a

private def componentEval (X : TopCat.{u}) :
    (singularIntegralHomology 0 X ⟶ G) ≃+ (ZerothHomotopy X → G) := by
  let Z := singularIntegralCoefficients.{u}
  let e := X.singularHomology₀Iso Z
  let ev := AddCommGrpCat.uliftZMultiplesAddEquiv G
  let j (q : ZerothHomotopy X) := Sigma.ι (fun _ : ZerothHomotopy X => Z) q ≫ e.inv
  exact { toFun := fun f q => ev (j q ≫ f)
          invFun := fun v => e.hom ≫ Sigma.desc (fun q => ev.symm (v q))
          left_inv := fun f => by
            apply (cancel_epi e.inv).mp; apply Sigma.hom_ext; intro q
            simp [j, Category.assoc]
          right_inv := fun v => by funext q; simp [j]
          map_add' := fun f g => by funext q; simp [Preadditive.comp_add] }

private def absolute (X : TopCat.{u}) :=
  (singularCohomologyZeroIsoHom G X).addCommGroupIsoToAddEquiv.trans (componentEval G X)

private lemma abs_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (a : (singularCohomologyFunctor G 0).obj (op Y)) (x : X) :
    absolute G X ((singularCohomologyFunctor G 0).map f.op a) (.mk x) =
      absolute G Y a (.mk (f x)) := by
  change (AddCommGrpCat.uliftZMultiplesAddEquiv G) (pointHomologyClass _ X x ≫
    (singularCohomologyZeroIsoHom G X).hom ((singularCohomologyFunctor G 0).map f.op a)) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv G) (pointHomologyClass _ Y (f x) ≫
        (singularCohomologyZeroIsoHom G Y).hom a)
  rw [dual_naturality, ← Category.assoc, pointHomologyClass_naturality]

/- The zero conditions use points of the subspace, not connected components or open subsets. -/
@[expose] def vanishing (P : TopPair.{u}) : AddSubgroup (ZerothHomotopy P.fst → G) :=
  (AddMonoidHom.mk' (fun v : ZerothHomotopy P.fst → G => fun x : P.snd =>
    v (.mk (P.map x))) (by intros; rfl)).ker

/-- **Relative zeroth cohomology records exactly the components missed by the subspace.**
For a pair $(X,A)$ and an abelian group $G$, inclusion of relative cochains identifies
$H^0(X,A;G)$ with the functions $\pi_0(X)\to G$ vanishing on every path component that
meets $A$. No continuity is required of the function on components. In particular $A$
need not be open or closed.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, pp. 198–200 (ordinary degree zero and the pair sequence), for the problem posed as an
exercise in §3.3, Exercise 20, p. 259. -/
def relative (P : TopPair.{u}) :
    ((relativeSingularCohomologyFunctor G 0).obj (op P) : Type u) ≃+ vanishing G P := by
  let S := (singularCochainPairSequence G).obj (op P)
  let inc := (homologyMap S.f 0).hom
  let res := (homologyMap S.g 0).hom
  let Φ := (absolute G P.fst).toAddMonoidHom.comp inc
  have h := singularCohomologyPair_exact G P 0
  have test (a : (singularCohomologyFunctor G 0).obj (op P.fst)) :
      absolute G P.fst a ∈ vanishing G P ↔ res a = 0 := by
    change (fun x : P.snd => absolute G P.fst a (.mk (P.map x))) = 0 ↔ _
    constructor
    · intro e; apply (absolute G P.snd).injective; rw [map_zero]; funext q
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
      exact (abs_map G P.map a x).trans (congrFun e x)
    · intro e; funext x; rw [← abs_map G P.map a x]
      change absolute G P.snd (res a) _ = 0; rw [e, map_zero]; rfl
  let lift := Φ.codRestrict (vanishing G P) (fun c => (test _).mpr ((h.1 _).mpr ⟨c, rfl⟩))
  refine AddEquiv.ofBijective lift ⟨fun a b e => h.2.2.2 ((absolute G P.fst).injective
    (congrArg Subtype.val e)), ?_⟩
  intro v
  let a := (absolute G P.fst).symm v.val
  have ha : absolute G P.fst a = v.val := (absolute G P.fst).apply_symm_apply _
  obtain ⟨c, hc⟩ := (h.1 a).mp ((test a).mp (ha ▸ v.property))
  exact ⟨c, Subtype.ext ((congrArg (absolute G P.fst) hc).trans ha)⟩

lemma relative_map {P Q : TopPair.{u}} (f : P ⟶ Q)
    (a : (relativeSingularCohomologyFunctor G 0 |>.obj (op Q))) (x : P.fst) :
    (relative G P ((relativeSingularCohomologyFunctor G 0).map f.op a)).val (.mk x) =
      (relative G Q a).val (.mk ((TopPair.Hom.fst f) x)) := by
  let S := singularCochainPairSequence G
  let c := S.map f.op
  have h : homologyMap c.τ₁ 0 ≫ homologyMap (S.obj (op P)).f 0 =
      homologyMap (S.obj (op Q)).f 0 ≫ homologyMap c.τ₂ 0 := by
    rw [← homologyMap_comp, ← homologyMap_comp, c.comm₁₂]
  change absolute G P.fst (homologyMap (S.obj (op P)).f 0 (homologyMap c.τ₁ 0 a)) _ = _
  have comm := ConcreteCategory.congr_hom h a
  rw [show homologyMap (S.obj (op P)).f 0 (homologyMap c.τ₁ 0 a) =
    homologyMap c.τ₂ 0 (homologyMap (S.obj (op Q)).f 0 a) from comm]
  exact abs_map G (TopPair.Hom.fst f) _ x

end AlgebraicTopology.ComponentSupport
