/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

/-!
# The first homology action of a circle map

Work first on the period-one additive circle. The winding coordinate on singular one-cycles gives
the integer induced by a self-map from the displacement of any real lift over one turn.
Transport to the standard sphere identifies that integer with its reduced homological degree.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.1,
  Theorem 1.7, pp. 29–30; §2.2, pp. 134–137, including Example 2.32; and §2.A, Theorem
  2A.1, p. 166. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite Convexity AlgebraicTopology HomologicalComplex Preadditive
open scoped Simplicial

namespace AddCircle

private abbrev T := AddCircle (1 : ℝ)
private abbrev S := TopCat.toSSet.obj (TopCat.of T)
private abbrev C := S.chainComplex (AddCommGrpCat.of ℤ)
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev vertex {n : ℕ} (i : Fin (n + 1)) : D n := StdSimplex.single i
private abbrev evalSimplex {n : ℕ} (x : S _⦋n⦌) : C(D n, T) :=
  (TopCat.of T).toSSetObjEquiv (op ⦋n⦌) x

private lemma simplex_lift {n : ℕ} (f : C(D n, T)) : ∃ F : C(D n, ℝ), ∀ x, (F x : T) = f x := by
  let H (p : unitInterval × D n) : D n := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (vertex 0) p.2
  have hc : Continuous H := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro i
    dsimp only [Function.comp_apply, H]
    simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
    fun_prop
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) (f (vertex 0))
  let h : C(unitInterval × D n, T) := f.comp ⟨H, hc⟩
  let u := ContinuousMap.const (D n) z
  have h0 (x : D n) : h (0, x) = (u x : T) := by simpa [h, H, u] using hz.symm
  let g := (isCoveringMap_coe (1 : ℝ)).liftHomotopy h u h0
  refine ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => ?_⟩
  have he := congr_fun ((isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts h u h0) (1, x)
  simpa [h, H, g] using he

private lemma floor_difference {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F G : C(X, ℝ)) (h : ∀ x, (F x : T) = (G x : T)) (a b : X) :
    ⌊F b⌋ - ⌊F a⌋ = ⌊G b⌋ - ⌊G a⌋ := by
  have h0 (x : X) : ((F x - G x : ℝ) : T) = 0 := by rw [coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (coe_eq_zero_iff (1 : ℝ)).mp (h0 a)
  have hm' : (m : ℝ) = F a - G a := by simpa using hm
  have hb := (isCoveringMap_coe (1 : ℝ)).const_of_comp (F.continuous.sub G.continuous)
    (fun x y => (h0 x).trans (h0 y).symm) b a
  change F b - G b = F a - G a at hb
  rw [show F a = G a + m by linarith, show F b = G b + m by linarith,
    Int.floor_add_intCast, Int.floor_add_intCast]; abel

private def edgeIndex (s : S _⦋1⦌) : ℤ :=
  let F := (simplex_lift (evalSimplex s)).choose
  ⌊F (vertex 1)⌋ - ⌊F (vertex 0)⌋

private lemma edgeIndex_eq (s : S _⦋1⦌) (F : C(D 1, ℝ)) (hF : ∀ x, (F x : T) = evalSimplex s x) :
    edgeIndex s = ⌊F (vertex 1)⌋ - ⌊F (vertex 0)⌋ :=
  floor_difference _ F
    (fun x => ((simplex_lift (evalSimplex s)).choose_spec x).trans (hF x).symm) _ _

private lemma triangle_relation (s : S _⦋2⦌) :
    edgeIndex (S.δ 0 s) - edgeIndex (S.δ 1 s) + edgeIndex (S.δ 2 s) = 0 := by
  obtain ⟨F, hF⟩ := simplex_lift (evalSimplex s)
  have face (i : Fin 3) : edgeIndex (S.δ i s) =
      ⌊F (vertex (i.succAbove 1))⌋ - ⌊F (vertex (i.succAbove 0))⌋ := by
    let g : C(D 1, ℝ) := F.comp ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩
    rw [edgeIndex_eq _ g (fun x => hF _)]
    simp [g, vertex, StdSimplex.map_single]
  rw [face, face, face]
  change (⌊F (vertex 2)⌋ - ⌊F (vertex 1)⌋) - (⌊F (vertex 2)⌋ - ⌊F (vertex 0)⌋) +
    (⌊F (vertex 1)⌋ - ⌊F (vertex 0)⌋) = 0
  abel

private def cochain : C.X 1 ⟶ Z := Sigma.desc fun s => edgeIndex s • 𝟙 Z

private lemma cochain_ι (s : S _⦋1⦌) : S.ιChainComplex s ≫ cochain = edgeIndex s • 𝟙 Z :=
  Sigma.ι_comp_desc _ _

private lemma cochain_closed : C.d 2 1 ≫ cochain = 0 := by
  apply S.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, sum_comp, comp_zero]
  simp only [zsmul_comp, cochain_ι, smul_smul]
  change (∑ i : Fin 3, ((-1 : ℤ) ^ i.val * edgeIndex (S.δ i s)) • 𝟙 Z) = 0
  rw [← Finset.sum_smul, Fin.sum_univ_three]
  have h := triangle_relation s
  norm_num at h ⊢
  convert zero_smul ℤ (𝟙 Z) using 2; omega

/-- **Winding coordinate of integral first homology of the circle.** This homomorphism from
$H_1(\mathbb R/\mathbb Z;\mathbb Z)$ to $\mathbb Z$ counts the signed turns of a cycle.
On an oriented singular edge with real lift $F$, its cochain counts the difference of the
integer parts of $F$ at the final and initial vertices.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, Theorem 1.7, pp. 29–30, for the lifted endpoint of a based circle loop.
The formula on singular edges and its descent to homology are derived here. -/
def homologyWinding : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj
    (AddCommGrpCat.of ℤ)).obj (TopCat.of (AddCircle (1 : ℝ))) ⟶ AddCommGrpCat.of ℤ :=
  C.homologyι 1 ≫ C.descOpcycles cochain 2 (by simp) cochain_closed

private lemma homologyWinding_lift {A : AddCommGrpCat.{0}} (c : A ⟶ C.X 1) (hc : c ≫ C.d 1 0 = 0) :
    C.liftCycles c 0 (by simp) hc ≫ C.homologyπ 1 ≫ homologyWinding = c ≫ cochain := by
  unfold homologyWinding
  erw [← Category.assoc (C.homologyπ 1), homology_π_ι, Category.assoc, p_descOpcycles,
    ← Category.assoc, liftCycles_i]

theorem homologyWinding_liftedEdge
    (s : (TopCat.toSSet.obj (TopCat.of (AddCircle (1 : ℝ)))) _⦋1⦌)
    (F : C(StdSimplex ℝ (Fin 2), ℝ))
    (hF : ∀ x, (F x : AddCircle (1 : ℝ)) =
      (TopCat.of (AddCircle (1 : ℝ))).toSSetObjEquiv (op ⦋1⦌) s x) :
    let X := TopCat.toSSet.obj (TopCat.of (AddCircle (1 : ℝ)))
    let K := X.chainComplex (AddCommGrpCat.of ℤ)
    let c := X.ιChainComplex (R := AddCommGrpCat.of ℤ) s
    ∀ hc : c ≫ K.d 1 0 = 0, K.liftCycles c 0 (by simp) hc ≫ K.homologyπ 1 ≫ homologyWinding =
      (⌊F (StdSimplex.single 1)⌋ - ⌊F (StdSimplex.single 0)⌋) • 𝟙 (AddCommGrpCat.of ℤ) := by
  intro X K c hc
  exact (homologyWinding_lift c hc).trans ((cochain_ι s).trans (congrArg (· • 𝟙 Z)
    (edgeIndex_eq s F hF)))

private abbrev H := C.homology 1
private def turn : S _⦋1⦌ := ((TopCat.of T).toSSetObjEquiv (op ⦋1⦌)).symm
  ⟨fun x => ((StdSimplex.homeomorphI x : ℝ) : T), by fun_prop⟩

private lemma turn_closed : S.ιChainComplex (R := Z) turn ≫ C.d 1 0 = 0 := by
  have he : S.δ (0 : Fin 2) turn = S.δ 1 turn := by
    apply TopCat.toSSetObj₀Equiv.injective
    rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObj₀Equiv_apply,
      TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply,
      Subsingleton.elim (default : D 0) (vertex 0)]
    simp [turn, vertex, StdSimplex.map_single, coe_period]
  rw [SSet.ιChainComplex_d]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • S.ιChainComplex (R := Z) (S.δ i turn)) = 0
  rw [Fin.sum_univ_two, he]; simp

private def generator : Z ⟶ H := C.liftCycles (S.ιChainComplex turn) 0 (by simp) turn_closed ≫
  C.homologyπ 1

private abbrev push (f : C(T, T)) : H ⟶ H :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map (TopCat.ofHom f)

private lemma generator_push_winding (f : C(T, T)) (F : C(ℝ, ℝ))
    (hF : ∀ x : ℝ, (F x : T) = f (x : T)) :
    generator ≫ push f ≫ homologyWinding = (⌊F 1⌋ - ⌊F 0⌋) • 𝟙 Z := by
  let j := TopCat.toSSet.map (TopCat.ofHom f)
  let k := SSet.chainComplexMap j Z
  let s : S _⦋1⦌ := j.app _ turn
  have e : edgeIndex s = ⌊F 1⌋ - ⌊F 0⌋ := by
    let l : C(D 1, ℝ) := ⟨fun x => F (StdSimplex.homeomorphI x : ℝ), by fun_prop⟩
    rw [edgeIndex_eq s l (fun x => hF _)]
    simp [l, vertex]
  change (_ ≫ C.homologyπ 1) ≫ HomologicalComplex.homologyMap k 1 ≫ homologyWinding = _
  erw [Category.assoc, homologyπ_naturality_assoc, ← Category.assoc, liftCycles_comp_cyclesMap,
    homologyWinding_lift, SSet.ι_chainComplexMap_f, cochain_ι, e]

private lemma generator_winding : generator ≫ homologyWinding = 𝟙 Z := by
  have h := generator_push_winding (ContinuousMap.id T) (ContinuousMap.id ℝ) (fun _ => rfl)
  change generator ≫ ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map (𝟙 _) ≫ _ = _ at h
  erw [((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map_id, Category.id_comp] at h
  simpa using h

private def sphereIso : TopCat.of T ≅ TopCat.sphere.{0} 1 := by
  let i := Complex.orthonormalBasisOneI.repr
  let j : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    i.toHomeomorph.subtype (fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ i z ∈ Metric.sphere 0 1
      simp)
  exact TopCat.isoOfHomeo (((homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans j).trans
    Homeomorph.ulift.symm)

private def abstractWinding : H ≃+ ℤ :=
  (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).mapIso sphereIso ≪≫
    sphereHomologyDiagonalIso Z 1 one_ne_zero).addCommGroupIsoToAddEquiv

private lemma winding_bijective : Function.Bijective homologyWinding.hom := by
  have sur : Function.Surjective homologyWinding.hom := fun z =>
    ⟨generator z, ConcreteCategory.congr_hom generator_winding z⟩
  exact ⟨IsNoetherian.injective_of_surjective_of_injective
    abstractWinding.toAddMonoidHom.toIntLinearMap homologyWinding.hom.toIntLinearMap
    abstractWinding.injective sur, sur⟩

/-- **Integral circle homology is measured by winding.** The winding homomorphism from
$H_1(\mathbb R/\mathbb Z;\mathbb Z)$ to $\mathbb Z$ is an isomorphism whose inverse takes
$1$ to the class of the positively oriented one-turn loop.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, Theorem 1.7, pp. 29–30, for the lifted circle loop, and §2.A, Theorem
2A.1, p. 166, for the loop map to homology. The singular winding coordinate is derived here. -/
def homologyWindingIso : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj
    (AddCommGrpCat.of ℤ)).obj (TopCat.of (AddCircle (1 : ℝ))) ≅ AddCommGrpCat.of ℤ :=
  (AddEquiv.ofBijective homologyWinding.hom winding_bijective).toAddCommGrpIso

@[simp] theorem homologyWindingIso_hom : homologyWindingIso.hom = homologyWinding := by
  unfold homologyWindingIso
  rfl

private lemma generator_iso : homologyWindingIso.inv = generator := by
  apply (cancel_mono homologyWindingIso.hom).mp
  exact homologyWindingIso.inv_hom_id.trans generator_winding.symm

/-- **Homological degree of a self-map of the period-one circle.** For a continuous map
$f:T\to T$ on $T=\mathbb R/\mathbb Z$, its degree is the integer winding of $f_*[\gamma]$
in $H_1(T;\mathbb Z)$, where $\gamma(t)=t+\mathbb Z$ for $0\le t\le1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 134, for degree defined by the top integral homology action, and
§1.1, Theorem 1.7, pp. 29–30, for the positive one-turn loop. The expression using the
winding coordinate on singular homology is derived here. -/
def circleMapDegree (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) : ℤ :=
  (generator ≫ push f ≫ homologyWinding) 1

/-- **Lift formula for the homological degree of a circle map.** If a continuous real map
$F$ lifts a continuous circle self-map $f$ in period-one coordinates, the homological degree
of $f$ is $F(1)-F(0)$, with no assumption on the image of the basepoint.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, Theorem 1.7, pp. 29–30, for the endpoint of a lifted based loop, and
§2.2, Example 2.32, p. 137, for degrees of circle powers. The lift formula for an arbitrary
self-map with degree defined on first homology is derived here. -/
theorem circleMapDegree_eq_lift (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) (F : C(ℝ, ℝ))
    (hF : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f x) : (circleMapDegree f : ℝ) = F 1 - F 0 := by
  have he : ((F 1 - F 0 : ℝ) : T) = 0 := by rw [coe_sub, hF, hF, coe_period]; simp
  obtain ⟨m, hm⟩ := (coe_eq_zero_iff (1 : ℝ)).mp he
  have hm' : (m : ℝ) = F 1 - F 0 := by simpa using hm
  have h : circleMapDegree f = m := by
    unfold circleMapDegree
    rw [generator_push_winding f F hF, show F 1 = F 0 + m by linarith, Int.floor_add_intCast]
    simp
  rwa [h]

-- Express the action on the period-one model in its winding coordinate.
theorem circleMapDegree_action (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).map (TopCat.ofHom f) =
      circleMapDegree f • 𝟙 _ := by
  let e := homologyWindingIso
  let k := generator ≫ push f ≫ homologyWinding
  have he : k = circleMapDegree f • 𝟙 Z := by
    apply AddCommGrpCat.int_hom_ext
    change circleMapDegree f = circleMapDegree f • (1 : ℤ)
    simp
  have ht : e.inv ≫ push f ≫ e.hom = circleMapDegree f • 𝟙 Z := by
    change homologyWindingIso.inv ≫ push f ≫ homologyWinding = _
    rw [generator_iso]; exact he
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  change (e.inv ≫ push f) ≫ e.hom = (e.inv ≫ (circleMapDegree f • 𝟙 _)) ≫ e.hom
  erw [Category.assoc e.inv (push f), ht, comp_zsmul, Category.comp_id, zsmul_comp, e.inv_hom_id]

/-- **The reduced sphere degree agrees with circle winding.** Let $f:T\to T$ be continuous
on $T=\mathbb R/\mathbb Z$. Let $d$ be the winding number of the image under $f$ of the
positive one-turn loop. For every homeomorphism $e:T\to S^1$, the degree endomorphism of
$e\circ f\circ e^{-1}$ on $\widetilde H_1(S^1;\mathbb Z)\cong\mathbb Z$ is multiplication
by $d$. No orientation condition on $e$ is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 134, for degree as the action on top integral homology. The comparison
with winding for every identification of the two circle models is derived here. -/
theorem sphereDegree_eq_winding (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)))
    (e : TopCat.of (AddCircle (1 : ℝ)) ≅ TopCat.sphere.{0} 1) :
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 1 (e.inv ≫ TopCat.ofHom f ≫ e.hom) =
      circleMapDegree f • 𝟙 _ := by
  let g := e.inv ≫ TopCat.ofHom f ≫ e.hom
  let d := circleMapDegree f
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z
  let U := reducedSingularHomologyFunctor AddCommGrpCat.{0} Z 1
  let c := reducedSingularHomologyFunctorIso AddCommGrpCat.{0} Z 1 one_ne_zero
  have hg : F.map g = d • 𝟙 _ := by
    dsimp only [g]; rw [F.map_comp, F.map_comp, circleMapDegree_action, zsmul_comp,
      Category.id_comp, comp_zsmul, ← F.map_comp, e.inv_hom_id, F.map_id]
  have hr : U.map g = d • 𝟙 _ := by
    apply (cancel_mono (c.hom.app _)).mp
    rw [show U.map g ≫ c.hom.app _ = c.hom.app _ ≫ F.map g from c.hom.naturality g,
      hg, comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
  let o := reducedSphereHomologyIso Z 1
  change o.inv ≫ U.map g ≫ o.hom = _
  rw [hr, zsmul_comp, Category.id_comp, comp_zsmul, o.inv_hom_id]

private lemma exists_real_lift (f : C(T, T)) : ∃ F : C(ℝ, ℝ), ∀ x : ℝ, (F x : T) = f x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) (f (0 : ℝ))
  let g : C(ℝ, T) := ⟨fun x => f x, by fun_prop⟩
  obtain ⟨F, hF, _⟩ := (isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g 0 r hr
  exact ⟨F, congr_fun hF.2⟩

private lemma equivariant (f : C(T, T)) (F : C(ℝ, ℝ)) (h : ∀ x : ℝ, (F x : T) = f x) (x : ℝ) :
    F (x + 1) = F x + circleMapDegree f := by
  let k (x : ℝ) := F (x + 1) - F x
  have hk (x : ℝ) : (k x : T) = 0 := by simp [k, h]
  have e := (isCoveringMap_coe (1 : ℝ)).const_of_comp (show Continuous k by dsimp [k]; fun_prop)
    (fun u v => (hk u).trans (hk v).symm) x 0
  simp only [k, zero_add] at e
  linarith [circleMapDegree_eq_lift f F h]

/-- **A circle map is homotopic to its degree power.** On the additive circle
$\mathbb R/\mathbb Z$, every continuous self-map $f$ of homological degree $d$ is freely
homotopic to $x\mapsto d x$. Neither $f$ nor the homotopy must fix the basepoint.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 134, property (c) and its converse, and Example 2.32, p. 137, for circle
powers. The explicit homotopy in period-one coordinates is derived here. -/
theorem homotopic_degree_zsmul (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) :
    f.Homotopic ⟨fun x => circleMapDegree f • x, by fun_prop⟩ := by
  obtain ⟨F, hF⟩ := exists_real_lift f
  let d := circleMapDegree f
  let k (x : ℝ) := F x - d * x
  have per : Function.Periodic k 1 := by
    intro x; dsimp only [k]; rw [equivariant f F hF x]; dsimp only [d]; ring
  let b : C(T, ℝ) := ⟨per.lift, by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    change Continuous k; dsimp [k]; fun_prop⟩
  refine ⟨{ toFun := fun (t, x) => d • x + (((1 - t.val) * b x : ℝ) : T),
            continuous_toFun := by fun_prop, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
    change d • (r : T) + (((1 - (0 : unitInterval).val) * k r : ℝ) : T) = f (r : T)
    rw [show (0 : unitInterval).val = 0 by rfl, sub_zero, one_mul, ← coe_zsmul, ← coe_add, ← hF]
    congr 1; dsimp [k]; rw [zsmul_eq_mul]; ring
  · intro x; simp [d]

/-- **Free homotopy classes of circle self-maps are classified by degree.** Two continuous
self-maps of $\mathbb R/\mathbb Z$ are freely homotopic if and only if they have the same
integer degree on first singular homology. No basepoint is prescribed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 134, property (c) and its converse for maps of positive-dimensional
spheres. The converse is proved in Corollary 4.25, p. 361. The circle case is proved here
using real lifts. -/
theorem homotopic_iff_circleMapDegree_eq (f g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) :
    f.Homotopic g ↔ circleMapDegree f = circleMapDegree g := by
  refine ⟨fun ⟨h⟩ => ?_, fun e => ?_⟩
  · let H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := h
    have he : push f = push g := H.congr_homologyMap_singularChainComplexFunctor Z 1
    unfold circleMapDegree; rw [he]
  · have hf := homotopic_degree_zsmul f
    let m (k : ℤ) : C(T, T) := ⟨fun x => k • x, by fun_prop⟩
    change f.Homotopic (m (circleMapDegree f)) at hf
    rw [e] at hf
    exact hf.trans (homotopic_degree_zsmul g).symm

theorem circleMapDegree_zsmul (d : ℤ) :
    circleMapDegree ⟨fun x : AddCircle (1 : ℝ) => d • x, by fun_prop⟩ = d := by
  apply Int.cast_injective (α := ℝ)
  let f : C(T, T) := ⟨fun x => d • x, by fun_prop⟩
  let F : C(ℝ, ℝ) := ⟨fun x => d • x, by fun_prop⟩
  simpa [F] using circleMapDegree_eq_lift f F (fun x => coe_zsmul (1 : ℝ))

end AddCircle

namespace Circle

/-- **An integer power on the complex unit circle acts by its exponent on first homology.**
For every integer $d$, the continuous map $z\mapsto z^d$ on the complex unit circle induces
multiplication by $d$ on its first singular homology group with integer coefficients.
This includes negative exponents and the constant zeroth power.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.32, p. 137. -/
theorem homologyMap_zpow (d : ℤ) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).map
      (TopCat.ofHom (⟨fun x : Circle => x ^ d, by fun_prop⟩ : C(Circle, Circle))) = d • 𝟙 _ := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let a : TopCat.of (AddCircle (1 : ℝ)) ≅ TopCat.of Circle := TopCat.isoOfHomeo e
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)
  let p : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := ⟨fun x => d • x, by fun_prop⟩
  let q : C(Circle, Circle) := ⟨fun x => x ^ d, by fun_prop⟩
  have sq : a.hom ≫ TopCat.ofHom q = TopCat.ofHom p ≫ a.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x; change (e x) ^ d = e (d • x)
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  have h : F.map (TopCat.ofHom p) = d • 𝟙 _ :=
    (AddCircle.circleMapDegree_action p).trans (by rw [show AddCircle.circleMapDegree p = d from
      AddCircle.circleMapDegree_zsmul d])
  change F.map (TopCat.ofHom q) = _
  apply (cancel_epi (F.map a.hom)).mp
  rw [← F.map_comp, sq, F.map_comp, h, comp_zsmul, zsmul_comp, Category.id_comp, Category.comp_id]

end Circle
