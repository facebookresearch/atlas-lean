/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.TorusKnotExterior
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic

noncomputable section
open Set Function Topology Metric FundamentalGroup
open scoped unitInterval
namespace TorusKnot

open scoped OnePoint
public def euclideanCurve (m n : ℕ) : C(UnitAddCircle, EuclideanSpace ℝ (Fin 3)) :=
  revolution.comp ⟨fun u ↦ (m • u, n • u), by fun_prop⟩
public theorem euclideanCurve_param (m n : ℕ) (t : ℝ) :
    euclideanCurve m n ((t/(2*Real.pi) : ℝ) : UnitAddCircle) = WithLp.toLp 2
      ![(2+Real.cos (n*t))*Real.cos (m*t), (2+Real.cos (n*t))*Real.sin (m*t), Real.sin (n*t)] := by
  have eq (d : ℕ) : d • ((t/(2*Real.pi):ℝ) : UnitAddCircle) =
    (((d*t)/(2*Real.pi):ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_assoc]
  change revolution (m • _, n • _) = _; rw [eq, eq]; exact revolution_coordinates _ _
public theorem curve_embedding {m n : ℕ} (c : m.Coprime n) :
    IsClosedEmbedding (euclideanCurve m n) := by
  apply (euclideanCurve m n).continuous.isClosedEmbedding; intro x y h
  have eq := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ compactify (p : OnePoint _)) h
  have H := (heegaard_eq ..).mp (((seam_coordinates (m • x) (n • x)).symm.trans eq).trans
    (seam_coordinates (m • y) (n • y)))
  have a : m • x = m • y := H.2.1.resolve_left (fun e ↦
    (by norm_num : (1/2 : ℝ) ≠ 1) (congrArg Subtype.val e))
  have b : n • x = n • y := H.2.2.resolve_left (fun e ↦
    (by norm_num : (1/2 : ℝ) ≠ 0) (congrArg Subtype.val e))
  have bez (z : UnitAddCircle) : m.gcdA n • (m • z) + m.gcdB n • (n • z) = z := by
    calc _ = ((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n) • z := by module
         _ = z := by simp only [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one, one_smul]
  exact (bez x).symm.trans ((congrArg₂ (fun u v : UnitAddCircle ↦ m.gcdA n • u + m.gcdB n • v)
    a b).trans (bez y))

private lemma finite_iff (m n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    compactify (v : OnePoint _) ∈ exterior m n ↔ v ∉ range (euclideanCurve m n) := by
  rw [mem_exterior]
  apply not_congr; constructor
  · rintro ⟨a, h⟩; exact ⟨a, OnePoint.coe_injective (compactify.injective
      ((seam_coordinates _ _).trans h))⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, (seam_coordinates _ _).symm⟩
public def inclusion (m n : ℕ) : C(↥((range (euclideanCurve m n))ᶜ), exterior m n) :=
  ⟨fun v ↦ ⟨compactify (v.val : OnePoint _), (finite_iff m n v.val).mpr v.2⟩, by
    apply Continuous.subtype_mk; exact compactify.continuous.comp
      (OnePoint.continuous_coe.comp continuous_subtype_val)⟩
public theorem inclusion_apply (m n : ℕ) (x : ↥((range (euclideanCurve m n))ᶜ)) :
    (inclusion m n x).val = compactify (x.val : OnePoint _) := by rfl
private def north (m n : ℕ) : exterior m n := ⟨compactify ∞, by
  rw [mem_exterior]; rintro ⟨u, h⟩
  exact OnePoint.coe_ne_infty _ (compactify.injective ((seam_coordinates _ _).trans h))⟩
private lemma inc_embed (m n : ℕ) : IsEmbedding (inclusion m n) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp
    ((compactify.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding).comp
      IsEmbedding.subtypeVal)
private lemma inc_range (m n : ℕ) : range (inclusion m n) = {north m n}ᶜ := by
  ext x; constructor
  · rintro ⟨v, rfl⟩ h
    exact OnePoint.coe_ne_infty _ (compactify.injective (congrArg Subtype.val h))
  · intro h; have ne : compactify.symm x.val ≠ ∞ := fun e ↦ h (Subtype.ext
      ((compactify.apply_symm_apply _).symm.trans (congrArg compactify e)))
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp ne
    have ev := (congrArg compactify hv).trans (compactify.apply_symm_apply x.val)
    exact ⟨⟨v, (finite_iff m n v).mp (ev ▸ x.2)⟩, Subtype.ext ev⟩
private def finiteHomeo (m n : ℕ) :=
  (inc_embed m n).toHomeomorph.trans (Homeomorph.setCongr (inc_range m n))
private lemma ball_chart (m n : ℕ) : ∃ f : C(EuclideanSpace ℝ (Fin 3), exterior m n),
    IsOpenEmbedding f ∧
    f 0 = north m n := by
  let g (z : EuclideanSpace ℝ (Fin 3)) := -compactify (z : OnePoint _)
  have hg : IsOpenEmbedding g := (Homeomorph.neg _).isOpenEmbedding.comp
    (compactify.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  have g0 : g 0 = compactify ∞ := by change -compactify _ = _; rw [compactify_zero, neg_neg]
  obtain ⟨r, hr, sub⟩ := (Metric.isOpen_iff.mp ((exterior_open m n).preimage hg.continuous)) 0
    (show g 0 ∈ exterior m n from g0 ▸ (north m n).2)
  let h := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  let e := ((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm)).trans
    (h.toHomeomorphSourceTarget.trans (Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_target _ hr)))
  let f : C(EuclideanSpace ℝ (Fin 3), exterior m n) := ⟨fun z ↦ ⟨g (e z).val, sub (e z).2⟩,
    (hg.continuous.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _⟩
  refine ⟨f, IsOpenEmbedding.of_comp f (exterior_open m n).isOpenEmbedding_subtypeVal
    (hg.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)), ?_⟩
  exact Subtype.ext ((congrArg g (OpenPartialHomeomorph.univBall_apply_zero 0 r)).trans g0)

/-- **Adding the point at infinity to the torus-knot complement preserves the knot group.**
At every basepoint outside the Euclidean torus knot, its inclusion into the spherical
complement induces an isomorphism on fundamental groups.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem inclusion_bijective {m n : ℕ} (c : m.Coprime n) (x : ↥((range
    (euclideanCurve m n))ᶜ)) :
    Bijective (map (inclusion m n) x) := by
  have := exterior_pathConnected c
  obtain ⟨f, hf, he⟩ := ball_chart m n
  let e :=
    (finiteHomeo m n).trans (Homeomorph.setCongr (show ({north m n}ᶜ : Set _) = {f 0}ᶜ by rw [he]))
  have op : IsOpen ((range (euclideanCurve m n))ᶜ) :=
    (isCompact_range (euclideanCurve m n).continuous).isClosed.isOpen_compl
  have : LocallyPathConnectedSpace ↥((range (euclideanCurve m n))ᶜ) :=
    op.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥({f 0}ᶜ : Set (exterior m n)) := e.locallyPathConnectedSpace
  let i := ContinuousMap.subtypeVal ({f 0}ᶜ : Set (exterior m n))
  have H := (puncture_chart f hf).2 (e x)
  have B := (mulEquivOfHomeomorphAt e x (e x) rfl).bijective
  change Bijective (mapOfEq (ContinuousMap.ofClass e) rfl) at B
  rw [mapOfEq_rfl] at B
  have eq : map (inclusion m n) x = (map i (e x)).comp (map (ContinuousMap.ofClass e) x) := by
    have h := mapOfEq_comp (x := x) (ContinuousMap.ofClass e) i rfl rfl rfl
    simp only [mapOfEq_rfl] at h; exact MonoidHom.ext (fun v ↦ DFunLike.congr_fun h v)
  rw [eq]; exact H.comp B

public theorem euclidean {m n : ℕ} (c : m.Coprime n) (x : ↥((range (euclideanCurve m n))ᶜ)) :
    Nonempty (FundamentalGroup _ x ≃* PresentedGroup {coreRelator m n}) := by
  obtain ⟨e, _, _⟩ := spherical c; have := exterior_pathConnected c
  exact ⟨((MulEquiv.ofBijective _ (inclusion_bijective c x)).trans
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ (seamBase c)))).trans e.symm⟩

/-- **The two core circles in a torus-knot complement.** For positive coprime integers
$m, n$, the complement of the standard $(m, n)$ curve in three-space has group
$\langle a, b\mid a^m=b^n\rangle$. Adding infinity induces an isomorphism. In the spherical
complement the generators are the transported core circles, and one positive seam turn
is $a^m=b^n$ in the two-power-cylinder deformation retract.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem complement_group {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : m.Coprime n)
    (x : ↥((range (euclideanCurve m n))ᶜ)) :
    Bijective (map (inclusion m n) x) ∧
    Nonempty (FundamentalGroup _ x ≃* PresentedGroup {coreRelator m n}) ∧
    (∃ e : PresentedGroup {coreRelator m n} ≃* FundamentalGroup _ (seamBase c),
      e (.of false) = coreClass c false ∧ e (.of true) = coreClass c true ∧
      let g := mapOfEq (seamCircle c) (seamCircle_zero c) (.of (.mk (AddCircle.zsmulLoop 1 0 1)))
      g = e (.of false) ^ m ∧ g = e (.of true) ^ n) ∧
    ∃ r : C(exterior m n, range (ribbon c)),
      Nonempty ((ContinuousMap.id _).HomotopyRel ((ContinuousMap.subtypeVal _).comp r)
        (range (ribbon c))) := by
  obtain ⟨e, ha, hb⟩ := spherical c
  refine ⟨inclusion_bijective c x, euclidean c x, ⟨e, ha, hb, ?_⟩, onto_ribbon hm hn c⟩
  simpa only [ha, hb] using seam_powers c

end TorusKnot
end
