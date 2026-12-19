/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.LoopRepresentatives
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # Loops in a densely punctured plane

The circles tangent at $b$ with centers $b-r$ have a common basepoint. Any other
point lies on at most one of them. A deleted point between two circles detects
their different classes by the ordinary winding homomorphism of the circle.
-/

public noncomputable section

open FundamentalGroup Set Metric Function CategoryTheory
open scoped Cardinal Topology
open TopologicalSpace
namespace PlanarPunctures

variable {D : Set ℂ}

private abbrev unit (u : UnitAddCircle) : ℂ := (AddCircle.toCircle u : Circle)
private lemma continuous_unit : Continuous unit :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private def center (b : ℂ) (r : ℝ) := b - (r : ℂ)

/- Positive radii for which the whole circle of center b-r avoids the deleted set. -/
@[expose] def admissible (D : Set ℂ) (b : ℂ) : Set ℝ :=
  {r | 0 < r ∧ Disjoint (sphere (b - (r : ℂ)) r) D}

private lemma squared {a b : ℂ} {r : ℝ} (h : a ∈ sphere (center b r) r) :
    Complex.normSq (a - b) + 2 * (a - b).re * r = 0 := by
  rw [mem_sphere, dist_eq_norm, center, show a - (b - (r : ℂ)) = (a - b) + r by ring] at h
  have e := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero] at e ⊢
  nlinarith

private lemma unique_radius {a b : ℂ} (h : a ≠ b) :
    ({r : ℝ | a ∈ sphere (center b r) r} : Set ℝ).Subsingleton := by
  intro r hr s hs
  have er := squared hr; have es := squared hs
  have nz : (a - b).re ≠ 0 := by
    intro eq; rw [eq] at er
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr h); nlinarith
  exact (mul_left_cancel₀ nz) (by linarith : (a - b).re * r = (a - b).re * s)

/-- **Only countably many positive tangent circles can hit countably many punctures.**
Fix a point $b$ outside a countable set $D$ in the complex plane. Among the circles
with center $b-r$ and radius $r>0$, at most countably many meet $D$. Every other
point on such a circle determines its radius uniquely.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54. -/
theorem countable_bad (hD : D.Countable) (b : (Dᶜ : Set ℂ)) :
    (Ioi 0 \ admissible D b.val).Countable := by
  refine (hD.biUnion (fun a ha ↦ (unique_radius (show a ≠ b.val from fun e ↦
    b.property (e ▸ ha))).countable)).mono ?_
  rintro r ⟨hr, bad⟩
  have hd : ¬ Disjoint (sphere (center b.val r) r) D := fun h ↦ bad ⟨hr, h⟩
  obtain ⟨a, ha, hD'⟩ := not_disjoint_iff.mp hd
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hD', ha⟩⟩

/-- **Continuum many tangent circles fit at arbitrarily small scales.**
For a countable deleted set and a surviving point $b$, every interval of radii
$(0,R)$, $R>0$, contains continuum many admissible radii. Countability here
suffices; density is used later to distinguish circles by their homotopy classes.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54. -/
theorem radii_card (hD : D.Countable) (b : (Dᶜ : Set ℂ)) {R : ℝ} (hR : 0 < R) :
    Cardinal.mk (Ioo 0 R ∩ admissible D b.val : Set ℝ) = 𝔠 := by
  have e : Ioo 0 R ∩ admissible D b.val = Ioo 0 R \ (Ioi 0 \ admissible D b.val) := by
    ext r; simp only [mem_inter_iff, mem_sdiff, mem_Ioo, mem_Ioi]; tauto
  rw [e, Cardinal.mk_sdiff_eq_left (Set.Ioo_infinite hR), Cardinal.mk_Ioo_real hR]
  exact (Cardinal.le_aleph0_iff_set_countable.mpr (countable_bad hD b)).trans_lt
    (Cardinal.mk_Ioo_real hR ▸ Cardinal.aleph0_lt_continuum)

private def formula (b : ℂ) (r : ℝ) (u : UnitAddCircle) : ℂ := center b r + (r : ℂ) * unit u

private lemma on_circle (b : ℂ) (r : ℝ) (hr : 0 < r) (u : UnitAddCircle) :
    formula b r u ∈ sphere (center b r) r := by
  rw [mem_sphere, dist_eq_norm, formula, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]

def traverse (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) : C(UnitAddCircle, (Dᶜ : Set ℂ)) :=
  ⟨fun u ↦ ⟨formula b.val r.val u, fun h ↦ Set.disjoint_left.mp r.property.2
    (on_circle _ _ r.property.1 u) h⟩, (continuous_const.add (continuous_const.mul
      continuous_unit)).subtype_mk _⟩

@[simp] theorem traverse_zero (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) : traverse b r 0 = b := by
  apply Subtype.ext; simp [traverse, formula, unit, center]

private abbrev gen := (AddCircle.windingNumberIso (0 : UnitAddCircle)).symm (Multiplicative.ofAdd 1)

def loopClass (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) : FundamentalGroup (Dᶜ : Set ℂ) b :=
  mapOfEq (traverse b r) (traverse_zero ..) gen

private def angle : C(({0}ᶜ : Set ℂ), UnitAddCircle) :=
  (⟨_, (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.continuous⟩ :
      C(Circle, UnitAddCircle)).comp
    ⟨fun z ↦ ((homeomorphUnitSphereProd ℂ z).1 : Circle),
     continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous⟩

private lemma angle_polar (r : ℝ) (hr : 0 < r) (u : UnitAddCircle) (h) :
    angle ⟨(r : ℂ) * unit u, h⟩ = u := by
  apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective
  change (AddCircle.homeomorphCircle _ ((AddCircle.homeomorphCircle one_ne_zero).symm _)) = _
  rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply]
  apply Circle.ext; change ((homeomorphUnitSphereProd ℂ _).1.val) = _
  rw [homeomorphUnitSphereProd_apply_fst_coe]
  change ‖(r : ℂ) * unit u‖⁻¹ • ((r : ℂ) * unit u) = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

private def offset (a : D) : C((Dᶜ : Set ℂ), UnitAddCircle) :=
  angle.comp ⟨fun z ↦ ⟨z.val - a.val, sub_ne_zero.mpr (fun e ↦ z.property (e.symm ▸ a.property))⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

private def anchored {T : Type*} [TopologicalSpace T] (f : C(T, UnitAddCircle)) (b : T) :
    C(T, UnitAddCircle) := f - ContinuousMap.const _ (f b)

private lemma at_anchor {T : Type*} [TopologicalSpace T] (f : C(T, UnitAddCircle)) (b : T) :
    anchored f b b = 0 := sub_self _

def windingAt (b : (Dᶜ : Set ℂ)) (a : D) : FundamentalGroup (Dᶜ : Set ℂ) b →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (0 : UnitAddCircle)).toMonoidHom.comp
    (mapOfEq (anchored (offset a) b) (at_anchor ..))

private def moving (v : C(unitInterval, ℂ)) (s : C(unitInterval, ℝ))
    (h : ∀ t u, v t + (s t : ℂ) * unit u ≠ 0) : C(unitInterval × UnitAddCircle, UnitAddCircle) :=
  angle.comp ⟨fun p ↦ ⟨_, h p.1 p.2⟩, ((v.continuous.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (s.continuous.comp continuous_fst)).mul
      (continuous_unit.comp continuous_snd))).subtype_mk _⟩

private lemma avoid {v : ℂ} {s : ℝ} (hs : 0 ≤ s) (hne : ‖v‖ ≠ s) (u : UnitAddCircle) :
    v + (s : ℂ) * unit u ≠ 0 := by
  intro eq; have h := congrArg norm (eq_neg_of_add_eq_zero_left eq)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Circle.norm_coe, mul_one] at h; exact hne h

private def shrink : C(unitInterval, ℝ) :=
  ⟨fun t ↦ 1 - t.val, continuous_const.sub continuous_subtype_val⟩

private lemma inner_move (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) (a : D)
    (ha : a.val ∈ ball (center b.val r.val) r.val) :
    ((offset a).comp (traverse b r)).Homotopic (ContinuousMap.id UnitAddCircle) := by
  let v := center b.val r.val - a.val
  have hv : ‖v‖ < r.val := by simpa only [v, ← dist_eq_norm, dist_comm] using mem_ball.mp ha
  let run := moving (⟨fun t ↦ shrink t • v, shrink.continuous.smul continuous_const⟩ : C(_, ℂ))
    (ContinuousMap.const _ r.val) (fun t ↦ avoid r.property.1.le (by
      change ‖(1 - t.val) • v‖ ≠ r.val; rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans_lt hv).ne))
  refine ⟨{ toFun := run, continuous_toFun := run.continuous,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro u; apply congrArg angle; apply Subtype.ext
    change (1 - (0 : ℝ)) • v + _ = center b.val r.val + _ - a.val
    simp only [sub_zero, one_smul, v]; abel
  · intro u; change angle _ = u
    have eq : (1 - (1 : ℝ)) • v + (r.val : ℂ) * unit u = (r.val : ℂ) * unit u := by simp
    have hn : (r.val : ℂ) * unit u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr r.property.1.ne')
      (Circle.coe_ne_zero _)
    exact (congrArg angle (Subtype.ext eq)).trans (angle_polar r.val r.property.1 u hn)

private lemma outer_move (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) (a : D)
    (ha : a.val ∉ closedBall (center b.val r.val) r.val) :
    ∃ c, ((offset a).comp (traverse b r)).Homotopic (ContinuousMap.const _ c) := by
  let v := center b.val r.val - a.val
  have hv : r.val < ‖v‖ := by
    simpa only [v, ← dist_eq_norm, dist_comm, mem_closedBall, not_le] using ha
  have hn : v ≠ 0 := norm_pos_iff.mp (r.property.1.trans hv)
  let run := moving (ContinuousMap.const _ v) (shrink * ContinuousMap.const _ r.val)
    (fun t ↦ avoid (show 0 ≤ (1 - t.val) * r.val from
        mul_nonneg (sub_nonneg.mpr t.2.2) r.property.1.le)
      (by change ‖v‖ ≠ (1 - t.val) * r.val
          exact ((mul_le_of_le_one_left r.property.1.le (by linarith [t.2.1])).trans_lt hv).ne'))
  refine ⟨angle ⟨v, hn⟩, ⟨{ toFun := run, continuous_toFun := run.continuous,
                            map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro u; apply congrArg angle; apply Subtype.ext
    change v + (((1 - (0 : ℝ)) * r.val : ℝ) : ℂ) * _ = center b.val r.val + _ - a.val
    simp only [sub_zero, one_mul, v]; abel
  · intro u; apply congrArg angle; apply Subtype.ext
    change v + (((1 - (1 : ℝ)) * r.val : ℝ) : ℂ) * _ = v; simp

private def normHomotopy {f g : C(UnitAddCircle, UnitAddCircle)} (H : f.Homotopy g) :
    (anchored f 0).Homotopy (anchored g 0) where
  toFun z := H z - H (z.1, 0)
  continuous_toFun := H.continuous.sub (H.continuous.comp (continuous_fst.prodMk continuous_const))
  map_zero_left u := by change H (0, u) - H (0, 0) = _; rw [H.apply_zero, H.apply_zero]; rfl
  map_one_left u := by change H (1, u) - H (1, 0) = _; rw [H.apply_one, H.apply_one]; rfl

private lemma compare {f g : C(UnitAddCircle, UnitAddCircle)} (H : f.Homotopic g) :
    mapOfEq (anchored f 0) (at_anchor ..) = mapOfEq (anchored g 0) (at_anchor ..) := by
  obtain ⟨H⟩ := H; let h := normHomotopy H
  have e : ((h.evalAt 0).cast (at_anchor f 0).symm (at_anchor g 0).symm) = Path.refl 0 := by
    ext t; exact sub_self _
  ext γ : 1
  have eq := mapOfEq_homotopy_naturality h 0 (at_anchor f 0) (at_anchor g 0) γ
  rw [e, fundamentalGroupMulEquivOfPath_refl] at eq; exact eq

private def readout (f : C(UnitAddCircle, UnitAddCircle)) : ℤ :=
  AddCircle.windingNumber (mapOfEq (anchored f 0) (at_anchor ..) gen)

private lemma winding_formula (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) (a : D) :
    (windingAt b a (loopClass b r)).toAdd = readout ((offset a).comp (traverse b r)) := by
  let g := anchored (offset a) b
  have h : (g.comp (traverse b r)) 0 = 0 := by
    rw [ContinuousMap.comp_apply, traverse_zero]; exact at_anchor ..
  have eq : g.comp (traverse b r) = anchored ((offset a).comp (traverse b r)) 0 := by
    ext u; change offset a (traverse b r u) - offset a b = _ - offset a (traverse b r 0)
    rw [traverse_zero]; rfl
  change AddCircle.windingNumber (((mapOfEq g (at_anchor ..)).comp
    (mapOfEq (traverse b r) (traverse_zero ..))) gen) = _
  rw [← mapOfEq_comp _ _ _ _ h, mapOfEq_congr eq h (at_anchor ..)]; rfl

private lemma read_id : readout (ContinuousMap.id UnitAddCircle) = 1 := by
  have h : anchored (ContinuousMap.id UnitAddCircle) 0 = ContinuousMap.id _ := by
    ext; exact sub_zero _
  unfold readout
  rw [mapOfEq_congr (x := (0 : UnitAddCircle)) h (at_anchor ..) rfl,
    mapOfEq_id (0 : UnitAddCircle) rfl]
  exact congrArg Multiplicative.toAdd ((AddCircle.windingNumberIso _).apply_symm_apply _)

private lemma read_const (c : UnitAddCircle) : readout (ContinuousMap.const _ c) = 0 := by
  let f := anchored (ContinuousMap.const UnitAddCircle c) 0
  have h : mapOfEq f (at_anchor ..) gen = 1 := by
    apply End.ext; rw [mapOfEq_apply]
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective gen.toPath
    change (gen.toPath.map f).cast _ _ = _; rw [← hp, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ sub_self c))
  change ((AddCircle.windingNumberIso _) (mapOfEq f _ gen)).toAdd = 0; rw [h, map_one]; rfl

open Classical in
/-- **A puncture reads one inside a tangent circle and zero outside.**
A positively oriented admissible circle has winding number one around a deleted
point in its open disk and zero around one outside its closed disk. The detector is
a homomorphism on the fundamental group of the whole complement; the homotopies used
to compute it avoid the one marked puncture, not necessarily the others.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54; §1.1, Theorem 1.7, p. 29 (circle windings). -/
theorem read_circle (b : (Dᶜ : Set ℂ)) (r : admissible D b.val) (a : D) :
    (windingAt b a (loopClass b r)).toAdd =
      if a.val ∈ ball (b.val - r.val) r.val then 1 else 0 := by
  classical
  rw [winding_formula]; let f := (offset a).comp (traverse b r)
  split_ifs with ha
  · change readout f = 1; unfold readout; rw [compare (inner_move b r a ha)]; exact read_id
  · have ne : dist a.val (center b.val r.val) ≠ r.val := fun e ↦
      Set.disjoint_left.mp r.property.2 (mem_sphere.mpr e) a.property
    obtain ⟨c, h⟩ := outer_move b r a (show a.val ∉ closedBall _ _ from
      fun he ↦ ha ((mem_closedBall.mp he).lt_of_ne ne))
    change readout f = 0; unfold readout; rw [compare h]; exact read_const c

private lemma crescent (hD : Dense D) (b : (Dᶜ : Set ℂ)) (r s : admissible D b.val)
    (hrs : r < s) : ∃ a : D, a.val ∈ ball (center b.val s.val) s.val ∧
      a.val ∉ closedBall (center b.val r.val) r.val := by
  let w : ℂ := b.val - r.val - s.val
  have rule (a c : ℝ) (hc : 0 ≤ c) : dist ((b.val - a - c : ℂ)) (center b.val a) = c := by
    rw [dist_eq_norm, center, show (b.val - a - c - (b.val - a) : ℂ) = -c by ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hi : w ∈ ball (center b.val s.val) s.val := by
    rw [mem_ball, show w = b.val - s.val - r.val by dsimp [w]; ring, rule _ _ r.property.1.le]
    exact hrs
  have ho : w ∉ closedBall (center b.val r.val) r.val := by
    rw [mem_closedBall, show w = _ from rfl, rule _ _ s.property.1.le]; exact not_le.mpr hrs
  obtain ⟨a, ha, hd⟩ := hD.inter_open_nonempty _ (isOpen_ball.sdiff isClosed_closedBall) ⟨w, hi, ho⟩
  exact ⟨⟨a, hd⟩, ha.1, ha.2⟩

/-- **A deleted point separates any two admissible radii.**
If $D$ is dense and $0<r<s$ give circles missing $D$, some puncture sees winding
zero on the smaller circle and one on the larger. It lies in the open crescent
inside the larger disk and outside the smaller closed disk. Thus distinct radii
remain distinguishable even by abelian invariants of the ambient fundamental group.

Source: Derived here for the uncountability question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54. -/
theorem separates (hD : Dense D) (b : (Dᶜ : Set ℂ)) (r s : admissible D b.val) (hrs : r < s) :
    ∃ a : D, (windingAt b a (loopClass b r)).toAdd = 0 ∧
      (windingAt b a (loopClass b s)).toAdd = 1 := by
  obtain ⟨a, hi, ho⟩ := crescent hD b r s hrs
  exact ⟨a, (read_circle b r a).trans (ite_eq_right (fun h ↦ ho (ball_subset_closedBall h))),
    (read_circle b s a).trans (ite_eq_left hi)⟩

private lemma separated {b : (Dᶜ : Set ℂ)} {r s : admissible D b.val} (hD : Dense D) (h : r < s) :
    loopClass b r ≠ loopClass b s := by
  obtain ⟨a, e, f⟩ := separates hD b r s h
  intro eq; rw [eq, f] at e; exact one_ne_zero e

theorem circle_injective (hD : Dense D) (b : (Dᶜ : Set ℂ)) : Injective (loopClass b) := by
  intro r s e; rcases lt_trichotomy r s with h | h | h
  · exact (separated hD h e).elim
  · exact h
  · exact (separated hD h e.symm).elim

private lemma upper (b : (Dᶜ : Set ℂ)) : Cardinal.mk (FundamentalGroup (Dᶜ : Set ℂ) b) ≤ 𝔠 := by
  obtain ⟨seq, hd⟩ := exists_dense_seq unitInterval
  let eval (g : FundamentalGroup (Dᶜ : Set ℂ) b) (n : ℕ) := (loopRepresentative g (seq n)).val
  have hinj : Injective eval := by
    intro g k h
    have e : (loopRepresentative g : unitInterval → (Dᶜ : Set ℂ)) = loopRepresentative k :=
      hd.equalizer (loopRepresentative g).continuous (loopRepresentative k).continuous
        (funext fun n ↦ Subtype.ext (congrFun h n))
    exact (fromPath_loopRepresentative g).symm.trans <|
      (congrArg (fun p : Path b b ↦ fromPath (.mk p)) (Path.ext e)).trans
        (fromPath_loopRepresentative k)
  exact (Cardinal.mk_le_of_injective hinj).trans (by simp)

/-- **Every neighborhood contributes continuum many different ambient loop classes.**
Remove a countable dense set from the plane and fix any surviving basepoint. The
image of the fundamental group of any neighborhood under inclusion has cardinality
continuum, even when the neighborhood itself is not open. These are distinct classes
in the full complement, not just loops distinguishable within the neighborhood.

Source: Derived here from the global question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54. -/
theorem local_card (hc : D.Countable) (hd : Dense D) (b : (Dᶜ : Set ℂ))
    {V : Set (Dᶜ : Set ℂ)} (hV : V ∈ 𝓝 b) :
    Cardinal.mk (map (ContinuousMap.subtypeVal V) (⟨b, mem_of_mem_nhds hV⟩ : V)).range = 𝔠 := by
  let b' : V := ⟨b, mem_of_mem_nhds hV⟩
  let f := map (ContinuousMap.subtypeVal V) b'
  change Cardinal.mk f.range = 𝔠
  refine le_antisymm (le_trans ?_ (upper b)) ?_
  · exact Cardinal.mk_le_of_injective (f := fun z : f.range ↦ z.val)
      Subtype.val_injective
  obtain ⟨R, hR, sub⟩ := Metric.mem_nhds_iff.mp hV
  let A := Ioo 0 (R / 2) ∩ admissible D b.val
  let rad (a : A) : admissible D b.val := ⟨a.val, a.property.2⟩
  have small (a : A) (u : UnitAddCircle) : traverse b (rad a) u ∈ V := by
    apply sub; change dist (formula b.val a.val u) b.val < R
    have he := mem_sphere.mp (on_circle b.val a.val a.property.1.1 u)
    have he' : dist (center b.val a.val) b.val = a.val := by
      rw [dist_eq_norm, center, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos a.property.1.1]
    have hh := dist_triangle (formula b.val a.val u) (center b.val a.val) b.val
    rw [he, he'] at hh; linarith [a.property.1.2]
  have mem (a : A) : loopClass b (rad a) ∈ f.range := by
    let j : C(UnitAddCircle, V) := ⟨fun u ↦ ⟨traverse b (rad a) u, small a u⟩,
      (traverse b (rad a)).continuous.subtype_mk _⟩
    have ej : j 0 = b' := Subtype.ext (traverse_zero ..)
    refine ⟨mapOfEq j ej gen, ?_⟩
    have e := mapOfEq_comp j (ContinuousMap.subtypeVal V) ej rfl (traverse_zero b (rad a))
    rw [mapOfEq_rfl] at e
    exact DFunLike.congr_fun e.symm gen
  let choose (a : A) : f.range := ⟨_, mem a⟩
  have hi : Injective choose := fun _ _ e ↦
    Subtype.ext (congrArg (fun z : admissible D b.val ↦ z.val)
    (circle_injective hd b (congrArg Subtype.val e)))
  rw [← radii_card hc b (show 0 < R / 2 by linarith)]
  exact Cardinal.mk_le_of_injective hi

theorem ambient_card (hc : D.Countable) (hd : Dense D) (b : (Dᶜ : Set ℂ)) :
    Cardinal.mk (FundamentalGroup (Dᶜ : Set ℂ) b) = 𝔠 := by
  apply le_antisymm (upper b)
  rw [← local_card hc hd b (V := univ) Filter.univ_mem]
  exact Cardinal.mk_set_le _

/-- **At no surviving point do all sufficiently small loops contract in the complement.**
When a countable dense set is deleted from the plane, every neighborhood of every
remaining point contains a loop based there which is not nullhomotopic in the whole
complement. This is a failure at each point, not merely a global failure of simple
connectivity.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54; §1.3, p. 63 (semilocal simple connectivity). -/
theorem small_essential (hc : D.Countable) (hd : Dense D) (b : (Dᶜ : Set ℂ))
    {V : Set (Dᶜ : Set ℂ)} (hV : V ∈ 𝓝 b) : ∃ p : Path b b,
      (∀ t, p t ∈ V) ∧ ¬ p.Homotopic (Path.refl b) := by
  let b' : V := ⟨b, mem_of_mem_nhds hV⟩
  let f := map (ContinuousMap.subtypeVal V) b'
  have hcard := local_card hc hd b hV
  have : Uncountable f.range := Cardinal.aleph0_lt_mk_iff.mp (hcard ▸ Cardinal.aleph0_lt_continuum)
  obtain ⟨v, hv⟩ := exists_ne (1 : f.range)
  obtain ⟨w, hw⟩ := v.property
  let p := (loopRepresentative w).map (continuous_subtype_val (p := (· ∈ V)))
  refine ⟨p, fun t ↦ (loopRepresentative w t).property, fun h ↦ hv (Subtype.ext ?_)⟩
  change v.val = 1; rw [← hw]
  apply End.ext; change w.toPath.map (ContinuousMap.subtypeVal V) = _
  rw [← mk_loopRepresentative w, ← Path.Homotopic.Quotient.mk_map]
  exact Path.Homotopic.Quotient.eq.mpr h

theorem not_semilocallySimplyConnected (hc : D.Countable) (hd : Dense D) (b : (Dᶜ : Set ℂ)) :
    ¬ SemilocallySimplyConnectedSpace (Dᶜ : Set ℂ) := by
  intro h; obtain ⟨V, hV, hnull⟩ := h.exists_mem_nhds b
  obtain ⟨p, hsmall, he⟩ := small_essential hc hd b hV; exact he (hnull p hsmall)

def rationalGrid : Set ℂ :=
  range (fun q : ℚ × ℚ ↦ Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ)))

private lemma dense_grid : Dense rationalGrid :=
  Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous

/-- **The plane minus its rational points has uncountable fundamental group.**
In complex coordinates, delete the points for which both real coordinates are
rational. The fundamental group at every remaining point is uncountable; in fact
its cardinality is continuum.

Source: Uncountability is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 17, p. 54. The exact cardinality and marked local detection
are derived here. -/
theorem rational_plane (b : (rationalGridᶜ : Set ℂ)) :
    Cardinal.mk (FundamentalGroup (rationalGridᶜ : Set ℂ) b) = 𝔠 ∧
      Uncountable (FundamentalGroup (rationalGridᶜ : Set ℂ) b) := by
  have h := ambient_card (countable_range _) dense_grid b
  exact ⟨h, Cardinal.aleph0_lt_mk_iff.mp (h ▸ Cardinal.aleph0_lt_continuum)⟩

end PlanarPunctures
