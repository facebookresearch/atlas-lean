/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.CircuitNeighborhood
public import MathlibExt.Topology.Covering.ShrinkingCircuitCoordinates
public import MathlibExt.Topology.Covering.UniversalCover
public import MathlibExt.Topology.Covering.CyclicWedge
public import Mathlib.Tactic

/-! # A fixed two-stage covering tower of the planar Hawaiian earring -/
public noncomputable section
open Set Function Filter Topology CoveringCircuit
namespace EarringCircuit
local notation "T" => UnitAddCircle
local notation "I" => unitInterval
/-- **The universal cover of the circle.** The quotient map $\mathbb R \to \mathbb R/\mathbb Z$. -/
def wrap : C(ℝ, T) :=
  ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩

private lemma int_zero (k : ℤ) : wrap (k : ℝ) = 0 :=
  (AddCircle.coe_eq_zero_iff ..).mpr ⟨k, by simp⟩

private lemma int_of_zero {r : ℝ} (h : wrap r = 0) : ∃ k : ℤ, (k : ℝ) = r := by
  obtain ⟨k, e⟩ := (AddCircle.coe_eq_zero_iff ..).mp h; exact ⟨k, by simpa using e⟩

/-- **Doubling on the circle.** The map $a \mapsto 2a$ on $\mathbb R/\mathbb Z$. -/
def two (a : T) :=
  (2 : ℕ) • a

private lemma twoCover : IsCoveringMap two :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

private def half : T :=
  wrap (1 / 2)

private lemma half_ne : half ≠ 0 := by
  intro h; obtain ⟨k, e⟩ := int_of_zero h; have a : (k : ℝ) * 2 = 1 := by linarith
  have b : k * 2 = 1 := by exact_mod_cast a
  omega

private lemma halves (r : ℝ) : two (wrap (r / 2)) = wrap r := by
  change (2 : ℕ) • (↑(r / 2) : T) = _; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  change ((2 * (r / 2) : ℝ) : T) = (r : T); ring_nf

private lemma two0 : two 0 = 0 :=
  nsmul_zero ..

private lemma twoHalf : two half = 0 :=
  (halves 1).trans (AddCircle.coe_period 1)

private lemma ker_two {a : T} (h : two a = 0) : a = 0 ∨ a = half := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a; change (2 : ℕ) • (r : T) = 0 at h
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at h; obtain ⟨k, e⟩ := int_of_zero h
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · left; rw [hj, Int.cast_add, Nat.cast_ofNat] at e; have eq : r = j := by linarith
    rw [eq]; exact int_zero j
  · right
    rw [hj, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      Nat.cast_ofNat] at e
    have eq : r = j + 1 / 2 := by linarith
    rw [eq, AddCircle.coe_add]; change wrap (j : ℝ) + half = half
    rw [int_zero, zero_add]

private lemma twoSheets (a : T) : Nat.card (two ⁻¹' { a }) = 2 := by
  let C := CyclicWedgeCover.projection () 2; let atA := CyclicWedgeCover.baseCircle () a
  let eqv : (two ⁻¹' { a }) ≃ C ⁻¹' { atA } :=
    {
      toFun := fun x ↦
        ⟨CyclicWedgeCover.circlePoint () 2 x.val, Subtype.ext (Prod.ext x.property rfl)⟩,
      invFun := fun y ↦
        ⟨y.val.val.1, congrArg (fun p : CyclicWedgeCover.base () ↦ p.val.1) y.property⟩,
      left_inv := fun _ ↦ rfl,
      right_inv := fun y ↦
        Subtype.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim ..))) }
  exact (Nat.card_congr eqv).trans (CyclicWedgeCover.sheets () 2 atA)

/-- **The lower cover.** The pullback of `wrap` along `readout 0`: the pairs $(x, r)$ of a point
of `Plane` and a real height $r$ whose image in $\mathbb R/\mathbb Z$ is the turn coordinate of $x$
on `petal 0`. -/
abbrev Lower :=
  Function.Pullback (readout 0) wrap

/-- **Projection of the lower cover.** The first projection from `Lower` to `Plane`. -/
def lower : C(Lower, Plane) :=
  forget (readout 0) wrap

lemma lower_cover : IsCoveringMap lower :=
  over_cover _ (AddCircle.isCoveringMap_coe (1 : ℝ))

/-- **The unrolled largest circle.** The point of `Lower` at height $r$ above the point at turn
$r$ of `petal 0`. -/
def line (r : ℝ) : Lower :=
  ⟨(petal 0 (wrap r), r), by rw [read_petal]; simp⟩

/-- **Attached copies of the smaller circles.** The point of `Lower` at the integer height $k$ above
the point at turn $a$ of `petal (j + 1)`. -/
def copy (k : ℤ) (j : ℕ) (a : T) : Lower :=
  ⟨(petal (j + 1) a, k), by rw [read_petal, int_zero]; simp⟩

/-- **Points of the lower cover over the origin.** The point of `Lower` at the integer height $k$
above `hub`. -/
def mark (k : ℤ) : Lower :=
  ⟨(hub, k), (read_hub 0).trans (int_zero k).symm⟩

lemma line_int (k : ℤ) : line (k : ℝ) = mark k := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl; change petal 0 (wrap (k : ℝ)) = hub; rw [int_zero, petal_zero]

lemma copy_zero (k : ℤ) (j : ℕ) : copy k j 0 = mark k :=
  Subtype.ext (Prod.ext (petal_zero _) rfl)

private lemma lineC : Continuous line :=
  (((petal 0).continuous.comp wrap.continuous).prodMk continuous_id).subtype_mk _

private lemma copyC (k : ℤ) (j : ℕ) : Continuous (copy k j) :=
  ((petal (j + 1)).continuous.prodMk continuous_const).subtype_mk _

lemma levels (x : Lower) :
    (∃ r : ℝ, x = line r) ∨ ∃ k : ℤ, ∃ j : ℕ, ∃ a : T, x = copy k j a := by
  obtain ⟨⟨p, r⟩, h⟩ := x; obtain ⟨j, a, rfl⟩ := plane_cases p
  cases j with
  | zero =>
    left; refine ⟨r, Subtype.ext (Prod.ext ?_ rfl)⟩; rw [read_petal] at h
    change petal 0 a = petal 0 (wrap r); simpa only [ite_true] using congrArg (petal 0) h
  | succ j =>
    right; rw [read_petal, ite_eq_right (Nat.succ_ne_zero j)] at h
    obtain ⟨k, e⟩ := int_of_zero h.symm
    exact ⟨k, j, a, Subtype.ext (Prod.ext rfl e.symm)⟩

/-- **The fibre of the lower cover over the origin.** The bijection from the integers sending $k$
to `mark k`. -/
def marked_fibre : ℤ ≃ lower ⁻¹' { hub } := by
  apply Equiv.ofBijective (fun k ↦ ⟨mark k, rfl⟩); constructor
  · intro i j e
    exact_mod_cast
      (show (i : ℝ) = j from congrArg (fun p : lower ⁻¹' { hub } ↦ p.val.val.2) e)
  · rintro ⟨⟨⟨x, r⟩, h⟩, e⟩; change x = hub at e; subst x; rw [read_hub] at h
    obtain ⟨k, eq⟩ := int_of_zero h.symm
    exact ⟨k, Subtype.ext (Subtype.ext (Prod.ext rfl eq))⟩

instance lowerConnected : PathConnectedSpace Lower := by
  have go (x : Lower) : Joined (line 0) x := by
    rcases levels x with ⟨r, rfl⟩ | ⟨k, j, a, rfl⟩
    · exact (PathConnectedSpace.joined (0 : ℝ) r).map lineC
    · have h : Joined (line 0) (copy k j 0) := by
        rw [copy_zero, ← line_int]
        exact (PathConnectedSpace.joined (0 : ℝ) k).map lineC
      exact h.trans ((PathConnectedSpace.joined (0 : T) a).map (copyC ..))
  exact ⟨⟨line 0⟩, fun p q ↦ (go p).symm.trans (go q)⟩

-- Use the nearest integer locally at a tail attachment. At a nonintegral height only
-- the unwrapped first circle is present, so every selected tail coordinate is zero.
private def index (r : ℝ) : ℤ :=
  ⌊r + 1 / 2⌋

private def choiceAt (k : ℤ) : C(Plane, T) :=
  if 0 < k then readout k.toNat else .const _ 0

/-- **Sheet selector of the upper cover.** For a point $(x, r)$ of `Lower`, let
$k = \lfloor r + 1/2 \rfloor$ be the integer nearest to $r$. The selector is the turn coordinate of
$x$ on `petal k` when $k > 0$, and $0$ otherwise. -/
def selector (x : Lower) : T :=
  choiceAt (index x.val.2) x.val.1

private lemma index_int (k : ℤ) : index (k : ℝ) = k :=
  Int.floor_eq_iff.mpr (by constructor <;> linarith)

private lemma index_local (k : ℤ) : ∀ᶠ r : ℝ in 𝓝 (k : ℝ), index r = k := by
  filter_upwards [Ioo_mem_nhds (a := (k : ℝ) - 1 / 4) (b := (k : ℝ) + 1 / 4)
      (by linarith) (by linarith)] with
    r hr
  apply Int.floor_eq_iff.mpr; constructor <;> linarith [hr.1, hr.2]

private lemma choice_line (i : ℤ) (a : T) : choiceAt i (petal 0 a) = 0 := by
  unfold choiceAt; split_ifs with h
  · rw [read_petal, ite_eq_right (show 0 ≠ i.toNat by omega)]
  · rfl

lemma selectorC : Continuous selector := by
  apply continuous_iff_continuousAt.mpr; intro x; by_cases h : wrap x.val.2 = 0
  · obtain ⟨k, hk⟩ := int_of_zero h
    have e : ∀ᶠ y : Lower in 𝓝 x, index y.val.2 = k :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
        (hk ▸ index_local k)
    apply
      (((choiceAt k).continuous.comp
            (continuous_fst.comp
              continuous_subtype_val)).continuousAt).congr_of_eventuallyEq
    filter_upwards [e] with y hy; unfold selector; rw [hy]; rfl
  · have hN : ∀ᶠ y : Lower in 𝓝 x, wrap y.val.2 ≠ 0 :=
      (isOpen_ne_fun (wrap.continuous.comp (continuous_snd.comp continuous_subtype_val))
            continuous_const).eventually_mem
        h
    apply (continuousAt_const (y := (0 : T))).congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    rcases levels y with ⟨r, rfl⟩ | ⟨k, j, a, rfl⟩
    · exact choice_line ..
    · exact (hy (int_zero k)).elim

/-- **The sheet selector as a continuous map.** `selector`, together with its continuity. -/
def selectMap : C(Lower, T) :=
  ⟨selector, selectorC⟩

/-- **The upper cover.** The pullback of `two` along `selectMap`: the pairs $(y, a)$ of a point of
`Lower` and a point of $\mathbb R/\mathbb Z$ with $2a$ equal to the selector of $y$. -/
abbrev Upper :=
  Function.Pullback selectMap two

/-- **Projection of the upper cover.** The first projection from `Upper` to `Lower`. -/
def upper : C(Upper, Lower) :=
  forget selectMap two

/-- **The composite of the two covers.** `lower` after `upper`, from `Upper` to `Plane`. -/
def composite : C(Upper, Plane) :=
  lower.comp upper

lemma upper_cover : IsCoveringMap upper :=
  over_cover _ twoCover

lemma upper_sheets (x : Lower) : Nat.card (upper ⁻¹' { x }) = 2 :=
  (Nat.card_congr (over_fibre selectMap two x)).trans (twoSheets _)

lemma on_line (r : ℝ) : selector (line r) = 0 :=
  choice_line ..

lemma on_copy (k : ℤ) (j : ℕ) (a : T) :
    selector (copy k j a) = if 0 < k ∧ k.toNat = j + 1 then a else 0 := by
  change choiceAt (index (k : ℝ)) (petal (j + 1) a) = _; rw [index_int, choiceAt]
  split_ifs <;>
    first
    | rw [read_petal, ite_eq_left (by omega)]
    | rw [read_petal, ite_eq_right (by omega)]
    | rfl
    | omega

private def tick : C(I, T) :=
  wrap.comp ⟨(↑), continuous_subtype_val⟩

private def semi : C(I, T) :=
  wrap.comp ⟨fun t ↦ t.val / 2, continuous_subtype_val.div_const _⟩

private lemma tick0 : tick 0 = 0 := rfl

private lemma tick1 : tick 1 = 0 :=
  AddCircle.coe_period 1

private lemma semi0 : semi 0 = 0 := by change wrap ((0 : ℝ) / 2) = _; rw [zero_div]; rfl

private lemma semi1 : semi 1 = half := rfl

private lemma cover_semi (t : I) : two (semi t) = tick t :=
  halves t.val

private def sweep (j : ℕ) : C(I, Plane) :=
  (petal j).comp tick

private lemma sweep_start (j : ℕ) : sweep j 0 = hub :=
  petal_zero j

private lemma sweep_stop (j : ℕ) : sweep j 1 = hub := by
  change petal j (tick 1) = _
  rw [tick1, petal_zero]

private lemma swap_connected {Z : Type*} [TopologicalSpace Z] [PathConnectedSpace Z]
    (f : C(Z, T)) (z : Z) (b : f z = 0) (l : C(I, Z)) (h0 : l 0 = z) (h1 : l 1 = z)
    (hl : ∀ t, f (l t) = tick t) : PathConnectedSpace (Function.Pullback f two) := by
  let p := forget f two; have hp : IsCoveringMap p := over_cover f twoCover
  let A : Function.Pullback f two := ⟨(z, 0), b.trans two0.symm⟩
  let B : Function.Pullback f two := ⟨(z, half), b.trans twoHalf.symm⟩
  let Q : Path A B :=
    { toFun := fun t ↦ ⟨(l t, semi t), (hl t).trans (cover_semi t).symm⟩,
      continuous_toFun := (l.continuous.prodMk semi.continuous).subtype_mk _,
      source' := Subtype.ext (Prod.ext h0 semi0),
      target' := Subtype.ext (Prod.ext h1 semi1) }
  have go (x : Function.Pullback f two) : Joined x A := by
    let P := PathConnectedSpace.somePath (p x) z
    let L := hp.liftPath P.toContinuousMap x P.source
    have hzero : L 0 = x := hp.liftPath_zero ..
    have hstop : p (L 1) = z :=
      (congrFun (hp.liftPath_lifts P.toContinuousMap x P.source) 1).trans P.target
    have reach : Joined x (L 1) := ⟨⟨L, hzero, rfl⟩⟩
    have hz : two (L 1).val.2 = 0 :=
      (L 1).property.symm.trans ((congrArg f hstop).trans b)
    rcases ker_two hz with e | e
    · exact (show L 1 = A from Subtype.ext (Prod.ext hstop e)) ▸ reach
    · exact
        reach.trans
          (show Joined (L 1) A by
            rw [show L 1 = B from Subtype.ext (Prod.ext hstop e)]
            exact ⟨Q.symm⟩)
  exact ⟨⟨A⟩, fun x y ↦ (go x).trans (go y).symm⟩

private def lowerCircuit (j : ℕ) : C(I, Lower) :=
  ⟨fun t ↦ copy (j + 1 : ℕ) j (tick t), (copyC ..).comp tick.continuous⟩

private lemma lowerAt (j : ℕ) (t : I) : selector (lowerCircuit j t) = tick t := by
  change selector (copy _ _ _) = _; rw [on_copy, ite_eq_left (by constructor <;> omega)]

private lemma lowerEnds (j : ℕ) :
    lowerCircuit j 0 = mark (j + 1 : ℕ) ∧ lowerCircuit j 1 = mark (j + 1 : ℕ) := by
  constructor
  · exact copy_zero ..
  · change copy _ _ (tick 1) = _; rw [tick1, copy_zero]

instance upperConnected : PathConnectedSpace Upper :=
  swap_connected selectMap (mark 1)
    (by
      change choiceAt (index (1 : ℤ)) hub = 0; unfold choiceAt; split_ifs
      · exact read_hub _
      · rfl)
    (lowerCircuit 0) (lowerEnds 0).1 (lowerEnds 0).2 (lowerAt 0)

/-- **A path over a small circuit.** The path in `Upper` whose `Lower` coordinate at time $t$ is
`copy (j + 1) j t`, running once around the copy of `petal (j + 1)` attached at height $j+1$, and
whose circle coordinate is $t/2$ modulo $1$. -/
def halfLift (j : ℕ) : C(I, Upper) :=
  ⟨fun t ↦ ⟨(lowerCircuit j t, semi t), (lowerAt j t).trans (cover_semi t).symm⟩,
    ((lowerCircuit j).continuous.prodMk semi.continuous).subtype_mk _⟩

lemma projected_half (j : ℕ) (t : I) :
    composite (halfLift j t) = petal (j + 1) (wrap t.val) := by rfl

lemma marked_ends (j : ℕ) :
    ((halfLift j 0).val.1, (halfLift j 0).val.2) = (mark (j + 1 : ℕ), 0) ∧
      ((halfLift j 1).val.1, (halfLift j 1).val.2) = (mark (j + 1 : ℕ), wrap (1 / 2)) :=
  ⟨Prod.ext (lowerEnds j).1 semi0, Prod.ext (lowerEnds j).2 semi1⟩

lemma escaping {U : Set Plane} (h : U ∈ 𝓝 hub) :
    ∃ j : ℕ,
      (∀ t, composite (halfLift j t) ∈ U) ∧
        composite (halfLift j 0) = hub ∧
          composite (halfLift j 1) = hub ∧ halfLift j 1 ≠ halfLift j 0 := by
  obtain ⟨N, sm⟩ := small_circles h
  refine ⟨N, fun t ↦ sm (N + 1) (by omega) _, sweep_start _, sweep_stop _, ?_⟩; intro e
  exact half_ne (semi1.symm.trans ((congrArg (fun x : Upper ↦ x.val.2) e).trans semi0))

lemma not_covering : ¬IsCoveringMap composite := by
  intro h
  obtain ⟨U, hh, ho, cl⟩ := closed_neighborhood h hub
  obtain ⟨j, hj, a, b, ne⟩ := escaping (ho.mem_nhds hh)
  exact ne (cl (halfLift j) hj (b.trans a.symm))

lemma lift_unique (γ : C(I, Plane)) (e : Upper) (h : γ 0 = composite e) :
    ∃! L : C(I, Upper), composite ∘ L = γ ∧ L 0 = e :=
  unique_path upper_cover lower_cover γ e h

/-- **Coordinate double covers.** The pullback of `two` along `readout j`: the pairs $(x, a)$ of a
point of `Plane` and a point of $\mathbb R/\mathbb Z$ with $2a$ equal to the turn coordinate of $x$
on `petal j`. -/
abbrev Double (j : ℕ) :=
  Function.Pullback (readout j) two

/-- **Projection of a coordinate double cover.** The first projection from `Double j` to `Plane`. -/
def doubleProjection (j : ℕ) : C(Double j, Plane) :=
  forget (readout j) two

lemma double_cover (j : ℕ) : IsCoveringMap (doubleProjection j) :=
  over_cover _ twoCover

lemma double_sheets (j : ℕ) (x : Plane) :
    Nat.card ((doubleProjection j) ⁻¹' { x }) = 2 :=
  (Nat.card_congr (over_fibre (readout j) two x)).trans (twoSheets _)

instance doubleConnected (j : ℕ) : PathConnectedSpace (Double j) :=
  swap_connected (readout j) hub (read_hub j) (sweep j) (sweep_start _) (sweep_stop _)
    (fun t ↦ (read_petal j j (tick t)).trans (ite_eq_left rfl))

private lemma open_lift {Z : Type*} [TopologicalSpace Z] {p : Z → Plane}
    (hp : IsCoveringMap p) (w : Z) (hw : p w = hub) :
    ∃ j : ℕ, ∃ v : C(I, Z), p ∘ v = sweep j ∧ v 0 = w ∧ v 1 = w := by
  obtain ⟨U, hh, ho, cl⟩ := closed_neighborhood hp hub
  obtain ⟨j, hj⟩ := small_circles (ho.mem_nhds hh)
  have e : (sweep j) 0 = p w := (sweep_start j).trans hw.symm
  let L := hp.liftPath (sweep j) w e; have eq : p ∘ L = sweep j := hp.liftPath_lifts ..
  have at0 : L 0 = w := hp.liftPath_zero ..
  have pt (t : I) : p (L t) = sweep j t := congrFun eq t
  refine ⟨j, L, eq, at0, ?_⟩; rw [← at0]
  apply cl _ (fun t ↦ (pt t) ▸ hj j le_rfl (tick t))
  exact (pt 1).trans ((sweep_stop j).trans ((sweep_start j).symm.trans (pt 0).symm))

/-- **One turn around a circle.** The loop at `hub` given by $t \mapsto$ `petal j t`. -/
def circuit (j : ℕ) : Path hub hub :=
  ⟨sweep j, sweep_start j, sweep_stop j⟩

lemma double_flip (j : ℕ) (l : C(I, Double j)) (h : doubleProjection j ∘ l = circuit j) :
    (l 1).val.2 = (l 0).val.2 + wrap (1 / 2) := by
  let f : C(I, T) :=
    ⟨fun t ↦ (l t).val.2,
      continuous_snd.comp (continuous_subtype_val.comp l.continuous)⟩
  let g : C(I, T) :=
    ⟨fun t ↦ (l 0).val.2 + semi t, continuous_const.add semi.continuous⟩
  have e (t : I) : two (f t) = tick t :=
    (l t).property.symm.trans
      ((congrArg (readout j) (congrFun h t)).trans
        ((read_petal j j _).trans (ite_eq_left rfl)))
  have fg : f = g := by
    apply ContinuousMap.ext; apply congrFun
    apply twoCover.eq_of_comp_eq f.continuous g.continuous (a := 0)
    · funext t
      change two (f t) = two ((l 0).val.2 + semi t)
      rw [e,
        show two ((l 0).val.2 + semi t) = (2 : ℕ) • (l 0).val.2 + two (semi t) from
          nsmul_add ..,
        show (2 : ℕ) • (l 0).val.2 = 0 from (e 0).trans tick0, zero_add]
      exact (cover_semi t).symm
    · change (l 0).val.2 = (l 0).val.2 + semi 0
      rw [semi0, add_zero]
  exact DFunLike.congr_fun fg 1

private lemma not_closed_over (j : ℕ) (P : C(I, Double j))
    (e : (doubleProjection j) ∘ P = sweep j) : P 1 ≠ P 0 := by
  intro h
  have v := (double_flip j P e); rw [h] at v
  exact
    half_ne
      (add_left_cancel (a := (P 0).val.2)
        (show (P 0).val.2 + half = (P 0).val.2 + 0 by rw [add_zero]; exact v.symm))

lemma no_dominating_cover {Z : Type*} [TopologicalSpace Z] (p : C(Z, Plane))
    (hp : IsCoveringMap p) (w : Z) (hw : p w = hub) :
    ∃ j : ℕ, ¬∃ f : C(Z, Double j), (doubleProjection j).comp f = p := by
  obtain ⟨j, L, e, at0, at1⟩ := open_lift hp w hw; refine ⟨j, ?_⟩; rintro ⟨f, hf⟩
  let v := f.comp L; apply not_closed_over j v _ (congrArg f (at1.trans at0.symm))
  funext t; exact (DFunLike.congr_fun hf (L t)).trans (congrFun e t)

private lemma not_null {Z : Type*} [TopologicalSpace Z] {x : Z} (l : Path x x)
    (f : C(Z, T)) (hl : ∀ t, f (l t) = tick t) : ¬l.Homotopic (Path.refl x) := by
  intro H; let p := l.map f.continuous; let q := (Path.refl x).map f.continuous
  have h : f x = 0 := by rw [← l.source]; exact (hl 0).trans tick0
  let ident : C(I, ℝ) := ⟨(↑), continuous_subtype_val⟩
  have u := AddCircle.windingNumber_eq_div p ident (funext fun t ↦ (hl t).symm)
  have v :=
    AddCircle.windingNumber_eq_div q (ContinuousMap.const I (0 : ℝ))
      (funext fun t ↦ h.symm)
  have eq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
    Quotient.sound (H.map f)
  change
    ((AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p)) : ℤ) : ℝ) =
      (1 - 0) / 1 at u
  change
    ((AddCircle.windingNumber (FundamentalGroup.fromPath (.mk q)) : ℤ) : ℝ) =
      (0 - 0) / 1 at v
  rw [eq] at u; linarith

lemma circuit_read (j k : ℕ) (t : I) :
    readout k (circuit j t) = if j = k then wrap t.val else 0 :=
  read_petal ..

lemma circuit_essential (j : ℕ) : ¬(circuit j).Homotopic (Path.refl hub) :=
  not_null _ (readout j) (fun t ↦ (read_petal j j (tick t)).trans (ite_eq_left rfl))

lemma no_semilocal : ¬SemilocallySimplyConnectedSpace Plane := by
  intro h
  obtain ⟨U, hu, cl⟩ := h.exists_mem_nhds hub; obtain ⟨j, hj⟩ := small_circles hu
  exact circuit_essential j (cl (circuit j) (fun t ↦ hj j le_rfl (tick t)))

lemma missing_double {Z : Type*} [TopologicalSpace Z] [Nonempty Z] (p : C(Z, Plane))
    (hp : IsCoveringMap p) : ∃ j, ¬∃ f : C(Z, Double j), (doubleProjection j).comp f = p := by
  obtain ⟨w, hw⟩ := hp.surjective hub; exact no_dominating_cover p hp w hw

lemma no_simply_connected_cover {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (p : C(Z, Plane)) : ¬IsCoveringMap p := by
  intro hp; obtain ⟨w, hw⟩ := hp.surjective hub
  obtain ⟨j, L, e, l0, l1⟩ := open_lift hp w hw; let Q : Path w w := ⟨L, l0, l1⟩
  have rd (t : I) : ((readout j).comp p) (Q t) = tick t := by
    change readout j (p (L t)) = _
    rw [show p (L t) = petal j (tick t) from congrFun e t, read_petal, ite_eq_left rfl]
  exact
    not_null Q _ rd
      (SimplyConnectedSpace.paths_homotopic Q (Path.refl w))

-- Readouts for the two parts of the pictured lower space; the integer mark is their intersection.
lemma lower_line (r : ℝ) : lower (line r) = petal 0 (wrap r) := by rfl

lemma lower_copy (k : ℤ) (j : ℕ) (a : T) : lower (copy k j a) = petal (j + 1) a := by rfl

lemma copy_eq (k l : ℤ) (j i : ℕ) (a b : T) :
    copy k j a = copy l i b ↔ k = l ∧ petal (j + 1) a = petal (i + 1) b := by
  constructor
  · intro h; have e : (k : ℝ) = l := congrArg (fun z : Lower ↦ z.val.2) h
    exact ⟨Int.cast_injective (α := ℝ) e, congrArg lower h⟩
  · rintro ⟨rfl, v⟩
    exact Subtype.ext (Prod.ext v rfl)

lemma line_eq_copy (r : ℝ) (k : ℤ) (j : ℕ) (a : T) :
    line r = copy k j a ↔ r = k ∧ a = 0 := by
  constructor
  · intro e; have v : r = k := congrArg (fun z : Lower ↦ z.val.2) e; refine ⟨v, ?_⟩
    have w := congrArg (fun z : Lower ↦ readout (j + 1) (lower z)) e
    change readout (j + 1) (petal 0 _) = readout (j + 1) (petal (j + 1) a) at w
    rw [read_petal, read_petal, ite_eq_left rfl,
      ite_eq_right (Nat.succ_ne_zero _).symm] at w
    exact w.symm
  · rintro ⟨rfl, rfl⟩
    rw [line_int, copy_zero]
      -- Unwrap any one circle instead: only its own positive circuit translates the integer height.

-- Unwrap any one circle instead: only its own positive circuit translates the integer height.
/-- **Unwrapping another circle.** The pullback of `wrap` along `readout j`. -/
abbrev unwrapped (j : ℕ) :=
  Function.Pullback (readout j) wrap

/-- **Projection of `unwrapped j`.** The first projection from `unwrapped j` to `Plane`. -/
def unroll (j : ℕ) : C(unwrapped j, Plane) :=
  forget (readout j) wrap

lemma unroll_cover (j : ℕ) : IsCoveringMap (unroll j) :=
  over_cover _ (AddCircle.isCoveringMap_coe (1 : ℝ))

/-- **Lifts of circuits to `unwrapped j`.** The path in `unwrapped j` over `circuit i` whose height
at time $t$ is $m + t$ if $i = j$ and $m$ otherwise. -/
def climb (j i : ℕ) (m : ℤ) : C(I, unwrapped j) := by
  let ht : C(I, ℝ) :=
    if i = j then ⟨fun t ↦ (m : ℝ) + t.val, continuous_const.add continuous_subtype_val⟩
    else .const _ m
  have eq (t : I) : readout j (sweep i t) = wrap (ht t) := by
    change readout j (petal i (tick t)) = _; rw [read_petal]; by_cases h : i = j
    · rw [ite_eq_left h]; simp only [ht, ite_eq_left h]
      change (t.val : T) = (((m : ℝ) + t.val : ℝ) : T); rw [AddCircle.coe_add]
      change _ = wrap (m : ℝ) + _; rw [int_zero, zero_add]
    · rw [ite_eq_right h]; simp only [ht, ite_eq_right h]; exact (int_zero m).symm
  exact
    ⟨fun t ↦ ⟨(sweep i t, ht t), eq t⟩,
      ((sweep i).continuous.prodMk ht.continuous).subtype_mk _⟩

lemma climb_at (j i : ℕ) (m : ℤ) (t : I) :
    unroll j (climb j i m t) = circuit i t ∧
      ((climb j i m t) : Function.Pullback (readout j) wrap).val.2 =
        (m : ℝ) + (if i = j then t.val else 0) := by
  refine ⟨rfl, ?_⟩
  by_cases h : i = j <;> simp [climb, h]

-- The full tail above an integer, including the hub, is a copy with the subspace topology.
/-- **The tail of the earring.** The points of `Plane` whose turn coordinate on `petal 0` is $0$. -/
abbrev Tail :=
  { x : Plane // readout 0 x = 0 }

/-- **Attaching the tail at height $k$.** The map from `Tail` to `Lower` sending $x$ to $(x, k)$. -/
def attachment (k : ℤ) : C(Tail, Lower) :=
  ⟨fun x ↦ ⟨(x.val, k), x.property.trans (int_zero k).symm⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- **The tail at an integer height.** The homeomorphism from `Tail` onto the points of `Lower` at
height $k$, given by `attachment k`. -/
def tailAt (k : ℤ) : Tail ≃ₜ { x : Lower // x.val.2 = (k : ℝ) } where
  toFun x := ⟨attachment k x, rfl⟩
  invFun
    x :=
    ⟨x.val.val.1, x.val.property.trans ((congrArg wrap x.property).trans (int_zero k))⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))
  continuous_toFun := (attachment k).continuous.subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _

lemma line_embedding : IsEmbedding line :=
  (show LeftInverse (fun x : Lower ↦ x.val.2) line from fun _ ↦ rfl).isEmbedding
    (continuous_snd.comp continuous_subtype_val) lineC

lemma tail_at (k : ℤ) (x : Tail) :
    ((tailAt k x).val.val.1, (tailAt k x).val.val.2) = (x.val, (k : ℝ)) := by rfl

lemma wrap_eq (r : ℝ) : wrap r = (r : T) := by rfl

lemma hub_coordinates : hub.val = 0 := plot_origin

lemma fibre_at (k : ℤ) : (marked_fibre k).val = mark k := by rfl

lemma positive_half_ne_zero : wrap (1 / 2) ≠ 0 := half_ne

lemma composite_at (x : Upper) : composite x = lower (upper x) := by rfl

lemma lower_equation (x : Lower) : readout 0 (lower x) = wrap x.val.2 := x.property

lemma upper_equation (x : Upper) : selector (upper x) = (2 : ℕ) • x.val.2 := x.property

lemma mark_at (k : ℤ) : (mark k).val = (hub, (k : ℝ)) := by rfl

lemma lower_infinite (x : Plane) : Infinite (lower ⁻¹' { x }) := by
  let c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath hub x)
  exact
    Infinite.of_injective ((lower_cover.monodromy c) ∘ marked_fibre)
      ((lower_cover.monodromy_bijective c).injective.comp marked_fibre.injective)

-- Package the comparison and the fixed counterexample in a single statement.
universe u v w
/-- **When does a circuit change sheets?**

For two surjective coverings, finite fibres of the lower map suffice for the composite to be
covering. If both maps have finite fibres, so does the composite.

Over the planar Hawaiian earring there is a fixed infinite-sheeted cover followed upstairs by
a double cover, both with path-connected total spaces. Their composite is not a cover. Every
neighborhood of the common origin contains a circuit with a nonclosed composite lift, yet every
path has a unique composite lift from each specified point over its start.

For any ordinary cover marked over the origin there is a connected double cover to which it
has no continuous map over the base. The earring is locally path-connected, is not semilocally
simply connected, and has no simply connected ordinary cover.

Source: The noncovering composite over this shrinking wedge is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, §1.3, Exercise 6,
printed p. 79; the exercise also notes unique path lifting.
The plane circles and their retractions follow Example 1.25, p. 49. The finite-fibre comparison
and the varying-double obstruction are derived here following the existing ATLAS treatment. -/
lemma circuit_changes_sheets :
    (∀ {E : Type u} {M : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace M]
      [TopologicalSpace B] (p : E → M) (q : M → B), IsCoveringMap p → IsCoveringMap q →
      Surjective p → Surjective q → (∀ b, Finite (q ⁻¹' {b})) → IsCoveringMap (q ∘ p) ∧
        ((∀ y, Finite (p ⁻¹' {y})) → ∀ b, Finite ((q ∘ p) ⁻¹' {b}))) ∧
    (IsCoveringMap lower ∧ IsCoveringMap upper ∧ PathConnectedSpace Lower ∧
      PathConnectedSpace Upper ∧ (∀ x, Infinite (lower ⁻¹' {x})) ∧
      (∀ x, Nat.card (upper ⁻¹' {x}) = 2) ∧ ¬IsCoveringMap composite) ∧
    (∀ γ : C(I, Plane), ∀ e : Upper, γ 0 = composite e →
      ∃! L : C(I, Upper), composite ∘ L = γ ∧ L 0 = e) ∧
    (∀ U ∈ 𝓝 hub, ∃ j : ℕ, (∀ t, composite (halfLift j t) ∈ U) ∧
      composite (halfLift j 0) = hub ∧ composite (halfLift j 1) = hub ∧
      halfLift j 1 ≠ halfLift j 0) ∧
    (∀ {Z : Type u} [TopologicalSpace Z] (p : C(Z, Plane)), IsCoveringMap p →
      ∀ w : Z, p w = hub → ∃ j : ℕ, IsCoveringMap (doubleProjection j) ∧
        PathConnectedSpace (Double j) ∧ (∀ x, Nat.card ((doubleProjection j) ⁻¹' {x}) = 2) ∧
        ¬∃ f : C(Z, Double j), (doubleProjection j).comp f = p) ∧
    LocallyPathConnectedSpace Plane ∧ ¬SemilocallySimplyConnectedSpace Plane ∧
    ∀ {Z : Type u} [TopologicalSpace Z] [SimplyConnectedSpace Z] (p : C(Z, Plane)),
      ¬IsCoveringMap p := by
  refine
    ⟨?_,
      ⟨lower_cover, upper_cover, lowerConnected, upperConnected, lower_infinite,
        upper_sheets, not_covering⟩,
      lift_unique, fun _ ↦ escaping, ?_, locallyConnectedPaths, no_semilocal, fun _ ↦
      no_simply_connected_cover _⟩
  · intro E M B _ _ _ p q hp hq sp sq hfin
    exact ⟨finite_lower hp hq sp sq hfin, fun h ↦ finite_total h hfin⟩
  · intro Z _ p hp w hw; obtain ⟨j, hj⟩ := no_dominating_cover p hp w hw
    exact ⟨j, double_cover j, doubleConnected j, double_sheets j, hj⟩

end EarringCircuit
