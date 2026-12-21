/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MarkedDiskCoordinates
public import MathlibExt.Topology.Covering.CyclicWedge
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic

/-! # Boundary maps of the disk with two boundary marks identified -/
public noncomputable section
open Set Function Topology Metric
namespace PinchedDisk
local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "I" => unitInterval
local notation "T" => UnitAddCircle
/-- Two distinct points of the unit circle, the marks to be identified. -/
structure Marks where
  first : Circle
  second : Circle
  distinct : first ≠ second

namespace Marks
variable (m : Marks)

/-- The disk point $p$ is one of the two marks. -/
def ends (p : Disk) :=
  p = rimPoint m.first ∨ p = rimPoint m.second

/-- The equivalence relation on the closed unit disk that identifies the two marks with each other
and nothing else. -/
def glue : Setoid Disk where
  r p q := p = q ∨ m.ends p ∧ m.ends q
  iseqv :=
    ⟨fun _ ↦ .inl rfl, fun h ↦ h.elim (fun e ↦ .inl e.symm) (fun e ↦ .inr e.symm), by
      rintro p q r (rfl | ⟨a, b⟩) e
      · exact e
      · rcases e with rfl | ⟨_, c⟩
        · exact .inr ⟨a, b⟩
        · exact .inr ⟨a, c⟩⟩

/-- The quotient of the closed unit disk by `glue`: the disk with its two marks identified. -/
abbrev Space :=
  Quotient m.glue

/-- The quotient map from the closed unit disk to `m.Space`. -/
def proj : C(Disk, m.Space) :=
  ⟨Quotient.mk m.glue, continuous_quot_mk⟩

/-- Two disk points have the same image in `m.Space` exactly when they are equal or both are
marks. -/
lemma proj_eq (p q : Disk) :
    m.proj p = m.proj q ↔
      p = q ∨
        (p = rimPoint m.first ∨ p = rimPoint m.second) ∧
          (q = rimPoint m.first ∨ q = rimPoint m.second) :=
  Quotient.eq

-- Two coordinates separate the quotient: off its two zeros, the polynomial and
-- its product with the input determine that input.
private def prodRoot (p : Disk) :=
  (p.val - m.first.val) * (p.val - m.second.val)

private lemma root_zero (p : Disk) : m.prodRoot p = 0 ↔ m.ends p := by
  unfold prodRoot ends; rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
  change (p.val = (rimPoint m.first).val ∨ p.val = (rimPoint m.second).val) ↔ _
  exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

/-- The disk with its two marks identified is a Hausdorff space. -/
instance hausdorff : T2Space m.Space := by
  let f (p : Disk) := (m.prodRoot p, p.val * m.prodRoot p)
  have c : Continuous (m.prodRoot) :=
    (continuous_subtype_val.sub continuous_const).mul
      (continuous_subtype_val.sub continuous_const)
  have compat (a b : Disk) (h : m.glue.r a b) : f a = f b := by
    rcases h with rfl | ⟨u, v⟩
    · rfl
    · dsimp [f]
      rw [(m.root_zero a).mpr u, (m.root_zero b).mpr v, mul_zero, mul_zero]
  apply
    T2Space.of_injective_continuous (f := Quotient.lift f compat) _
      ((c.prodMk (continuous_subtype_val.mul c)).quotient_lift compat)
  rintro ⟨a⟩ ⟨b⟩ h; change f a = f b at h
  have eq : m.prodRoot a = m.prodRoot b := congrArg Prod.fst h
  have e : a.val * m.prodRoot a = b.val * m.prodRoot b := congrArg Prod.snd h
  rw [eq] at e
  apply Quotient.sound; by_cases hz : m.prodRoot b = 0
  · exact .inr ⟨(m.root_zero a).mp (eq.trans hz), (m.root_zero b).mp hz⟩
  · exact .inl (Subtype.ext (mul_right_cancel₀ hz e))

/-- The image in `m.Space` of the unit circle. -/
def rim : Set m.Space :=
  m.proj '' {p | onRim p}

/-- The image boundary `m.rim`, as a subspace of `m.Space`. -/
abbrev Boundary :=
  m.rim

private def chart : Disk ≃ₜ Disk :=
  (exists_chart _ _ m.distinct).choose

private lemma chart_left : m.chart left = rimPoint m.first :=
  (exists_chart _ _ m.distinct).choose_spec.1

private lemma chart_right : m.chart right = rimPoint m.second :=
  (exists_chart _ _ m.distinct).choose_spec.2.1

private lemma chart_rim (p : Disk) : onRim (m.chart p) ↔ onRim p :=
  (exists_chart _ _ m.distinct).choose_spec.2.2.1 p

private def coord (t : I) : ℝ :=
  2 * t.val - 1

private def height (t : I) : ℝ :=
  √(1 - coord t ^ 2)

private lemma hc (t : I) : coord t ^ 2 ≤ 1 := by
  have a := t.property.1
  have b := t.property.2; dsimp [coord]; nlinarith [mul_nonneg a (sub_nonneg.mpr b)]

private lemma hsq (t : I) : height t ^ 2 = 1 - coord t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (hc t))

private lemma hnn (t : I) : 0 ≤ height t :=
  Real.sqrt_nonneg _

private lemma coordC : Continuous coord :=
  (continuous_const.mul continuous_subtype_val).sub continuous_const

private lemma heightC : Continuous height :=
  (continuous_const.sub (coordC.pow 2)).sqrt

-- The square sweeps the disk on vertical chords. At the left and right tips
-- each entire parameter edge collapses before the two tips are identified.
private def raw (s t : I) : Disk :=
  ⟨⟨coord t, coord s * height t⟩, by
    rw [mem_closedBall, dist_zero_right]
    let z : ℂ := ⟨coord t, coord s * height t⟩; have e := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at e; change ‖z‖ ≤ 1; dsimp [z] at e ⊢
    nlinarith only [e, hsq t, mul_nonneg (sq_nonneg (height t)) (sub_nonneg.mpr (hc s))]⟩

private lemma rawC : Continuous (Function.uncurry raw) :=
  (Complex.equivRealProdCLM.symm.continuous.comp
        ((coordC.comp continuous_snd).prodMk
          ((coordC.comp continuous_fst).mul (heightC.comp continuous_snd)))).subtype_mk
    _

private lemma raw_left (s : I) : raw s 0 = left := by
  apply Subtype.ext
  apply Complex.ext <;> simp [raw, coord, height, left]

private lemma raw_right (s : I) : raw s 1 = right := by
  apply Subtype.ext
  apply Complex.ext <;> norm_num [raw, coord, height, right]

private def EndPt (t : I) :=
  t = 0 ∨ t = 1

private lemma trivialHeight (t : I) : height t = 0 ↔ EndPt t := by
  constructor
  · intro h; have a := hsq t; rw [h, zero_pow (by decide), eq_comm] at a
    have e : t.val * (t.val - 1) = 0 := by dsimp [coord] at a; nlinarith
    rcases mul_eq_zero.mp e with u | v
    · exact .inl (Subtype.ext u)
    · exact .inr (Subtype.ext (sub_eq_zero.mp v))
  · rintro (rfl | rfl) <;> norm_num [height, coord]

private lemma coord_inj : Injective coord := by
  intro t u e; apply Subtype.ext
  dsimp [coord] at e; linarith

private lemma raw_eq {s t u v : I} : raw s t = raw u v ↔ t = v ∧ (EndPt t ∨ s = u) := by
  constructor
  · intro eq; have tv : t = v := coord_inj (congrArg (fun p : Disk ↦ p.val.re) eq)
    subst v; refine ⟨rfl, ?_⟩
    have h : coord s * height t = coord u * height t :=
      congrArg (fun p : Disk ↦ p.val.im) eq
    by_cases z : height t = 0
    · exact .inl ((trivialHeight t).mp z)
    · exact .inr (coord_inj (mul_right_cancel₀ z h))
  · rintro ⟨rfl, (h | rfl)⟩
    · rcases h with rfl | rfl <;>
        first
        | rw [raw_left, raw_left]
        | rw [raw_right, raw_right]
    · rfl

private lemma raw_onto : Surjective (Function.uncurry raw) := by
  intro p; let x := p.val.re; let y := p.val.im
  have e : x ^ 2 + y ^ 2 ≤ 1 := by
    have h := p.property
    rw [mem_closedBall, dist_zero_right] at h
    have eq := Complex.normSq_eq_norm_sq p.val; rw [Complex.normSq_apply] at eq
    dsimp [x, y]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + ‖p.val‖ by positivity)]
  let t : I :=
    ⟨(x + 1) / 2, by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1)]⟩
  have xt : coord t = x := by dsimp [coord, t]; ring
  have hs := hsq t; rw [xt] at hs; by_cases hz : height t = 0
  · have yz : y = 0 := by nlinarith [sq_nonneg y]
    refine ⟨(0, t), Subtype.ext (Complex.ext xt ?_)⟩; change coord 0 * height t = y
    rw [hz, mul_zero, yz]
  · have pos := lt_of_le_of_ne (hnn t) (Ne.symm hz)
    have yl : -height t ≤ y := by
      nlinarith [sq_nonneg (y + height t), sq_nonneg (y - height t)]
    have yu : y ≤ height t := by
      nlinarith [sq_nonneg (y + height t), sq_nonneg (y - height t)]
    let s : I :=
      ⟨(y / height t + 1) / 2,
        by
        have a : (-1 : ℝ) ≤ y / height t := (le_div_iff₀ pos).mpr (by linarith)
        have b : y / height t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
        constructor <;> linarith⟩
    refine ⟨(s, t), Subtype.ext (Complex.ext xt ?_)⟩; change coord s * height t = y
    dsimp [coord, s]; field_simp; ring

/-- The square parametrization of `m.Space`. It sends $(s,t)$ to the image of the disk point
$(2t-1,(2s-1)\sqrt{1-(2t-1)^2})$ under a fixed homeomorphism of the disk taking $-1$ and $1$
to the first and second marks (chosen with `exists_chart`), followed by `proj`. -/
def sheet (p : I × I) : m.Space :=
  m.proj (m.chart (raw p.1 p.2))

private lemma sheetQ : IsQuotientMap m.sheet := by
  apply IsQuotientMap.of_surjective_continuous
  · intro q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q; obtain ⟨u, h⟩ := raw_onto (m.chart.symm p)
    exact ⟨u, congrArg m.proj ((congrArg m.chart h).trans (m.chart.apply_symm_apply p))⟩
  · exact m.proj.continuous.comp (m.chart.continuous.comp rawC)

private lemma mark_iff (s t : I) : m.ends (m.chart (raw s t)) ↔ EndPt t := by
  unfold ends
  rw [← m.chart_left, ← m.chart_right, ← raw_left 0, ← raw_right 0,
    m.chart.injective.eq_iff, m.chart.injective.eq_iff, raw_eq, raw_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact .inl h
    · exact .inr h
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, .inl (.inl rfl)⟩
    · exact .inr ⟨rfl, .inl (.inr rfl)⟩

private lemma sheet_eq (s t u v : I) :
    m.sheet (s, t) = m.sheet (u, v) ↔ (EndPt t ∧ EndPt v) ∨ (s = u ∧ t = v) := by
  change m.proj _ = m.proj _ ↔ _; rw [m.proj_eq]; change _ ∨ m.ends _ ∧ m.ends _ ↔ _
  rw [m.chart.injective.eq_iff, raw_eq, m.mark_iff, m.mark_iff]; aesop

private lemma coordFull (s : I) : coord s ^ 2 = 1 ↔ EndPt s := by
  rw [← trivialHeight]
  have e := hsq s; constructor <;> intro w <;> nlinarith [hnn s]

private lemma rim_raw (s t : I) : onRim (raw s t) ↔ EndPt s ∨ EndPt t := by
  let z := (raw s t).val; have e := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at e
  change coord t * coord t + (coord s * height t) * (coord s * height t) = ‖z‖ ^ 2 at e
  rw [← coordFull, ← trivialHeight]; change ‖z‖ = 1 ↔ _
  have eq : ‖z‖ ^ 2 - 1 = (coord s ^ 2 - 1) * height t ^ 2 := by
    nlinarith only [e, hsq t]
  constructor
  · intro w; rw [w, one_pow, sub_self, eq_comm, mul_eq_zero] at eq; rcases eq with a | b
    · exact .inl (sub_eq_zero.mp a)
    · right; nlinarith
  · rintro (w | w) <;> rw [w] at eq <;>
        simp only [sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq <;>
      nlinarith [norm_nonneg z]

private def endpoint : Bool → I
  | false => 0
  | true => 1

private lemma isEnd (i : Bool) : EndPt (endpoint i) := by
  cases i
  · exact .inl rfl
  · exact .inr rfl

private def arcAt (i : Bool) (t : I) : m.Boundary :=
  ⟨m.sheet (endpoint i, t),
    ⟨m.chart (raw (endpoint i) t),
      (m.chart_rim _).mpr ((rim_raw ..).mpr (.inl (isEnd i))), rfl⟩⟩

/-- The point `m.sheet (0, 0)` of `m.Boundary`. `identified_base` shows that it is the image of
each of the two marks. -/
def base : m.Boundary :=
  m.arcAt false 0

private lemma weld (s : I) (t : I) (h : EndPt t) : m.sheet (s, t) = m.base.val :=
  (m.sheet_eq ..).mpr (.inl ⟨h, .inl rfl⟩)

/-- The two boundary loops at `m.base`: `arc i` sends $t$ to `m.sheet (s, t)` with $s=0$ when $i$
is false and $s=1$ when $i$ is true. `original_arc_at` identifies them with the two boundary
arcs of the disk, each run from the first mark to the second. -/
def arc (i : Bool) : Path m.base m.base where
  toFun := m.arcAt i
  continuous_toFun :=
    (m.sheetQ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  source' := Subtype.ext (m.weld _ _ (.inl rfl))
  target' := Subtype.ext (m.weld _ _ (.inr rfl))

private lemma arcSurj : Surjective (fun p : Bool × I ↦ m.arc p.1 p.2) := by
  rintro ⟨z, ⟨p, h, rfl⟩⟩; obtain ⟨⟨s, t⟩, eq⟩ := raw_onto (m.chart.symm p)
  have e : m.chart (raw s t) = p :=
    (congrArg m.chart eq).trans (m.chart.apply_symm_apply _)
  change onRim p at h; rw [← e, m.chart_rim, rim_raw] at h; rcases h with (hs | hs) | ht
  · subst s; exact ⟨(false, t), Subtype.ext (congrArg m.proj e)⟩
  · subst s; exact ⟨(true, t), Subtype.ext (congrArg m.proj e)⟩
  · exact ⟨(false, 0), Subtype.ext ((m.weld s t ht).symm.trans (congrArg m.proj e))⟩

private def arcs : C(Bool × I, m.Boundary) :=
  ⟨fun p ↦ m.arc p.1 p.2,
    continuous_prod_of_discrete_left.mpr (fun i ↦ (m.arc i).continuous)⟩

private lemma arcsQ : IsQuotientMap m.arcs :=
  .of_surjective_continuous m.arcSurj m.arcs.continuous

private lemma arc_eq (i j : Bool) (t v : I) :
    m.arc i t = m.arc j v ↔ (EndPt t ∧ EndPt v) ∨ (i = j ∧ t = v) := by
  rw [Subtype.ext_iff]; change m.sheet (endpoint i, t) = m.sheet (endpoint j, v) ↔ _
  rw [m.sheet_eq]
  have inj : Injective endpoint := by intro a b; cases a <;> cases b <;> simp [endpoint]
  rw [inj.eq_iff]

private def sq : C(I × I, m.Space) :=
  ⟨m.sheet, m.sheetQ.continuous⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- The map $f$ extends to a continuous map on `m.Space` with the same values on `m.Boundary`. -/
@[expose]
def Extends (f : C(m.Boundary, Y)) :=
  ∃ F : C(m.Space, Y), ∀ x : m.Boundary, F x.val = f x

/-- **Exact extension of a boundary map from a disk with two boundary points identified.**

A continuous map from the image boundary to a topological space extends with its boundary
values unchanged if and only if the images of the two marked boundary arcs are homotopic with
endpoints fixed. Both arcs run from the first marked point to the second before
identification.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma extension_iff (f : C(m.Boundary, Y)) :
    m.Extends f ↔
      ((m.arc false).map f.continuous).Homotopic ((m.arc true).map f.continuous) := by
  constructor
  · rintro ⟨F, h⟩; let H (x : I × I) := F (m.sheet x)
    refine
      ⟨{ toFun := H, continuous_toFun := F.continuous.comp m.sheetQ.continuous,
          map_zero_left := fun t ↦ h (m.arc false t),
          map_one_left := fun t ↦ h (m.arc true t), prop' := ?_ }⟩
    intro s t et; change F (m.sheet (s, t)) = f (m.arc false t); rw [← h]
    apply congrArg F; exact (m.weld s t et).trans (m.weld (endpoint false) t et).symm
  · rintro ⟨H⟩
    have factor : FactorsThrough H.toContinuousMap m.sq :=
      by
      rintro ⟨s, t⟩ ⟨u, v⟩ eq; rcases (m.sheet_eq ..).mp eq with ⟨ht, hv⟩ | ⟨rfl, rfl⟩
      · have atEnd (r a : I) (ha : EndPt a) : H (r, a) = f m.base := by
          have e : H (r, a) = f (m.arc false a) := H.prop' r a ha; rw [e]
          rcases ha with rfl | rfl
          · exact congrArg f (m.arc false).source
          · exact congrArg f (m.arc false).target
        exact (atEnd s t ht).trans (atEnd u v hv).symm
      · rfl
    let F := m.sheetQ.lift (f := m.sq) H.toContinuousMap factor
    have fe (x : I × I) : F (m.sheet x) = H x :=
      DFunLike.congr_fun (m.sheetQ.lift_comp H.toContinuousMap factor) x
    refine ⟨F, ?_⟩; intro x; obtain ⟨⟨i, t⟩, rfl⟩ := m.arcSurj x
    change F (m.sheet (endpoint i, t)) = _; rw [fe]; cases i
    · exact H.map_zero_left t
    · exact H.map_one_left t

/-- **A circle-valued boundary map extends exactly when its two windings agree.**

For the disk with two distinct boundary points identified, a given map from the image boundary
to the circle extends exactly when its windings on the two marked arcs are equal. The arcs
have the same orientation from the first original mark to the second.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma winding_criterion (f : C(m.Boundary, T)) :
    m.Extends f ↔
      AddCircle.windingNumber
          (FundamentalGroup.fromPath (.mk ((m.arc false).map f.continuous))) =
        AddCircle.windingNumber
          (FundamentalGroup.fromPath (.mk ((m.arc true).map f.continuous))) := by
  rw [m.extension_iff]
  let a := FundamentalGroup.fromPath (.mk ((m.arc false).map f.continuous))
  let b := FundamentalGroup.fromPath (.mk ((m.arc true).map f.continuous))
  have eq : a = b ↔ AddCircle.windingNumber a = AddCircle.windingNumber b :=
    ((AddCircle.windingNumberIso (f m.base)).injective.eq_iff.trans
        Multiplicative.toAdd.injective.eq_iff.symm).symm
  rw [← eq]
  exact
    ⟨fun h ↦ congrArg FundamentalGroup.fromPath (Quotient.sound h), fun h ↦
      Quotient.exact (congrArg CategoryTheory.End.asHom h)⟩

private def clock : C(I, T) :=
  ⟨fun t ↦ (t.val : T), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

private lemma clock0 : clock 0 = 0 := rfl

private lemma clock1 : clock 1 = 0 :=
  AddCircle.coe_period 1

private lemma clockEnd {t : I} : clock t = 0 ↔ EndPt t := by
  constructor
  · intro h; obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff ..).mp h
    rw [zsmul_eq_mul, mul_one] at hn; have l : (0 : ℝ) ≤ n := hn ▸ t.property.1
    have u : (n : ℝ) ≤ 1 := hn ▸ t.property.2
    have a : (0 : ℤ) ≤ n := by exact_mod_cast l
    have b : n ≤ 1 := by exact_mod_cast u
    interval_cases n <;>
      first
      | exact .inl (Subtype.ext (by simpa using hn.symm))
      | exact .inr (Subtype.ext (by simpa using hn.symm))
  · rintro (rfl | rfl)
    · exact clock0
    · exact clock1

private lemma clockEq {u v : I} : clock u = clock v ↔ (EndPt u ∧ EndPt v) ∨ u = v := by
  constructor
  · intro eq; by_cases h : EndPt u
    · exact .inl ⟨h, clockEnd.mp (eq ▸ clockEnd.mpr h)⟩
    · right
      have k : ¬EndPt v := fun hv ↦ h (clockEnd.mp (eq.trans (clockEnd.mpr hv)))
      apply Subtype.ext
      apply
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0)
            ⟨u.property.1, by
              simpa using lt_of_le_of_ne u.property.2 (fun e ↦ h (.inr (Subtype.ext e)))⟩
            ⟨v.property.1, by
              simpa using
                lt_of_le_of_ne v.property.2 (fun e ↦ k (.inr (Subtype.ext e)))⟩).mp
      exact eq
  · rintro (⟨a, b⟩ | rfl)
    · exact (clockEnd.mpr a).trans (clockEnd.mpr b).symm
    · rfl

private lemma clockOnto : Surjective clock := by
  intro v
  let z := AddCircle.equivIco 1 0 v
  exact ⟨⟨z.val, z.property.1, by simpa using z.property.2.le⟩, AddCircle.coe_equivIco⟩

private lemma clockQ : IsQuotientMap clock :=
  .of_surjective_continuous clockOnto clock.continuous

/-- The union of the two coordinate circles through $(0,0)$ in $(\mathbb R/\mathbb Z)^2$, given by
main's `CyclicWedgeCover.base`. -/
abbrev Rose :=
  (CyclicWedgeCover.base (0 : T) : Set (T × T))

/-- The point at parameter $t$ of a petal of `Rose`: $([t],0)$ when $i$ is false and $(0,[t])$
when $i$ is true, with $[t]$ the class of $t$ modulo one. -/
def petal (i : Bool) (t : I) : Rose :=
  if i then CyclicWedgeCover.baseAttachment 0 (clock t) else CyclicWedgeCover.baseCircle 0 (clock t)

private lemma petalC (i : Bool) : Continuous (petal i) := by
  cases i
  · exact (clock.continuous.prodMk continuous_const).subtype_mk _
  · exact (continuous_const.prodMk clock.continuous).subtype_mk _

private lemma petalEq (i j : Bool) (t v : I) :
    petal i t = petal j v ↔ (EndPt t ∧ EndPt v) ∨ (i = j ∧ t = v) := by
  rw [Subtype.ext_iff]
  cases i <;> cases j <;>
    simp [petal, Prod.ext_iff, clockEq, clockEnd, eq_comm (a := (0 : T)), and_comm]

private def petals : C(Bool × I, Rose) :=
  ⟨fun x ↦ petal x.1 x.2, continuous_prod_of_discrete_left.mpr petalC⟩

private lemma petalsQ : IsQuotientMap petals := by
  apply IsQuotientMap.of_surjective_continuous _ petals.continuous
  rintro ⟨⟨z, w⟩, h | h⟩
  · obtain ⟨t, e⟩ := clockOnto w; exact ⟨(true, t), Subtype.ext (Prod.ext h.symm e)⟩
  · obtain ⟨t, e⟩ := clockOnto z; exact ⟨(false, t), Subtype.ext (Prod.ext e h.symm)⟩

private lemma same_fibres (p q : Bool × I) : m.arcs p = m.arcs q ↔ petals p = petals q :=
  (m.arc_eq p.1 q.1 p.2 q.2).trans (petalEq p.1 q.1 p.2 q.2).symm

/-- A homeomorphism from `m.Boundary` onto `Rose`; `marked_petals` gives its values on the two
arcs. -/
def boundaryRose : m.Boundary ≃ₜ Rose :=
  m.arcsQ.homeomorph.symm.trans
    ((Homeomorph.Quotient.congrRight (r := Setoid.ker m.arcs) (r' := Setoid.ker petals)
      m.same_fibres).trans petalsQ.homeomorph)

/-- `boundaryRose` sends the point of `arc i` at parameter $t$ to `petal i t`. -/
lemma marked_petals (i : Bool) (t : I) : m.boundaryRose (m.arc i t) = petal i t := by
  have he : m.arcsQ.homeomorph (Quotient.mk (Setoid.ker m.arcs) (i,t)) = m.arc i t := rfl
  unfold boundaryRose; simp only [Homeomorph.trans_apply]
  rw [← he, Homeomorph.symm_apply_apply]; rfl

private def witness : C(m.Boundary, T) :=
  ⟨fun x ↦ (m.boundaryRose x).val.1,
    continuous_fst.comp (continuous_subtype_val.comp m.boundaryRose.continuous)⟩

private lemma oneSide (i : Bool) :
    AddCircle.windingNumber
        (FundamentalGroup.fromPath (.mk ((m.arc i).map m.witness.continuous))) =
      if i then (0 : ℤ) else 1 := by
  let n : ℤ := if i then 0 else 1
  let F : C(I, ℝ) := ⟨fun t ↦ n * t.val, continuous_const.mul continuous_subtype_val⟩
  have hf : (fun r : ℝ ↦ (r : T)) ∘ F = ((m.arc i).map m.witness.continuous) := by
    funext t; change (((n : ℝ) * t.val : ℝ) : T) = (m.boundaryRose (m.arc i t)).val.1
    rw [m.marked_petals]; cases i <;> simp [n, petal, clock]; rfl
  have w := AddCircle.windingNumber_eq_div ((m.arc i).map m.witness.continuous) F hf
  change
    ((AddCircle.windingNumber (FundamentalGroup.fromPath (.mk _)) : ℤ) : ℝ) = _ at w
  have e : (F 1 - F 0) / 1 = (n : ℝ) := by simp [F]
  rw [e] at w; exact Int.cast_injective (α := ℝ) w

/-- **A disk with two boundary points identified does not retract onto its boundary.**

Identify any two distinct points on the boundary of the closed complex disk. No continuous map
from the quotient to the image of its boundary fixes every point of that image.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma no_retraction : ¬∃ r : C(m.Space, m.Boundary), ∀ x : m.Boundary, r x.val = x := by
  rintro ⟨r, hr⟩
  have ex : m.Extends m.witness := ⟨m.witness.comp r, fun x ↦ congrArg m.witness (hr x)⟩
  have e := (m.winding_criterion _).mp ex; rw [m.oneSide, m.oneSide] at e; norm_num at e

private def mid : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private def thread : C(I, m.Space) :=
  ⟨fun t ↦ m.sheet (mid, t),
    m.sheetQ.continuous.comp (continuous_const.prodMk continuous_id)⟩

private lemma thread_factor : FactorsThrough m.thread clock := by
  intro t v e
  rcases clockEq.mp e with h | rfl
  · exact (m.sheet_eq ..).mpr (.inl h)
  · rfl

/-- The circle in `m.Space` traced by the middle chord: the class of $t$ modulo one goes to
`m.sheet (1/2, t)`. -/
def chordCircle : C(T, m.Space) :=
  clockQ.lift m.thread m.thread_factor

private lemma chord_at (t : I) : m.chordCircle (clock t) = m.sheet (mid, t) :=
  DFunLike.congr_fun (clockQ.lift_comp m.thread m.thread_factor) t

private def longitude : C(I × I, T) :=
  clock.comp (.snd ..)

private lemma time_factor : FactorsThrough longitude m.sq := by
  rintro ⟨s, t⟩ ⟨u, v⟩ e
  rcases (m.sheet_eq ..).mp e with h | ⟨_, rfl⟩
  · exact clockEq.mpr (.inl h)
  · rfl

/-- The continuous map from `m.Space` to $\mathbb R/\mathbb Z$ sending `m.sheet (s, t)` to the
class of $t$. -/
def time : C(m.Space, T) :=
  m.sheetQ.lift (f := m.sq) longitude m.time_factor

private lemma time_at (s t : I) : m.time (m.sheet (s, t)) = clock t :=
  DFunLike.congr_fun (m.sheetQ.lift_comp (f := m.sq) longitude m.time_factor) (s, t)

/-- `time` is a left inverse of `chordCircle`. -/
lemma retracts : m.time.comp m.chordCircle = ContinuousMap.id T := by
  apply ContinuousMap.ext; intro z; obtain ⟨t, rfl⟩ := clockOnto z
  change m.time (m.chordCircle (clock t)) = clock t; rw [m.chord_at, m.time_at]

private def slide (r s : I) : I := Set.Icc.convexComb s mid r

private lemma slide0 (s : I) : slide 0 s = s := Set.Icc.convexComb_zero ..
private lemma slide1 (s : I) : slide 1 s = mid := Set.Icc.convexComb_one ..
private lemma slideMid (r : I) : slide r mid = mid := Set.Icc.convexComb_eq ..
private lemma slideC : Continuous (Function.uncurry slide) := by
  exact Set.Icc.continuous_convexComb_prod.comp
    (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))

-- Move the height parameter to the middle of its chord, keeping the
-- horizontal coordinate (and hence both collapsed sides) fixed.
private def row (r : I) : C(I × I, m.Space) :=
  ⟨fun p ↦ m.sheet (slide r p.1, p.2),
    m.sheetQ.continuous.comp
      ((slideC.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)⟩

private lemma row_factor (r : I) : FactorsThrough (m.row r) m.sq := by
  rintro ⟨s, t⟩ ⟨u, v⟩ e; rcases (m.sheet_eq ..).mp e with h | ⟨rfl, rfl⟩
  · exact (m.sheet_eq ..).mpr (.inl h)
  · rfl

private def sweep (r : I) : C(m.Space, m.Space) :=
  m.sheetQ.lift (f := m.sq) (m.row r) (m.row_factor r)

private lemma sweep_at (r s t : I) :
    m.sweep r (m.sheet (s, t)) = m.sheet (slide r s, t) :=
  DFunLike.congr_fun (m.sheetQ.lift_comp (f := m.sq) _ (m.row_factor r)) (s, t)

/-- The homotopy from the identity of `m.Space` to `chordCircle` after `time` that sends
`m.sheet (s, t)` at time $r$ to `m.sheet ((1-r)s+r/2, t)`. -/
def straighten : (ContinuousMap.id m.Space).Homotopy (m.chordCircle.comp m.time) where
  toFun p := m.sweep p.1 p.2
  continuous_toFun := by
    apply m.sheetQ.continuous_lift_prod_right
    change Continuous (fun p : I × (I × I) ↦ m.sweep p.1 (m.sheet p.2))
    simp only [show
          ∀ (p : I × (I × I)),
            m.sweep p.1 (m.sheet p.2) = m.sheet (slide p.1 p.2.1, p.2.2)
          from fun p ↦ m.sweep_at ..]
    exact
      m.sheetQ.continuous.comp
        ((slideC.comp
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
  map_zero_left := by
    intro z; obtain ⟨⟨s, t⟩, rfl⟩ := m.sheetQ.surjective z
    rw [m.sweep_at, slide0]; rfl
  map_one_left := by
    intro z; obtain ⟨⟨s, t⟩, rfl⟩ := m.sheetQ.surjective z
    rw [m.sweep_at, slide1]; change _ = m.chordCircle (m.time (m.sheet (s, t)))
    rw [m.time_at, m.chord_at]

/-- `straighten` fixes every point of the chord circle at every time. -/
lemma fixed_circle (r : I) (z : T) :
    m.straighten (r, m.chordCircle z) = m.chordCircle z := by
  obtain ⟨t, rfl⟩ := clockOnto z; rw [m.chord_at]
  change m.sweep r (m.sheet (mid, t)) = _; rw [m.sweep_at, slideMid]

/-- **The chord circle in a pinched disk follows the straight segment between its marks.**

For each $0\le t\le1$, the chord circle at time $[t]$ is the image of the disk point
$(1-t)u+tv$, where $u,v$ are the two original boundary marks.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma chord_segment (t : I) :
    ∃ z : Disk,
      m.chordCircle ((t.val : ℝ) : T) = m.proj z ∧
        z.val = (1 - (t.val : ℂ)) * m.first.val + (t.val : ℂ) * m.second.val := by
  have e : raw mid t = diameter t := by
    apply Subtype.ext; apply Complex.ext
    · rfl
    · change (2 * (1 / 2 : ℝ) - 1) * height t = 0; ring
  refine ⟨m.chart (diameter t), ?_, (exists_chart _ _ m.distinct).choose_spec.2.2.2 t⟩
  rw [← e]; exact m.chord_at t

/-- `chordCircle` is an embedding. -/
lemma chord_embedding : IsEmbedding m.chordCircle := by
  have h : LeftInverse m.time m.chordCircle := DFunLike.congr_fun m.retracts
  exact h.isEmbedding m.time.continuous m.chordCircle.continuous

/-- **The disk with two boundary marks identified retracts by deformation onto its chord circle.**

The circle parametrization has a continuous left inverse. The identity on the whole quotient
is homotopic to their composite back into the quotient, by a homotopy fixing each parametrized
circle point throughout.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma strong_chord :
    (∃ H : (ContinuousMap.id m.Space).Homotopy (m.chordCircle.comp m.time),
        ∀ r z, H (r, m.chordCircle z) = m.chordCircle z) ∧
      m.time.comp m.chordCircle = ContinuousMap.id T :=
  ⟨⟨m.straighten, m.fixed_circle⟩, m.retracts⟩

/-- **The two boundary arcs of a pinched disk parametrize the two petals of a figure eight.**

Under the marked homeomorphism from the image boundary to the union of the two circle axes,
the first arc at parameter $t$ has coordinates $([t],0)$ and the second has coordinates
$(0,[t])$. Here $[t]$ is taken modulo one.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma boundary_coordinates (t : I) :
    (m.boundaryRose (m.arc false t)).val = ((t.val : T), 0) ∧
      (m.boundaryRose (m.arc true t)).val = (0, (t.val : T)) := by
  rw [m.marked_petals, m.marked_petals]; exact ⟨rfl, rfl⟩

/-- A boundary arc of the closed disk from the first mark to the second: the lower ($i$ false) or
upper ($i$ true) half of the unit circle from $-1$ to $1$, moved by the homeomorphism used in
`sheet`. -/
def originalArc (i : Bool) : Path (rimPoint m.first) (rimPoint m.second) where
  toFun t := m.chart (raw (endpoint i) t)
  continuous_toFun := m.chart.continuous.comp (rawC.comp (continuous_const.prodMk continuous_id))
  source' := by rw [raw_left, m.chart_left]
  target' := by rw [raw_right, m.chart_right]

/-- Each point of `originalArc i` has norm one, and its image in `m.Space` is the point of `arc i`
at the same parameter. -/
lemma original_arc_at (i : Bool) (t : I) : onRim (m.originalArc i t) ∧
    m.proj (m.originalArc i t) = (m.arc i t).val :=
  ⟨(m.chart_rim _).mpr ((rim_raw ..).mpr (.inl (isEnd i))), rfl⟩

/-- `m.base` is the image of the first mark and also the image of the second. -/
lemma identified_base : m.base.val = m.proj (rimPoint m.first) ∧
    m.base.val = m.proj (rimPoint m.second) := by
  have a : m.sheet (endpoint false, 0) = m.proj (rimPoint m.first) := by
    unfold sheet; rw [raw_left, m.chart_left]
  refine ⟨a, a.trans ((m.proj_eq ..).mpr (.inr ⟨.inl rfl, .inr rfl⟩))⟩

/-- A point of `m.Space` lies in `m.rim` exactly when it is the image of a disk point of norm
one. -/
lemma rim_iff (z : m.Space) : z ∈ m.rim ↔ ∃ p : Disk, ‖p.val‖ = 1 ∧ m.proj p = z := Iff.rfl

/-- Every point of `m.Boundary` lies on one of the two arcs. -/
lemma arcs_cover (z : m.Boundary) : ∃ i : Bool, ∃ t : I, m.arc i t = z := by
  obtain ⟨⟨i, t⟩, e⟩ := m.arcSurj z; exact ⟨i, t, e⟩

/-- The point of `arc false` at $t$ equals the point of `arc true` at $v$ exactly when $t$ and $v$
are both endpoints of the unit interval. -/
lemma arcs_meet (t v : I) : m.arc false t = m.arc true v ↔
    (t = 0 ∨ t = 1) ∧ (v = 0 ∨ v = 1) := by
  rw [m.arc_eq]; simp [EndPt]

end Marks
end PinchedDisk
