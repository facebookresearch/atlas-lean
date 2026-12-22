/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.CellulationSquares
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Tactic

/-! # Cutting a sphere into a prescribed number of cells -/

public noncomputable section

open Function Set Topology Metric

namespace SphereCellulation

local notation "I" => unitInterval
local notation "J" => Set.Ioo (0:ℝ) 1
local notation "S" => Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
private def full (u : J) : I :=
  ⟨u.val, u.property.1.le, u.property.2.le⟩

private lemma full_ne (u : J) : full u ≠ 0 ∧ full u ≠ 1 :=
  ⟨fun e ↦ u.property.1.ne' (congrArg Subtype.val e), fun e ↦
    u.property.2.ne (congrArg Subtype.val e)⟩

private def inner (t : I) (h : t ≠ 0 ∧ t ≠ 1) : J :=
  ⟨t.val, lt_of_le_of_ne t.property.1 (fun e ↦ h.1 (Subtype.ext e.symm)),
    lt_of_le_of_ne t.property.2 (fun e ↦ h.2 (Subtype.ext e))⟩

-- The endpoints are distinct here, before either square quotient identifies any of them.
private inductive Tick (k : ℕ)
  | low
  | high
  | cut (i : Fin k)
  deriving DecidableEq, Fintype

private def tickNum {k : ℕ} : Tick k → ℕ
  | .low => 0
  | .high => k + 1
  | .cut i => i.val + 1

private lemma tick_le {k : ℕ} (j : Tick k) : tickNum j ≤ k + 1 := by
  cases j with
  | low => simp [tickNum]
  | high => rfl
  | cut i => simp [tickNum]

private lemma tick_inj {k : ℕ} : Injective (@tickNum k) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tickNum, Fin.ext_iff] <;> omega

private def knot {k : ℕ} (j : Tick k) : I :=
  ⟨(tickNum j : ℝ) / (k + 1), div_nonneg (by positivity) (by positivity), by
    rw [div_le_one (by positivity : (0 : ℝ) < k + 1)]; exact_mod_cast tick_le j⟩

private def part {k : ℕ} (i : Fin (k + 1)) (u : I) : I := by
  refine
    ⟨(i.val + u.val) / (k + 1),
      div_nonneg (add_nonneg (by positivity) u.property.1) (by positivity), ?_⟩
  rw [div_le_one (by positivity : (0 : ℝ) < k + 1)]
  have h : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  linarith [u.property.2]

private lemma partC {k : ℕ} (i : Fin (k + 1)) : Continuous (part i) :=
  ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _

private lemma knot_low (k : ℕ) : knot (.low : Tick k) = 0 := by
  apply Subtype.ext
  simp [knot, tickNum]

private lemma knot_high (k : ℕ) : knot (.high : Tick k) = 1 := by
  apply Subtype.ext
  change ((k + 1 : ℕ) : ℝ) / (k + 1) = 1; push_cast; field_simp

private abbrev Row (k : ℕ) :=
  Tick k ⊕ Fin (k + 1) × J

private def coord {k : ℕ} : Row k → I
  | .inl j => knot j
  | .inr (i, u) => part i (full u)

private lemma nat_eq_of_slabs {i j : ℕ} {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (e : i + a = j + b) : i = j := by
  have h := congrArg (fun z : ℝ ↦ ⌊z⌋) e
  simpa [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr (Ioo_subset_Ico_self ha),
    Int.floor_eq_zero_iff.mpr (Ioo_subset_Ico_self hb)] using h

private lemma no_int {i j : ℕ} {a : ℝ} (h : a ∈ Ioo 0 1) : (i : ℝ) + a ≠ j := by
  intro e; have eq := congrArg (fun z : ℝ ↦ ⌊z⌋) e
  have ij : i = j := by
    simpa [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr (Ioo_subset_Ico_self h)] using eq
  subst j; exact h.1.ne' (add_eq_left.mp e)

private lemma coord_inj (k : ℕ) : Injective (@coord k) := by
  intro a b h; have e := congrArg Subtype.val h
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases a with a | ⟨i, u⟩ <;> rcases b with b | ⟨j, v⟩
  · change (tickNum a : ℝ) / _ = (tickNum b : ℝ) / _ at e; apply congrArg Sum.inl
    apply tick_inj; exact_mod_cast (div_left_inj₀ hn).mp e
  · change (tickNum a : ℝ) / _ = ((j.val : ℝ) + v.val) / _ at e
    exact (no_int v.property ((div_left_inj₀ hn).mp e.symm)).elim
  · change ((i.val : ℝ) + u.val) / _ = (tickNum b : ℝ) / _ at e
    exact (no_int u.property ((div_left_inj₀ hn).mp e)).elim
  · change ((i.val : ℝ) + u.val) / _ = ((j.val : ℝ) + v.val) / _ at e
    have eq := (div_left_inj₀ hn).mp e
    have h := Fin.ext (nat_eq_of_slabs u.property v.property eq); subst j
    exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext (add_left_cancel eq)))

private lemma tick_surj (k j : ℕ) (h : j ≤ k + 1) : ∃ a : Tick k, tickNum a = j := by
  by_cases lo : j = 0
  · exact ⟨.low, lo.symm⟩
  by_cases hi : j = k + 1
  · exact ⟨.high, hi.symm⟩
  · exact ⟨.cut ⟨j - 1, by omega⟩, by change j - 1 + 1 = j; omega⟩

private lemma coord_surj (k : ℕ) : Surjective (@coord k) := by
  intro t; let z : ℝ := (k + 1) * t.val
  have hz : 0 ≤ z := mul_nonneg (by positivity) t.property.1
  have h1 : z ≤ k + 1 := by
    dsimp [z]
    nlinarith [t.property.2, (show (0 : ℝ) ≤ k from by positivity)]
  let n := ⌊z⌋₊; have lo : (n : ℝ) ≤ z := Nat.floor_le hz
  have hi : z < n + 1 := Nat.lt_floor_add_one _
  have le : n ≤ k + 1 := by exact_mod_cast lo.trans h1
  by_cases eq : (n : ℝ) = z
  · obtain ⟨a, ha⟩ := tick_surj k n le; refine ⟨.inl a, Subtype.ext ?_⟩
    change (tickNum a : ℝ) / (k + 1) = t.val; rw [ha, eq]
    exact (mul_div_cancel_left₀ _ (by positivity : (k : ℝ) + 1 ≠ 0))
  · have lt : n < k + 1 := by
      by_contra bad
      have nn : n = k + 1 := by omega
      have hh : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast nn.symm
      exact eq (le_antisymm lo (h1.trans hh.le))
    let u : J := ⟨z - n, sub_pos.mpr (lt_of_le_of_ne lo eq), by linarith⟩
    refine ⟨.inr (⟨n, lt⟩, u), Subtype.ext ?_⟩; change (n + (z - n)) / (k + 1) = t.val
    rw [add_sub_cancel]; exact (mul_div_cancel_left₀ _ (by positivity : (k : ℝ) + 1 ≠ 0))

-- The floor picks a strip. At an integral cut use the tick, never an open strip with parameter 0.
private def locate (k : ℕ) : I ≃ Row k :=
  (Equiv.ofBijective coord ⟨coord_inj k, coord_surj k⟩).symm

private lemma locate_coord {k : ℕ} (r : Row k) : locate k (coord r) = r :=
  (locate k).apply_symm_apply r

private lemma coord_locate (k : ℕ) (t : I) : coord (locate k t) = t :=
  (locate k).symm_apply_apply t

private lemma locate_knot {k : ℕ} (j : Tick k) : locate k (knot j) = .inl j :=
  locate_coord (.inl j)

private lemma locate_part {k : ℕ} (i : Fin (k + 1)) (u : J) :
    locate k (part i (full u)) = .inr (i, u) :=
  locate_coord (.inr (i, u))

private lemma end_part {k : ℕ} (i : Fin (k + 1)) (b : Bool) :
    ∃ a : Tick k, part i (if b then 1 else 0) = knot a := by
  let n := if b then i.val + 1 else i.val
  have hn : n ≤ k + 1 := by dsimp [n]; split <;> omega
  obtain ⟨a, ha⟩ := tick_surj k n hn; refine ⟨a, Subtype.ext ?_⟩
  change (i.val + _) / (k + 1 : ℝ) = (tickNum a : ℝ) / (k + 1); rw [ha]
  cases b <;> simp [n]

private inductive Layout
  | single
  | poles (m : ℕ)

private abbrev Vert : Layout → Type
  | .single => Unit
  | .poles m => Tick m

private abbrev Extra : Layout → Type
  | .single => Empty
  | .poles m => Fin (m + 1)

private abbrev Edge (l : Layout) (k : ℕ) :=
  Fin k ⊕ Extra l

-- Give each point exactly one address: a vertex, an edge with an interior parameter,
-- or a face with two interior parameters. In the polar model only the seam is subdivided.
private abbrev Addr (l : Layout) (k : ℕ) :=
  Vert l ⊕ (Edge l k × J) ⊕ Fin (k + 1) × J × J

private def projection : Layout → C(I × I, S)
  | .single => pinchedSquare
  | .poles _ => meridianSquare

private def pole (l : Layout) (b : Bool) : Vert l :=
  match l with
  | .single => ()
  | .poles _ => if b then .high else .low

private def vParam (l : Layout) : Vert l → I × I :=
  match l with
  | .single => fun _ ↦ (0, 0)
  | .poles _ => fun a ↦ (0, knot a)

private def exParam (l : Layout) : Extra l → I → I × I :=
  match l with
  | .single => Empty.elim
  | .poles _ => fun i t ↦ (0, part i t)

private def eParam (l : Layout) {k : ℕ} : Edge l k → I → I × I
  | .inl i, t => (knot (.cut i), t)
  | .inr i, t => exParam l i t

private def fParam {k : ℕ} (i : Fin (k + 1)) (s t : I) : I × I :=
  (part i s, t)

private def pack (l : Layout) {k : ℕ} : Addr l k → I × I
  | .inl a => vParam l a
  | .inr (.inl (i, t)) => eParam l i (full t)
  | .inr (.inr (i, s, t)) => fParam i (full s) (full t)

private def seam (l : Layout) (k : ℕ) (t : I) : Addr l k :=
  match l with
  | .single => .inl ()
  | .poles m =>
    match locate m t with
    | .inl j => .inl j
    | .inr (i, u) => .inr (.inl (.inr i, u))

private def decode (l : Layout) (k : ℕ) (p : I × I) : Addr l k :=
  if h : p.2 = 0 then .inl (pole l false)
  else
    if g : p.2 = 1 then .inl (pole l true)
    else
      match locate k p.1 with
      | .inl .low | .inl .high => seam l k p.2
      | .inl (.cut i) => .inr (.inl (.inl i, inner p.2 ⟨h, g⟩))
      | .inr (i, u) => .inr (.inr (i, u, inner p.2 ⟨h, g⟩))

private lemma loc0 (k : ℕ) : locate k 0 = .inl .low :=
  knot_low k ▸ locate_knot .low

private lemma loc1 (k : ℕ) : locate k 1 = .inl .high :=
  knot_high k ▸ locate_knot .high

private lemma cut_ne {k : ℕ} (i : Fin k) : knot (.cut i) ≠ 0 ∧ knot (.cut i) ≠ 1 := by
  constructor <;> intro e <;> have h := congrArg (locate k) e <;>
    simp [locate_knot, loc0, loc1] at h

private lemma part_ne {k : ℕ} (i : Fin (k + 1)) (t : J) :
    part i (full t) ≠ 0 ∧ part i (full t) ≠ 1 := by
  constructor <;> intro e <;> have h := congrArg (locate k) e <;>
      simp only [locate_part, loc0, loc1] at h <;>
    contradiction

private lemma decode_pack (l : Layout) (k : ℕ) (a : Addr l k) :
    decode l k (pack l a) = a := by
  rcases a with v | ⟨i, t⟩ | ⟨i, s, t⟩
  · cases l with
    | single => cases v; simp [decode, pack, vParam, pole]
    | poles m =>
      cases v with
      | low => simp [decode, pack, vParam, knot_low, pole]
      | high => simp [decode, pack, vParam, knot_high, pole]
      | cut j =>
        simp [decode, pack, vParam, (cut_ne j).1, (cut_ne j).2, loc0, seam, locate_knot]
  · rcases i with i | i
    · simp only [pack, eParam, decode, dite_eq_right (full_ne t).1, dite_eq_right (full_ne t).2,
        locate_knot]
      rfl
    · cases l with
      | single => exact Empty.elim i
      | poles m =>
        simp [decode, pack, eParam, exParam, (part_ne i t).1, (part_ne i t).2, loc0,
          seam, locate_part]
  · simp only [pack, fParam, decode, dite_eq_right (full_ne t).1, dite_eq_right (full_ne t).2,
      locate_part]
    rfl

private lemma seam_decode (l : Layout) (k : ℕ) (t : I) (s : I) (h : s = 0 ∨ s = 1) :
    decode l k (s, t) = seam l k t := by
  cases l with
  | single =>
    rcases h with rfl | rfl <;> simp [decode, seam, loc0, loc1, pole]
  | poles m =>
    rcases h with rfl | rfl <;> by_cases a : t = 0 <;> by_cases b : t = 1 <;>
      simp_all [decode, seam, loc0, loc1, pole]

-- Decoding is constant on precisely the identifications needed for the two quotient squares.
private lemma respect {l : Layout} (k : ℕ) {p q : I × I}
    (e : projection l p = projection l q) : decode l k p = decode l k q := by
  rcases p with ⟨s, t⟩; rcases q with ⟨u, v⟩
  cases l with
  | single =>
    rcases (pinched_eq ..).mp e with h | ⟨hp, hq⟩
    · rw [h]
    · have b (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
        decode .single k (s, t) = .inl () := by
        rcases h with h | h | rfl | rfl
        · exact seam_decode _ k _ _ (.inl h)
        · exact seam_decode _ k _ _ (.inr h)
        · simp [decode, pole]
        · simp [decode, pole]
      exact (b _ _ hp).trans (b _ _ hq).symm
  | poles m =>
    obtain ⟨h, h'⟩ := (meridian_eq ..).mp e; change t = v at h; subst v
    rcases h' with t0 | t1 | r | ⟨a, b⟩ | ⟨a, b⟩
    · change t = 0 at t0; subst t; simp [decode]
    · change t = 1 at t1; subst t; simp [decode]
    · change s = u at r; rw [r]
    · exact (seam_decode _ k _ _ (.inl a)).trans (seam_decode _ k _ _ (.inr b)).symm
    · exact (seam_decode _ k _ _ (.inr a)).trans (seam_decode _ k _ _ (.inl b)).symm

private lemma pack_seam (l : Layout) (k : ℕ) (s t : I) (h : s = 0 ∨ s = 1) :
    projection l (pack l (seam l k t)) = projection l (s, t) := by
  cases l with
  | single => apply (pinched_eq ..).mpr; exact .inr ⟨.inl rfl, h.imp_right Or.inl⟩
  | poles
    m =>
    have b : pack (.poles m) (seam (.poles m) k t) = (0, t) := by
      have hh := coord_locate m t; simp only [seam]
      cases e : locate m t with
      | inl j => rw [e] at hh; exact Prod.ext rfl hh
      | inr w => rcases w with ⟨i, u⟩; rw [e] at hh; exact Prod.ext rfl hh
    rw [b]; apply (meridian_eq ..).mpr; refine ⟨rfl, ?_⟩; rcases h with rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))

private lemma eval_pole (l : Layout) (k : ℕ) (s : I) (b : Bool) :
    projection l (pack l (Sum.inl (pole l b) : Addr l k)) =
      projection l (s, if b then 1 else 0) := by
  cases l with
  | single =>
    apply (pinched_eq ..).mpr; refine .inr ⟨.inl rfl, ?_⟩; cases b
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  | poles m =>
    cases b <;> apply (meridian_eq ..).mpr <;>
      simp [pack, vParam, pole, knot_high, knot_low]

private lemma eval_decode (l : Layout) (k : ℕ) (p : I × I) :
    projection l (pack l (decode l k p)) = projection l p := by
  rcases p with ⟨s, t⟩; by_cases h : t = 0
  · subst t; simp only [decode]
    exact eval_pole l k s false
  by_cases h' : t = 1
  · subst t; simp only [decode, dite_eq_right one_ne_zero]
    exact eval_pole l k s true
  have hh := coord_locate k s; unfold decode; simp only [dite_eq_right h, dite_eq_right h']
  cases e : locate k s with
  | inl j =>
    rw [e] at hh
    cases j with
    | low => apply pack_seam; exact .inl (hh.symm.trans (knot_low k))
    | high => apply pack_seam; exact .inr (hh.symm.trans (knot_high k))
    | cut i => exact congrArg (projection l) (Prod.ext hh rfl)
  | inr w =>
    rcases w with ⟨i, u⟩; rw [e] at hh
    exact congrArg (projection l) (Prod.ext hh rfl)

private lemma enumerate (l : Layout) (k : ℕ) :
    Bijective (fun a : Addr l k ↦ projection l (pack l a)) := by
  constructor
  · intro a b e; have h := respect k e; simpa only [decode_pack] using h
  · intro z
    have h : Surjective (projection l) := by
      cases l
      · exact pinched_surj
      · exact meridian_surj
    obtain ⟨p, rfl⟩ := h z; exact ⟨decode l k p, eval_decode ..⟩

private abbrev Cells (l : Layout) (k : ℕ) : ℕ → Type
  | 0 => Vert l
  | 1 => Edge l k
  | 2 => Fin (k + 1)
  | _ + 3 => Empty

private def rep (l : Layout) (k : ℕ) : (n : ℕ) → Cells l k n → (Fin n → I) → I × I
  | 0, c, _ => vParam l c
  | 1, c, v => eParam l c (v 0)
  | 2, c, v => fParam c (v 0) (v 1)
  | _ + 3, c, _ => c.elim

private def insideAddr (l : Layout) (k : ℕ) :
    (n : ℕ) → Cells l k n → (Fin n → J) → Addr l k
  | 0, c, _ => .inl c
  | 1, c, v => .inr (.inl (c, v 0))
  | 2, c, v => .inr (.inr (c, v 0, v 1))
  | _ + 3, c, _ => c.elim

private def num {l : Layout} {k : ℕ} : Addr l k → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def idCell {l : Layout} {k : ℕ} (a : Addr l k) : Cells l k (num a) :=
  match a with
  | .inl c => c
  | .inr (.inl (c, _)) => c
  | .inr (.inr (c, _, _)) => c

private def pars {l : Layout} {k : ℕ} (a : Addr l k) : Fin (num a) → J :=
  match a with
  | .inl _ => Fin.elim0
  | .inr (.inl (_, t)) => ![t]
  | .inr (.inr (_, s, t)) => ![s, t]

private lemma index_inside (l : Layout) (k n : ℕ) (c : Cells l k n) (v : Fin n → J) :
    (⟨num (insideAddr l k n c v), idCell (insideAddr l k n c v)⟩ : Σ n, Cells l k n) =
      ⟨n, c⟩ := by
  match n with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact c.elim

private lemma inside_inj (l : Layout) (k n : ℕ) (c : Cells l k n) :
    Injective (insideAddr l k n c) := by
  intro v w e
  match n with
  | 0 => exact Subsingleton.elim _ _
  | 1 =>
    have eq : v 0 = w 0 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2; funext j
    fin_cases j; exact eq
  | 2 =>
    have eq : (v 0, v 1) = (w 0, w 1) := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2
    funext j; fin_cases j
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  | _ + 3 => exact c.elim

private lemma rep_inside (l : Layout) (k n : ℕ) (c : Cells l k n) (v : Fin n → J) :
    rep l k n c (fun j ↦ full (v j)) = pack l (insideAddr l k n c v) := by
  match n with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact c.elim

private lemma inside_pars {l : Layout} {k : ℕ} (a : Addr l k) :
    insideAddr l k (num a) (idCell a) (pars a) = a := by
  rcases a with v | ⟨i, t⟩ | ⟨i, s, t⟩ <;> rfl

private lemma edge_end (l : Layout) (k : ℕ) (i : Edge l k) (b : Bool) :
    num (decode l k (eParam l i (if b then 1 else 0))) = 0 := by
  rcases i with i | i
  · cases b <;> simp [eParam, decode, num]
  · cases l with
    | single => exact Empty.elim i
    | poles m =>
      obtain ⟨j, h⟩ := end_part (k := m) i b
      change num (decode (.poles m) k (0, part i _)) = 0
      rw [seam_decode _ k _ _ (.inl rfl), h]; simp only [seam, locate_knot, num]

private lemma seam_dim (l : Layout) (k : ℕ) (t : I) : num (seam l k t) < 2 := by
  cases l with
  | single => exact Nat.zero_lt_succ 1
  | poles m => simp only [seam]; rcases locate m t with j | ⟨i, u⟩ <;> simp [num]

private lemma tick_dim (l : Layout) (k : ℕ) (j : Tick k) (t : I) :
    num (decode l k (knot j, t)) < 2 := by
  cases j with
  | low => rw [seam_decode _ k _ _ (.inl (knot_low k))]; exact seam_dim ..
  | high => rw [seam_decode _ k _ _ (.inr (knot_high k))]; exact seam_dim ..
  | cut i =>
    by_cases h : t = 0 <;> by_cases h' : t = 1 <;> simp [decode, h, h', num, locate_knot]

private lemma face_end (l : Layout) (k : ℕ) (i : Fin (k + 1)) (s t : I)
    (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) : num (decode l k (fParam i s t)) < 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨j, h⟩ := end_part i false; change num (decode l k (part i 0, t)) < 2
    change part i 0 = knot j at h; rw [h]; exact tick_dim ..
  · obtain ⟨j, h⟩ := end_part i true; change num (decode l k (part i 1, t)) < 2
    change part i 1 = knot j at h; rw [h]; exact tick_dim ..
  · simp [fParam, decode, num]
  · simp [fParam, decode, num]

private def rescale := iccHomeoI (-1 : ℝ) 1 (by norm_num)

private def clamp (r : ℝ) : I := rescale (Set.projIcc (-1) 1 (by norm_num) r)

private lemma clampC : Continuous clamp :=
  rescale.continuous.comp continuous_projIcc

private lemma clamp_val {r : ℝ} (h : |r| ≤ 1) : (clamp r).val = (r + 1) / 2 := by
  unfold clamp
  rw [Set.projIcc_of_mem _ (abs_le.mp h)]
  simp [rescale, iccHomeoI_apply_coe]; ring

private def back (u : J) : ℝ := (rescale.symm (full u)).val

private lemma back_val (u : J) : back u = 2 * u.val - 1 := by
  simp [back, rescale, iccHomeoI_symm_apply_coe, full]; ring

private lemma back_in (u : J) : |back u| < 1 := by
  rw [back_val, abs_lt]
  constructor <;> linarith [u.property.1, u.property.2]

private lemma clamp_back (u : J) : clamp (back u) = full u := by
  unfold clamp back
  rw [Set.projIcc_val, rescale.apply_symm_apply]

private def asOpen (r : ℝ) (h : |r| < 1) : J :=
  ⟨(r + 1) / 2, by rcases abs_lt.mp h with ⟨a, b⟩; constructor <;> linarith⟩

private lemma asOpen_back (r : ℝ) (h : |r| < 1) : back (asOpen r h) = r := by
  rw [back_val]; change 2 * ((r + 1) / 2) - 1 = r; ring

private lemma ball_test {n : ℕ} (v : Fin n → ℝ) : v ∈ ball 0 1 ↔ ∀ j, |v j| < 1 := by
  rw [mem_ball, dist_zero_right]; exact pi_norm_lt_iff (by norm_num)

private lemma closed_test {n : ℕ} (v : Fin n → ℝ) :
    v ∈ closedBall 0 1 ↔ ∀ j, |v j| ≤ 1 := by
  rw [mem_closedBall, dist_zero_right]
  exact pi_norm_le_iff_of_nonneg (by norm_num)

private lemma boundary_axis {n : ℕ} {v : Fin n → ℝ} (h : v ∈ sphere 0 1) :
    ∃ j, clamp (v j) = 0 ∨ clamp (v j) = 1 := by
  have nb : ¬∀ j, |v j| < 1 := fun e ↦
    (mem_ball.mp ((ball_test v).mpr e)).ne (mem_sphere.mp h)
  obtain ⟨j, hj⟩ := not_forall.mp nb
  have b := (closed_test v).mp (sphere_subset_closedBall h) j; have a := abs_le.mp b
  have e : v j = -1 ∨ v j = 1 := by
    by_contra k; have l := not_or.mp k
    exact hj (abs_lt.mpr ⟨lt_of_le_of_ne a.1 (Ne.symm l.1), lt_of_le_of_ne a.2 l.2⟩)
  refine ⟨j, ?_⟩; rcases e with e | e
  · left; apply Subtype.ext; rw [clamp_val b, e]; norm_num
  · right; apply Subtype.ext; rw [clamp_val b, e]; norm_num

private def draw (l : Layout) (k n : ℕ) (c : Cells l k n) (v : Fin n → ℝ) : S :=
  projection l (rep l k n c (fun j ↦ clamp (v j)))

private lemma drawC (l : Layout) (k n : ℕ) (c : Cells l k n) :
    Continuous (draw l k n c) := by
  apply (projection l).continuous.comp
  match n with
  | 0 => exact continuous_const
  | 1 =>
    rcases c with i | i
    · exact continuous_const.prodMk (clampC.comp (continuous_apply (0 : Fin 1)))
    · cases l with
      | single => exact Empty.elim i
      | poles m =>
        exact
          continuous_const.prodMk
            ((partC (k := m) i).comp (clampC.comp (continuous_apply (0 : Fin 1))))
  | 2 =>
    exact
      ((partC c).comp (clampC.comp (continuous_apply (0 : Fin 2)))).prodMk
        (clampC.comp (continuous_apply (1 : Fin 2)))
  | _ + 3 => exact c.elim

private def atOpen {n : ℕ} {v : Fin n → ℝ} (h : v ∈ ball 0 1) : Fin n → J := fun j ↦
  asOpen (v j) ((ball_test v).mp h j)

private def tag (l : Layout) (k : ℕ) : S ≃ Addr l k :=
  (Equiv.ofBijective _ (enumerate l k)).symm

private lemma read_eval (l : Layout) (k : ℕ) (p : I × I) :
    tag l k (projection l p) = decode l k p := by
  apply (tag l k).symm.injective
  rw [Equiv.symm_apply_apply]; exact (eval_decode l k p).symm

private lemma open_tag (l : Layout) (k n : ℕ) (c : Cells l k n) {v : Fin n → ℝ}
    (h : v ∈ ball 0 1) : tag l k (draw l k n c v) = insideAddr l k n c (atOpen h) := by
  change tag l k (projection l _) = _; rw [read_eval]
  have e : (fun j ↦ clamp (v j)) = (fun j ↦ full (atOpen h j)) := by
    funext j
    apply Subtype.ext; exact clamp_val ((ball_test v).mp h j).le
  rw [e, rep_inside, decode_pack]

private lemma lower_tag (l : Layout) (k n : ℕ) (c : Cells l k n) {v : Fin n → ℝ}
    (h : v ∈ sphere 0 1) : num (tag l k (draw l k n c v)) < n := by
  obtain ⟨j, e⟩ := boundary_axis h; change num (tag l k (projection l _)) < n
  rw [read_eval]
  match n with
  | 0 => exact Fin.elim0 j
  | 1 =>
    change Edge l k at c
    have ee : clamp (v 0) = 0 ∨ clamp (v 0) = 1 := (Fin.fin_one_eq_zero j) ▸ e
    rcases ee with e | e
    · change num (decode l k (eParam l c (clamp (v 0)))) < 1; rw [e]
      exact Nat.lt_one_iff.mpr (edge_end l k c false)
    · change num (decode l k (eParam l c (clamp (v 0)))) < 1; rw [e]
      exact Nat.lt_one_iff.mpr (edge_end l k c true)
  | 2 =>
    apply face_end; fin_cases j
    · exact e.imp_right Or.inl
    · exact .inr (.inr e)
  | _ + 3 => exact c.elim

private lemma unique_open (l : Layout) (k n : ℕ) (c : Cells l k n) {v w : Fin n → ℝ}
    (hv : v ∈ closedBall 0 1) (hw : w ∈ ball 0 1) (e : draw l k n c v = draw l k n c w) :
    v = w := by
  have numw := congrArg Sigma.fst (index_inside l k n c (atOpen hw))
  rw [← open_tag l k n c hw, ← e] at numw
  have ho : v ∈ ball 0 1 := by
    by_contra bad
    have hs : v ∈ sphere 0 1 :=
      mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hv) (le_of_not_gt (bad ∘ mem_ball.mpr)))
    exact (lower_tag l k n c hs).ne numw
  have eq := congrArg (tag l k) e; rw [open_tag _ _ _ _ ho, open_tag _ _ _ _ hw] at eq
  have ee := inside_inj l k n c eq; funext j
  exact
    (asOpen_back _ _).symm.trans
      ((congrArg back (congrFun ee j)).trans (asOpen_back _ _))

private lemma all_open (l : Layout) (k : ℕ) (z : S) :
    z ∈ draw l k (num (tag l k z)) (idCell (tag l k z)) '' ball 0 1 := by
  let a := tag l k z; let c := idCell a; let v := fun j ↦ back (pars a j)
  have hv : v ∈ ball 0 1 := (ball_test _).mpr (fun j ↦ back_in _); refine ⟨v, hv, ?_⟩
  apply (tag l k).injective; rw [open_tag _ _ _ _ hv]
  have eq : atOpen hv = pars a := by
    funext j; apply Subtype.ext
    change (back (pars a j) + 1) / 2 = (pars a j).val; rw [back_val]; ring
  rw [eq]; exact inside_pars a

private instance finite_cells_index (l : Layout) (k n : ℕ) : Fintype (Cells l k n) := by
  match n, l with
  | 0, .single => exact inferInstanceAs (Fintype Unit)
  | 0, .poles m => exact inferInstanceAs (Fintype (Tick m))
  | 1, .single => exact inferInstanceAs (Fintype (Fin k ⊕ Empty))
  | 1, .poles m => exact inferInstanceAs (Fintype (Fin k ⊕ Fin (m + 1)))
  | 2, _ => exact inferInstanceAs (Fintype (Fin (k + 1)))
  | _ + 3, _ => exact inferInstanceAs (Fintype Empty)

private def chart (l : Layout) (k n : ℕ) (c : Cells l k n) :
    PartialEquiv (Fin n → ℝ) S :=
  InjOn.toPartialEquiv (draw l k n c) (ball 0 1)
    (fun _ hv _ hw e ↦ unique_open l k n c (ball_subset_closedBall hv) hw e)

-- Compactness is used on the closed cube, but injectivity is claimed only over its open cell.
private lemma chart_inv (l : Layout) (k n : ℕ) (c : Cells l k n) :
    ContinuousOn (chart l k n c).symm (chart l k n c).target := by
  let a := draw l k n c; let U := a '' ball 0 1
  change ContinuousOn (chart l k n c).symm U
  apply continuousOn_iff_continuous_domRestrict.mpr; apply continuous_iff_isClosed.mpr
  intro B hB
  have cl : IsClosed (a '' (closedBall 0 1 ∩ B)) :=
    ((isCompact_closedBall _ _).inter_right hB).image (drawC l k n c) |>.isClosed
  convert cl.preimage (continuous_subtype_val (p := fun z ↦ z ∈ U)) using 1; ext z
  change (chart l k n c).symm z.val ∈ B ↔ ∃ u, u ∈ closedBall 0 1 ∩ B ∧ a u = z.val
  obtain ⟨v, hv, e⟩ := z.property
  have eq : (chart l k n c).symm z.val = v := e ▸ (chart l k n c).left_inv hv; rw [eq]
  exact
    ⟨fun w ↦ ⟨v, ⟨ball_subset_closedBall hv, w⟩, e⟩, fun ⟨u, ⟨hu, hB⟩, ee⟩ ↦
      unique_open l k n c hu hv (ee.trans e.symm) ▸ hB⟩

private lemma disjoint_cells (l : Layout) (k : ℕ) :
    (univ : Set (Σ n, Cells l k n)).PairwiseDisjoint
      (fun a ↦ draw l k a.1 a.2 '' ball 0 1) := by
  intro ⟨n, c⟩ _ ⟨m, d⟩ _ ne; apply disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩; have eq := congrArg (tag l k) e
  rw [open_tag _ _ _ _ hv, open_tag _ _ _ _ hu] at eq
  exact
    ne
      (((index_inside l k n c (atOpen hu)).symm.trans
            (congrArg (fun a ↦ Sigma.mk (num a) (idCell a)) eq.symm)).trans
        (index_inside l k m d (atOpen hv)))

private lemma no_high (l : Layout) (k : ℕ) : ∀ᶠ n in Filter.atTop, IsEmpty (Cells l k n) := by
  refine Filter.eventually_atTop.mpr ⟨3, fun n h ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; exact (inferInstance : IsEmpty Empty)

private lemma lower_cells (l : Layout) (k n : ℕ) (c : Cells l k n) :
    MapsTo (chart l k n c) (sphere 0 1)
      (⋃ (m < n) (j : Cells l k m), chart l k m j '' closedBall 0 1) := by
  intro v h
  let z := draw l k n c v
  let a := tag l k z
  exact mem_iUnion.mpr ⟨num a, mem_iUnion.mpr ⟨lower_tag l k n c h,
    mem_iUnion.mpr ⟨idCell a, image_mono ball_subset_closedBall (all_open l k z)⟩⟩⟩

private lemma cover_cells (l : Layout) (k : ℕ) :
    (⋃ n, ⋃ c : Cells l k n, chart l k n c '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall; intro z
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, image_mono ball_subset_closedBall (all_open l k z)⟩⟩

@[implicit_reducible]
private def structureOn (l : Layout) (k : ℕ) : CWComplex (univ : Set S) :=
  CWComplex.mkFinite univ (Cells l k) (chart l k) (no_high l k) (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl) (fun n c ↦ (drawC l k n c).continuousOn) (chart_inv l k)
    (disjoint_cells l k) (lower_cells l k) (cover_cells l k)

private lemma finite_on (l : Layout) (k : ℕ) :
    letI := structureOn l k
    CWComplex.Finite (univ : Set S) :=
  CWComplex.finite_mkFinite univ (Cells l k) (chart l k) (no_high l k) (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl) (fun n c ↦ (drawC l k n c).continuousOn) (chart_inv l k)
    (disjoint_cells l k) (lower_cells l k) (cover_cells l k)

private def tickEquiv (m : ℕ) : Tick m ≃ Fin (m + 2) :=
  Equiv.ofBijective (fun j ↦ ⟨tickNum j, Nat.lt_succ_of_le (tick_le j)⟩)
    ⟨fun _ _ e ↦ tick_inj (congrArg Fin.val e), fun i ↦ by
      obtain ⟨j, h⟩ := tick_surj m i.val (Nat.le_of_lt_succ i.isLt)
      exact ⟨j, Fin.ext h⟩⟩

@[implicit_reducible]
def loopStructure (k : ℕ) : CWComplex (univ : Set S) :=
  structureOn .single k

@[implicit_reducible]
def meridianStructure (m k : ℕ) : CWComplex (univ : Set S) :=
  structureOn (.poles m) k

/-- **A one-vertex cell structure on the two-sphere for each number of loops.**

For each $k\geq 0$, the cell structure obtained from the boundary-collapsed square with $k$
interior vertical cuts is finite. It has one vertex, $k$ edges, $k+1$ two-cells and no higher
cells.

Source: Derived here for the cell-count construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. -/
lemma loop_counts (k : ℕ) :
    letI := loopStructure k
    CWComplex.Finite (univ : Set S) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set S) 0) = 1 ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = k ∧
          Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = k + 1 ∧
            ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set S) (n + 3)) := by
  refine ⟨finite_on .single k, ?_, ?_, ?_, fun _ ↦ (inferInstance : IsEmpty Empty)⟩
  · change Nat.card Unit = 1; simp
  · change Nat.card (Fin k ⊕ Empty) = k; simp
  · change Nat.card (Fin (k + 1)) = k + 1; simp

/-- **Cell counts from dividing one meridian of the two-sphere.**

For $m,k\geq 0$, take $k+1$ meridians from the south pole to the north pole, and split one of
them into $m+1$ edges. The resulting finite CW structure on the metric two-sphere has $m+2$
vertices, $k+m+1$ edges, $k+1$ two-cells and no higher cells.

Source: Derived here for the cell-count construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. -/
lemma meridian_counts (m k : ℕ) :
    letI := meridianStructure m k
    CWComplex.Finite (univ : Set S) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set S) 0) = m + 2 ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = k + m + 1 ∧
          Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = k + 1 ∧
            ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set S) (n + 3)) := by
  refine ⟨finite_on (.poles m) k, ?_, ?_, ?_, fun _ ↦ (inferInstance : IsEmpty Empty)⟩
  · change Nat.card (Tick m) = m + 2; rw [Nat.card_congr (tickEquiv m), Nat.card_fin]
  · change Nat.card (Fin k ⊕ Fin (m + 1)) = k + m + 1; simp [Nat.add_assoc]
  · change Nat.card (Fin (k + 1)) = k + 1; simp

/-- **Cell structures on the two-sphere with prescribed numbers of cells.**

Let $v,e,f$ be natural numbers with $v,f>0$ and $v+f=e+2$. The metric unit sphere in real
three-space admits a finite CW structure with exactly $v$ vertices, $e$ edges, $f$ two-cells,
and no higher cells. This includes the case $(v,e,f)=(1,0,1)$.

Source: For positive cell counts this construction is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. The zero-edge case is included here. -/
lemma prescribed (v e f : ℕ) (hv : 0 < v) (hf : 0 < f) (h : v + f = e + 2) :
    ∃ cw : CWComplex (univ : Set S),
      letI := cw
      CWComplex.Finite (univ : Set S) ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 0) = v ∧
          Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = e ∧
            Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = f ∧
              ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set S) (n + 3)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  cases v with
  | zero => omega
  | succ v =>
    cases v with
    | zero =>
      have ee : e = k := by omega
      subst e; exact ⟨loopStructure k, loop_counts k⟩
    | succ m =>
      have ee : e = k + m + 1 := by omega
      subst e; exact ⟨meridianStructure m k, meridian_counts m k⟩

private def strip (k : ℕ) (i : Fin (k + 1)) : Set (I × I) :=
  {p |
    (i.val : ℝ) < (k + 1) * p.1.val ∧
      (k + 1) * p.1.val < (i.val : ℝ) + 1 ∧ 0 < p.2.val ∧ p.2.val < 1}

private def wall (k : ℕ) (i : Fin k) : Set (I × I) :=
  {p | (k + 1) * p.1.val = i.val + 1 ∧ 0 < p.2.val ∧ p.2.val < 1}

private lemma part_height {k : ℕ} (i : Fin (k + 1)) (u : I) :
    (k + 1 : ℝ) * (part i u).val = i.val + u.val := by
  change (k + 1 : ℝ) * (_ / (k + 1)) = _; field_simp

private lemma knot_height {k : ℕ} (i : Fin k) :
    (k + 1 : ℝ) * (knot (.cut i)).val = i.val + 1 := by
  change (k + 1 : ℝ) * (((i.val + 1 : ℕ) : ℝ) / (k + 1)) = _; push_cast; field_simp

private lemma open_part {k : ℕ} (i : Fin (k + 1)) (t : I) :
    (∃ u : J, part i (full u) = t) ↔
      (i.val : ℝ) < (k + 1) * t.val ∧ (k + 1) * t.val < (i.val : ℝ) + 1 := by
  constructor
  · rintro ⟨u, rfl⟩; rw [part_height]
    exact ⟨lt_add_of_pos_right _ u.property.1, add_lt_add_right u.property.2 _⟩
  · rintro ⟨a, b⟩; let u : J := ⟨(k + 1) * t.val - i.val, by constructor <;> linarith⟩
    refine ⟨u, Subtype.ext ?_⟩; have h := part_height i (full u)
    change (k + 1 : ℝ) * _ = i.val + ((k + 1) * t.val - i.val) at h
    apply mul_left_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0); linarith

private lemma open_full (t : I) : (∃ u : J, full u = t) ↔ 0 < t.val ∧ t.val < 1 := by
  constructor
  · rintro ⟨u, rfl⟩; exact u.property
  · intro h; exact ⟨⟨t.val, h⟩, rfl⟩

private lemma open_image (l : Layout) (k n : ℕ) (i : Cells l k n) :
    draw l k n i '' ball 0 1 =
      range (fun u : Fin n → J ↦ projection l (pack l (insideAddr l k n i u))) := by
  ext z; constructor
  · rintro ⟨v, h, rfl⟩; refine ⟨atOpen h, ?_⟩
    exact
      (tag l k).injective
        ((tag l k).apply_symm_apply _ |>.trans (open_tag l k n i h).symm)
  · rintro ⟨u, rfl⟩; let v := fun j ↦ back (u j)
    have hv : v ∈ ball 0 1 := (ball_test _).mpr (fun _ ↦ back_in _); refine ⟨v, hv, ?_⟩
    change projection l (rep l k n i _) = _
    have eq : (fun j ↦ clamp (v j)) = (fun j ↦ full (u j)) :=
      funext (fun j ↦ clamp_back (u j))
    rw [eq, rep_inside]

private lemma strip_image (l : Layout) (k : ℕ) (i : Fin (k + 1)) :
    draw l k 2 i '' ball 0 1 = projection l '' strip k i := by
  rw [open_image]; ext z; constructor
  · rintro ⟨u, rfl⟩; refine ⟨(part i (full (u 0)), full (u 1)), ?_, rfl⟩
    apply And.intro ((open_part i _).mp ⟨u 0, rfl⟩).1
    exact ⟨((open_part i _).mp ⟨u 0, rfl⟩).2, (u 1).property⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hv⟩, rfl⟩; obtain ⟨u, rfl⟩ := (open_part i s).mpr ⟨hs, ht⟩
    obtain ⟨v, rfl⟩ := (open_full t).mpr hv; exact ⟨![u, v], rfl⟩

private lemma wall_image (l : Layout) (k : ℕ) (i : Fin k) :
    draw l k 1 (Sum.inl i) '' ball 0 1 = projection l '' wall k i := by
  rw [open_image]; ext z; constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(knot (.cut i), full (u 0)), ⟨knot_height i, (u 0).property⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have e : knot (.cut i) = s :=
      Subtype.ext
        (mul_left_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0)
          ((knot_height i).trans hs.symm))
    obtain ⟨v, rfl⟩ := (open_full t).mpr ht
    exact ⟨![v], congrArg (projection l) (Prod.ext e rfl)⟩

lemma loop_edges (k : ℕ) (i : Fin k) :
    letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 1,
      Topology.CWComplex.openCell (C := univ) 1 a =
        pinchedSquare ''
          {p | (k + 1 : ℝ) * p.1.val = i.val + 1 ∧ 0 < p.2.val ∧ p.2.val < 1} :=
  by exact ⟨Sum.inl i, wall_image .single k i⟩

/-- **The open strips between loop edges on the two-sphere.**

Collapse the boundary of the unit parameter square to the north pole and divide the square
into $k+1$ vertical strips. For each $i=0,\ldots,k$, the image of the points $(s,t)$ with
$i<(k+1)s<i+1$ and $0<t<1$ is an open two-cell of the one-vertex CW structure.

Source: Derived here for the cell-count construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. -/
lemma loop_faces (k : ℕ) (i : Fin (k + 1)) :
    letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 2,
      Topology.CWComplex.openCell (C := univ) 2 a =
        pinchedSquare ''
          {p |
            (i.val : ℝ) < (k + 1) * p.1.val ∧
              (k + 1) * p.1.val < (i.val : ℝ) + 1 ∧ 0 < p.2.val ∧ p.2.val < 1} :=
  by exact ⟨i, strip_image .single k i⟩

lemma meridian_edges (m k : ℕ) (i : Fin k) :
    letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 1,
      Topology.CWComplex.openCell (C := univ) 1 a =
        meridianSquare ''
          {p | (k + 1 : ℝ) * p.1.val = i.val + 1 ∧ 0 < p.2.val ∧ p.2.val < 1} :=
  by exact ⟨Sum.inl i, wall_image (.poles m) k i⟩

lemma meridian_faces (m k : ℕ) (i : Fin (k + 1)) :
    letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 2,
      Topology.CWComplex.openCell (C := univ) 2 a =
        meridianSquare ''
          {p |
            (i.val : ℝ) < (k + 1) * p.1.val ∧
              (k + 1) * p.1.val < (i.val : ℝ) + 1 ∧ 0 < p.2.val ∧ p.2.val < 1} :=
  by exact ⟨i, strip_image (.poles m) k i⟩

/-- **The successive open edges on the subdivided meridian.**

In the meridian construction with $m+1$ seam segments and $k$ other meridians, let $0\leq
i\leq m$. The image of the points $(0,t)$ with $i<(m+1)t<i+1$ is an open one-cell of the
sphere. Here $t$ is the suspension height parameter, running from zero at the south pole to
one at the north pole.

Source: Derived here for the cell-count construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. -/
lemma seam_edges (m k : ℕ) (i : Fin (m + 1)) :
    letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 1,
      Topology.CWComplex.openCell (C := univ) 1 a =
        meridianSquare ''
          {p |
            p.1 = 0 ∧
              (i.val : ℝ) < (m + 1) * p.2.val ∧ (m + 1) * p.2.val < (i.val : ℝ) + 1} := by
  let c : Cells (.poles m) k 1 := Sum.inr i; refine ⟨c, ?_⟩
  change draw _ _ 1 c '' ball 0 1 = _; rw [open_image]; ext z; constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(0, part i (full (u 0))), ⟨rfl, (open_part i _).mp ⟨u 0, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; change s = 0 at hs; subst s
    obtain ⟨v, rfl⟩ := (open_part i t).mpr ht; exact ⟨![v], rfl⟩

lemma marked_vertices (m k : ℕ) (j : Fin (m + 2)) :
    letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 0,
      Topology.CWComplex.openCell (C := univ) 0 a =
        {meridianSquare
            (0,
              ⟨j.val / (m + 1 : ℝ), div_nonneg (by positivity) (by positivity), by
                rw [div_le_one (by positivity : (0 : ℝ) < m + 1)]
                exact_mod_cast Nat.le_of_lt_succ j.isLt⟩)} := by
  obtain ⟨a, h⟩ := tick_surj m j.val (Nat.le_of_lt_succ j.isLt); refine ⟨a, ?_⟩
  change draw (.poles m) k 0 a '' ball 0 1 = _; rw [open_image]
  change range (fun _ : Fin 0 → J ↦ meridianSquare (0, knot a)) = _; rw [range_const]
  apply congrArg singleton; apply congrArg meridianSquare
  apply congrArg (fun t : I ↦ ((0 : I), t)); apply Subtype.ext
  exact congrArg (fun z : ℕ ↦ (z : ℝ) / (m + 1)) h

lemma loop_vertex (k : ℕ) :
    letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 0,
      Topology.CWComplex.openCell (C := univ) 0 a = {pinchedSquare (0, 0)} := by
  refine ⟨(), ?_⟩; change draw .single k 0 () '' ball 0 1 = _; rw [open_image]
  change range (fun _ : Fin 0 → J ↦ pinchedSquare (0, 0)) = _; rw [range_const]

end SphereCellulation
