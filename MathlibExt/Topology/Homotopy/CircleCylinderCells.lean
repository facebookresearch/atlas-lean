/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MappingCylinder
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Tactic

/-! # Marked cells of the mapping cylinder of a circle map -/

public noncomputable section

open Function Set Topology Metric
open MappingCylinder

namespace CircleCylinder

local notation "I" => unitInterval
local notation "T" => UnitAddCircle
variable (f : C(T, T))

-- Separate heights below the seam by a circle of radius 1 − t; at the seam keep only f(a).
private def key (p : T × I) : (ℝ × ℂ) × T :=
  ((p.2.val, ((1 - p.2.val : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)), f p.1)

private def encode : C(MappingCylinder f, (ℝ × ℂ) × T) := by
  let k := Sum.elim (key f) (fun y : T ↦ (((1 : ℝ), (0 : ℂ)), y))
  have h : ∀ x : T, k (.inl (x, 1)) = k (.inr (f x)) := by intro x; simp [k, key]
  exact
    ⟨Quot.lift k (by rintro _ _ ⟨x, rfl, rfl⟩; exact h x),
      continuous_quot_lift _
        (Continuous.sumElim (by unfold key; fun_prop)
          (continuous_const.prodMk continuous_id))⟩

private lemma key_eq {p q : T × I} (h : key f p = key f q) :
    p.2 = q.2 ∧ (p.2 = 1 ∨ p.1 = q.1) ∧ f p.1 = f q.1 := by
  have et : p.2 = q.2 := Subtype.ext (congrArg (fun z : (ℝ × ℂ) × T ↦ z.1.1) h)
  refine ⟨et, ?_, congrArg Prod.snd h⟩; by_cases ht : p.2 = 1
  · exact .inl ht
  right
  have e := congrArg (fun z : (ℝ × ℂ) × T ↦ z.1.2) h
  change
    ((1 - p.2.val : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ) =
      ((1 - q.2.val : ℝ) : ℂ) * (AddCircle.toCircle q.1 : ℂ) at e
  rw [← et] at e
  apply AddCircle.injective_toCircle one_ne_zero; apply Subtype.ext
  apply mul_left_cancel₀ _ e
  exact_mod_cast (sub_ne_zero.mpr (fun eq ↦ ht (Subtype.ext eq.symm)) : 1 - p.2.val ≠ 0)

private lemma enc_inj : Injective (encode f) := by
  rintro ⟨p | a⟩ ⟨q | b⟩ eq
  · obtain ⟨et, h, e⟩ := key_eq f eq; rcases h with h | h
    · change cylinder f p = cylinder f q
      rw [show p = (p.1, 1) from Prod.ext rfl h,
        show q = (q.1, 1) from Prod.ext rfl (et.symm.trans h), cylinder_one,
        cylinder_one, e]
    · rw [show p = q from Prod.ext h et]
  · change cylinder f p = target f b
    have h : p.2 = 1 := Subtype.ext (congrArg (fun z : (ℝ × ℂ) × T ↦ z.1.1) eq)
    have e : f p.1 = b := congrArg (fun z : (ℝ × ℂ) × T ↦ z.2) eq
    rw [show p = (p.1, 1) from Prod.ext rfl h, cylinder_one, e]
  · change target f a = cylinder f q
    have h : q.2 = 1 := Subtype.ext (congrArg (fun z : (ℝ × ℂ) × T ↦ z.1.1) eq.symm)
    have e : f q.1 = a := congrArg (fun z : (ℝ × ℂ) × T ↦ z.2) eq.symm
    rw [show q = (q.1, 1) from Prod.ext rfl h, cylinder_one, e]
  · exact congrArg (target f) (show a = b from congrArg (fun z : (ℝ × ℂ) × T ↦ z.2) eq)

instance hausdorff : T2Space (MappingCylinder f) :=
  T2Space.of_injective_continuous (enc_inj f) (encode f).continuous

lemma cylinder_eq (a b : T) (s t : I) :
    cylinder f (a, s) = cylinder f (b, t) ↔ s = t ∧ (a = b ∨ s = 1 ∧ f a = f b) := by
  constructor
  · intro e; obtain ⟨et, h, k⟩ := key_eq f (congrArg (encode f) e)
    exact ⟨et, h.elim (fun u ↦ .inr ⟨u, k⟩) Or.inl⟩
  · rintro ⟨rfl, rfl | ⟨rfl, h⟩⟩
    · rfl
    · rw [cylinder_one, cylinder_one, h]

lemma at_target (a b : T) (s : I) : cylinder f (a, s) = target f b ↔ s = 1 ∧ f a = b := by
  constructor
  · intro e; have k := congrArg (encode f) e
    exact ⟨Subtype.ext (congrArg (fun z : (ℝ × ℂ) × T ↦ z.1.1) k), congrArg Prod.snd k⟩
  · rintro ⟨rfl, rfl⟩; exact cylinder_one ..

private def clock : C(I, T) :=
  ⟨fun t ↦ (t.val : T), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

private lemma clock0 : clock 0 = 0 := rfl

private lemma clock1 : clock 1 = 0 :=
  AddCircle.coe_period 1

private lemma clockOnto : Surjective clock := by
  intro a
  let z := AddCircle.equivIco 1 0 a
  exact ⟨⟨z.val, z.property.1, by simpa using z.property.2.le⟩, AddCircle.coe_equivIco⟩

private lemma clock_end {s : I} : clock s = 0 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h; obtain ⟨k, e⟩ := (AddCircle.coe_eq_zero_iff ..).mp h
    rw [zsmul_eq_mul, mul_one] at e
    have l : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k from e ▸ s.property.1)
    have u : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 from e ▸ s.property.2)
    interval_cases k <;>
      first
      | exact .inl (Subtype.ext (by simpa using e.symm))
      | exact .inr (Subtype.ext (by simpa using e.symm))
  · rintro (rfl | rfl)
    · exact clock0
    · exact clock1

private lemma clock_inj {s t : I} (h : clock s = clock t) (ht : t ≠ 0 ∧ t ≠ 1) : s = t := by
  have hn : clock t ≠ 0 := fun e ↦ (clock_end.mp e).elim ht.1 ht.2
  have hs : s ≠ 1 := fun e ↦ hn (h ▸ (e ▸ clock1)); apply Subtype.ext
  exact
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0)
          ⟨s.property.1, by
            simpa using lt_of_le_of_ne s.property.2 (fun e ↦ hs (Subtype.ext e))⟩
          ⟨t.property.1, by
            simpa using lt_of_le_of_ne t.property.2 (fun e ↦ ht.2 (Subtype.ext e))⟩).mp
      h

variable (x : T)

def square (p : I × I) : MappingCylinder f :=
  cylinder f (x + clock p.1, p.2)

lemma continuous_square : Continuous (square f x) :=
  (cylinder f).continuous.comp
    ((continuous_const.add (clock.continuous.comp continuous_fst)).prodMk continuous_snd)

lemma square_apply (p : I × I) : square f x p = cylinder f (x + (p.1.val : T), p.2) := by
  unfold square; rfl

/-- **The four sides of the marked square in a circle mapping cylinder.**

For a continuous circle map $f$ and a marked point $x$, the bottom side at parameter $s$ is
the source point $x+[s]$. The top side is the target point $f(x+[s])$. Both vertical sides at
parameter $s$ are the point at height $s$ over $x$. Here $[s]$ is reduction modulo one.

Source: Derived here for the CW structure posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 17(a), printed p. 19. -/
lemma sides (s : I) :
    square f x (s, 0) = source f (x + (s.val : T)) ∧
      square f x (s, 1) = target f (f (x + (s.val : T))) ∧
        square f x (0, s) = cylinder f (x, s) ∧ square f x (1, s) = cylinder f (x, s) := by
  refine ⟨rfl, cylinder_one .., ?_, ?_⟩ <;> change cylinder f (x + clock _, s) = _ <;>
    first
    | rw [clock0, add_zero]
    | rw [clock1, add_zero]

private abbrev Code :=
  Bool × Fin 3

private abbrev Ptn :=
  Fin 2 → Fin 3

local notation "Side" => Set.Icc (-1:ℝ) 1
local notation "Cube" => Fin 2 → Side
private def level (t : I) : Fin 3 :=
  if t = 0 then 0 else if t = 1 then 2 else 1

private def flag (a b : T) : Bool :=
  decide (a ≠ b)

private lemma flag_false (a b : T) : flag a b = false ↔ a = b := by simp [flag]

-- Tag a point by its height stratum and whether it misses the marked point there.
private def stamp (f : C(T, T)) (x : T) : MappingCylinder f → Code :=
  Quot.lift
    (Sum.elim
      (fun p : T × I ↦
        if p.2 = 1 then (flag (f p.1) (f x), 2) else (flag p.1 x, level p.2))
      (fun y : T ↦ (flag y (f x), 2)))
    (by rintro _ _ ⟨a, rfl, rfl⟩; simp)

private def cv (v : Side) : I :=
  ⟨(v.val + 1) / 2, by constructor <;> linarith [v.property.1, v.property.2]⟩

private def bk (v : I) : Side :=
  ⟨2 * v.val - 1, by constructor <;> linarith [v.property.1, v.property.2]⟩

private lemma cv_bk (v : I) : cv (bk v) = v := by
  apply Subtype.ext
  change (2 * v.val - 1 + 1) / 2 = v.val; ring

private lemma cv_inj : Injective cv := by
  intro v w e; apply Subtype.ext
  have h := congrArg Subtype.val e; change (v.val + 1) / 2 = (w.val + 1) / 2 at h
  linarith

private lemma cvC : Continuous cv :=
  ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _

private def slot (r : ℝ) : Fin 3 :=
  if r = -1 then 0 else if r = 1 then 2 else 1

private def mark (u : Cube) : Ptn := fun j ↦ slot (u j).val

private lemma low (s : ℝ) : slot s = 0 ↔ s = -1 := by unfold slot; split_ifs <;> simp_all

private lemma high (s : ℝ) : slot s = 2 ↔ s = 1 := by
  unfold slot
  split_ifs <;> simp_all; norm_num

private lemma middle (s : Side) : slot s.val = 1 ↔ |s.val| < 1 := by
  rw [abs_lt]
  unfold slot; split_ifs with lo hi
  · rw [lo]; norm_num
  · rw [hi]; norm_num
  exact
    iff_of_true rfl
      ⟨lt_of_le_of_ne s.property.1 (Ne.symm lo), lt_of_le_of_ne s.property.2 hi⟩

private lemma cv0 (v : Side) : cv v = 0 ↔ v.val = -1 := by
  constructor
  · intro h
    have e := congrArg Subtype.val h; change (v.val + 1) / 2 = 0 at e; linarith
  · intro h
    apply Subtype.ext; change (v.val + 1) / 2 = 0; rw [h]; ring

private lemma cv1 (v : Side) : cv v = 1 ↔ v.val = 1 := by
  constructor
  · intro h
    have e := congrArg Subtype.val h; change (v.val + 1) / 2 = 1 at e; linarith
  · intro h
    apply Subtype.ext; change (v.val + 1) / 2 = 1; rw [h]; ring

private lemma slot_cv (v : Side) : level (cv v) = slot v.val := by
  simp only [level, cv0, cv1, slot]

private def arc (y : T) (v : Side) : T :=
  y + clock (cv v)

private lemma arc_flag (y : T) (v : Side) : flag (arc y v) y = (slot v.val == 1) := by
  have h : arc y v = y ↔ v.val = -1 ∨ v.val = 1 := by
    change y + clock (cv v) = y ↔ _
    rw [add_eq_left, clock_end, cv0, cv1]
  unfold flag
  by_cases a : v.val = -1
  · have e := h.mpr (.inl a); simp [e, slot, a]
  by_cases b : v.val = 1
  · have e := h.mpr (.inr b); norm_num [e, slot, b]
  · have e : arc y v ≠ y := fun e ↦ (h.mp e).elim a b; simp [e, slot, a, b]

private lemma arc_unique (y : T) {v w : Side} (hw : slot w.val = 1)
    (e : arc y v = arc y w) : v = w := by
  apply cv_inj
  apply clock_inj (add_left_cancel e); constructor
  · intro k
    have h : slot w.val = 0 := (low _).mpr ((cv0 _).mp k); omega
  · intro k
    have h : slot w.val = 2 := (high _).mpr ((cv1 _).mp k); omega

private def code (c : Code) : Ptn :=
  ![if c.1 then 1 else 0, c.2]

private def dim (p : Ptn) : ℕ :=
  Fintype.card { j : Fin 2 // p j = 1 }

private def refines (p q : Ptn) : Prop :=
  ∀ j, p j ≠ 1 → q j = p j

private instance decRefines (p q : Ptn) : Decidable (refines p q) :=
  inferInstanceAs (Decidable (∀ j : Fin 2, p j ≠ 1 → q j = p j))

-- A top face may hit either target cell. Only the marked corner must hit the vertex.
private def normalize (c : Code) (q : Ptn) (k : Bool) : Code :=
  if c.2 = 2 then (q 0 == 1, 2) else if q 1 = 2 then (k, 2) else (q 0 == 1, q 1)

private lemma classification :
    ∀ c : Code,
      ∀ q : Ptn,
        ∀ k : Bool,
          refines (code c) q →
            (k = true → q 0 = 1) →
              (normalize c q k = c ↔ q = code c) ∧
                (q ≠ code c → dim (code (normalize c q k)) < dim (code c)) :=
  by decide

private def put (c : Code) (u : Cube) : MappingCylinder f :=
  if c.2 = 2 then target f (arc (f x) (u 0)) else cylinder f (arc x (u 0), cv (u 1))

private lemma putC (c : Code) : Continuous (put f x c) := by
  have aa (y : T) : Continuous (fun u : Cube ↦ arc y (u 0)) :=
    continuous_const.add
      (clock.continuous.comp (cvC.comp (continuous_apply (0 : Fin 2))))
  unfold put; split_ifs
  · exact (target f).continuous.comp (aa _)
  · exact
      (cylinder f).continuous.comp
        ((aa _).prodMk (cvC.comp (continuous_apply (1 : Fin 2))))

private lemma read_put (c : Code) (u : Cube) :
    ∃ k : Bool,
      (k = true → mark u 0 = 1) ∧ stamp f x (put f x c u) = normalize c (mark u) k := by
  let k := flag (f (arc x (u 0))) (f x); refine ⟨k, ?_, ?_⟩
  · intro e; by_contra h
    have w : flag (arc x (u 0)) x = false := by
      rw [arc_flag]
      exact beq_eq_false_iff_ne.mpr h
    have v : arc x (u 0) = x := (flag_false ..).mp w
    change flag (f (arc x (u 0))) (f x) = true at e; rw [v] at e; simp [flag] at e
  · by_cases t : c.2 = 2
    · rw [put, ite_eq_left t, normalize, ite_eq_left t]
      change (flag (arc (f x) (u 0)) (f x), 2) = _; rw [arc_flag]; rfl
    · rw [put, ite_eq_right t, normalize, ite_eq_right t]
      change
        (if cv (u 1) = 1 then (k, 2) else (flag (arc x (u 0)) x, level (cv (u 1)))) = _
      simp only [arc_flag, slot_cv, mark, cv1, high]

private lemma put_inj {c : Code} {u v : Cube} (hu : mark u = code c)
    (hv : mark v = code c) (e : put f x c u = put f x c v) : u = v := by
  have hor (y : T) (ea : arc y (u 0) = arc y (v 0)) : u 0 = v 0 := by
    by_cases b : c.1 = true
    · exact arc_unique y (by change mark v 0 = 1; rw [hv]; simp [code, b]) ea
    · apply Subtype.ext
      have h (w : Cube) (q : mark w = code c) : (w 0).val = -1 :=
        (low _).mp (by change mark w 0 = 0; rw [q]; simp [code, b])
      rw [h u hu, h v hv]
  by_cases t : c.2 = 2
  · simp only [put, ite_eq_left t] at e
    have a := hor _ ((deformation_retracts_onto_target f).1.injective e); funext j
    fin_cases j
    · exact a
    · apply Subtype.ext
      have high' (w : Cube) (q : mark w = code c) : (w 1).val = 1 :=
        (high _).mp (by change mark w 1 = 2; rw [q]; exact t)
      exact (high' u hu).trans (high' v hv).symm
  · simp only [put, ite_eq_right t] at e; obtain ⟨vt, ea⟩ := (cylinder_eq f ..).mp e
    have a :=
      hor x
        (ea.resolve_right
          (fun h ↦
            t (by change code c 1 = 2; rw [← hu]; exact (high _).mpr ((cv1 _).mp h.1))))
    funext j; fin_cases j
    · exact a
    · exact cv_inj vt

private lemma arc_param (y z : T) :
    ∃ v : Side, arc y v = z ∧ slot v.val = (if z = y then 0 else 1) := by
  by_cases h : z = y
  · subst z; refine ⟨bk 0, ?_, ?_⟩
    · unfold arc; rw [cv_bk, clock0, add_zero]
    · simp [bk, slot]
  · obtain ⟨s, hs⟩ := clockOnto (z - y)
    have nz : clock s ≠ 0 := fun e ↦ h (sub_eq_zero.mp (hs ▸ e)); refine ⟨bk s, ?_, ?_⟩
    · unfold arc; rw [cv_bk, hs, add_comm, sub_add_cancel]
    · rw [ite_eq_right h]
      have hn : slot (bk s).val ≠ 0 := fun e ↦
        nz (by rw [← cv_bk s, (cv0 _).mpr ((low _).mp e), clock0])
      have hn' : slot (bk s).val ≠ 2 := fun e ↦
        nz (by rw [← cv_bk s, (cv1 _).mpr ((high _).mp e), clock1])
      omega

private lemma represents (z : MappingCylinder f) :
    ∃ u : Cube, mark u = code (stamp f x z) ∧ put f x (stamp f x z) u = z := by
  have top (y : T) :
    ∃ u : Cube,
      mark u = code (stamp f x (target f y)) ∧
        put f x (stamp f x (target f y)) u = target f y := by
    obtain ⟨v, h, l⟩ := arc_param (f x) y; refine ⟨![v, bk 1], ?_, ?_⟩
    · funext j; fin_cases j
      · change slot v.val = if flag y (f x) then 1 else 0; rw [l]
        by_cases eq : y = f x <;> simp [eq, flag]
      · apply (high _).mpr; norm_num [bk]
    · change target f (arc (f x) v) = _; rw [h]
  obtain ⟨p | y⟩ := z
  · by_cases ht : p.2 = 1
    · change
        ∃ u,
          mark u = code (stamp f x (cylinder f p)) ∧
            put f x (stamp f x (cylinder f p)) u = cylinder f p
      rw [show p = (p.1, 1) from Prod.ext rfl ht, cylinder_one]; exact top _
    obtain ⟨v, h, l⟩ := arc_param x p.1; let c : Code := (flag p.1 x, level p.2)
    have sc : stamp f x (cylinder f p) = c := by
      change (if p.2 = 1 then _ else _) = c
      rw [ite_eq_right ht]
    have hc : c.2 ≠ 2 := by change level p.2 ≠ 2; unfold level; split_ifs <;> simp_all
    change
      ∃ u,
        mark u = code (stamp f x (cylinder f p)) ∧
          put f x (stamp f x (cylinder f p)) u = cylinder f p
    rw [sc]; refine ⟨![v, bk p.2], ?_, ?_⟩
    · funext j; fin_cases j
      · change slot v.val = if flag p.1 x then 1 else 0; rw [l]
        by_cases eq : p.1 = x <;> simp [eq, flag]
      · change slot (bk p.2).val = level p.2
        rw [← slot_cv, cv_bk]
    · rw [put, ite_eq_right hc]; change cylinder f (arc x v, cv (bk p.2)) = _
      rw [h, cv_bk]
  · exact top y

private def Index (n : ℕ) :=
  { c : Code // dim (code c) = n }

private def indexing {n : ℕ} (c : Index n) :=
  Fintype.equivFinOfCardEq c.property

private def clamp : ℝ → Side :=
  Set.projIcc (-1) 1 (by norm_num)

private lemma clamp_val {x : ℝ} (h : |x| ≤ 1) : (clamp x).val = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (abs_le.mp h))

private lemma clampC : Continuous clamp :=
  continuous_projIcc

private def fill {n : ℕ} (c : Index n) (x : Fin n → ℝ) : Cube := fun j ↦
  if h : code c.val j = 1 then clamp (x (indexing c ⟨j, h⟩))
  else
    if code c.val j = 0 then ⟨-1, by norm_num, by norm_num⟩
    else ⟨1, by norm_num, by norm_num⟩

private lemma fillC {n : ℕ} (c : Index n) : Continuous (fill c) := by
  apply continuous_pi; intro j; unfold fill
  split_ifs <;>
    first
    | exact clampC.comp (continuous_apply _)
    | exact continuous_const

private lemma refines_fill {n : ℕ} (c : Index n) (x : Fin n → ℝ) :
    refines (code c.val) (mark (fill c x)) := by
  intro j h; change slot ((fill c x) j).val = _; rw [fill, dite_eq_right h]
  by_cases k : code c.val j = 0
  · rw [ite_eq_left k, k]; exact (low _).mpr rfl
  · have val : code c.val j = 2 := by have h₁ := (code c.val j).isLt; omega
    rw [ite_eq_right k, val]; exact (high _).mpr rfl

private def probe {n : ℕ} (c : Index n) (u : Cube) : Fin n → ℝ := fun i ↦
  (u ((indexing c).symm i).val).val

private lemma ball_cond {n : ℕ} (x : Fin n → ℝ) : x ∈ ball 0 1 ↔ ∀ i, |x i| < 1 := by
  rw [mem_ball, dist_zero_right]; exact pi_norm_lt_iff (by norm_num)

private lemma closed_cond {n : ℕ} (x : Fin n → ℝ) :
    x ∈ closedBall 0 1 ↔ ∀ i, |x i| ≤ 1 := by
  rw [mem_closedBall, dist_zero_right]
  exact pi_norm_le_iff_of_nonneg (by norm_num)

private lemma read_fill {n : ℕ} (c : Index n) {x : Fin n → ℝ} (h : x ∈ closedBall 0 1) :
    probe c (fill c x) = x := by
  funext i; let j := { k : Fin 2 // code c.val k = 1 }
  let u : j := (indexing c).symm i; change (fill c x u.val).val = _
  rw [fill, dite_eq_left u.property]
  change (clamp (x (indexing c ((indexing c).symm i)))).val = _
  rw [(indexing c).apply_symm_apply]; exact clamp_val ((closed_cond _).mp h i)

private lemma fill_open_iff {n : ℕ} (c : Index n) {x : Fin n → ℝ}
    (h : x ∈ closedBall 0 1) : mark (fill c x) = code c.val ↔ x ∈ ball 0 1 := by
  constructor
  · intro e; apply (ball_cond _).mpr; intro i; rw [← congrFun (read_fill c h) i]
    apply (middle _).mp; change mark (fill c x) _ = 1; rw [e]
    exact ((indexing c).symm i).property
  · intro e; funext j; by_cases l : code c.val j = 1
    · rw [l]; change slot ((fill c x) j).val = 1; apply (middle _).mpr
      rw [fill, dite_eq_left l, clamp_val ((closed_cond _).mp h _)]
      exact (ball_cond _).mp e _
    · exact refines_fill c x j l

private lemma recover {n : ℕ} (c : Index n) (u : Cube) (m : mark u = code c.val) :
    fill c (probe c u) = u := by
  funext j; apply Subtype.ext; rw [fill]; split_ifs with h k
  · change (clamp ((u (((indexing c).symm (indexing c ⟨j, h⟩)).val)).val)).val = _
    rw [(indexing c).symm_apply_apply]; exact clamp_val (abs_le.mpr (u j).property)
  · exact ((low _).mp ((congrFun m j).trans k)).symm
  · have eq : code c.val j = 2 := by have t := (code c.val j).isLt; omega
    exact ((high _).mp ((congrFun m j).trans eq)).symm

private lemma in_probe {n : ℕ} (c : Index n) (u : Cube) (m : mark u = code c.val) :
    probe c u ∈ ball 0 1 := by
  apply (ball_cond _).mpr; intro i; apply (middle _).mp
  change mark u _ = 1; rw [m]; exact ((indexing c).symm i).property

private abbrev V (n : ℕ) :=
  Fin n → ℝ

private def cellMap {n : ℕ} (c : Index n) (v : V n) : MappingCylinder f :=
  put f x c.val (fill c v)

private lemma cellC {n : ℕ} (c : Index n) : Continuous (cellMap f x c) :=
  (putC f x _).comp (fillC c)

private lemma label_open {n : ℕ} (c : Index n) {v : V n} (h : v ∈ closedBall 0 1) :
    stamp f x (cellMap f x c v) = c.val ↔ v ∈ ball 0 1 := by
  obtain ⟨k, hk, e⟩ := read_put f x c.val (fill c v)
  rw [show stamp f x (cellMap f x c v) = _ from e]
  exact ((classification _ _ k (refines_fill c v) hk).1).trans (fill_open_iff c h)

private lemma unique_lift {n : ℕ} (c : Index n) {v w : V n} (hv : v ∈ closedBall 0 1)
    (hw : w ∈ ball 0 1) (e : cellMap f x c v = cellMap f x c w) : v = w := by
  have a : stamp f x (cellMap f x c w) = c.val :=
    (label_open f x c (ball_subset_closedBall hw)).mpr hw
  have b : v ∈ ball 0 1 := (label_open f x c hv).mp (e ▸ a)
  have eq :=
    put_inj f x ((fill_open_iff c hv).mpr b)
      ((fill_open_iff c (ball_subset_closedBall hw)).mpr hw) e
  exact
    (read_fill c hv).symm.trans
      ((congrArg (probe c) eq).trans (read_fill c (ball_subset_closedBall hw)))

private lemma inj_cell {n : ℕ} (c : Index n) : InjOn (cellMap f x c) (ball 0 1) :=
  fun _ hx _ hy h ↦ unique_lift f x c (ball_subset_closedBall hx) hy h

private def chart {n : ℕ} (c : Index n) : PartialEquiv (V n) (MappingCylinder f) :=
  InjOn.toPartialEquiv (cellMap f x c) (ball 0 1)
    (inj_cell f x c)
      -- Over an open cell even the closed characteristic cube has unique preimages.
      -- Images of closed subsets of that compact cube therefore detect inverse continuity.

-- Over an open cell even the closed characteristic cube has unique preimages.
-- Images of closed subsets of that compact cube therefore detect inverse continuity.
-- The inverse on an open cell is continuous: test closed sets on its compact closed cube.
private lemma inverseC {n : ℕ} (c : Index n) :
    ContinuousOn (chart f x c).symm (chart f x c).target := by
  let fn := cellMap f x c; let openPart := fn '' ball 0 1
  change ContinuousOn (chart f x c).symm openPart
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_isClosed.mpr; intro S hS
  have cl : IsClosed (fn '' (closedBall (0 : V n) 1 ∩ S)) :=
    ((isCompact_closedBall _ _).inter_right hS).image (cellC f x c) |>.isClosed
  convert cl.preimage (continuous_subtype_val (p := fun z ↦ z ∈ openPart)) using 1; ext z
  change
    (chart f x c).symm z.val ∈ S ↔ ∃ x, x ∈ closedBall (0 : V n) 1 ∩ S ∧ fn x = z.val
  obtain ⟨u, hx, e⟩ := z.property
  have inv : (chart f x c).symm z.val = u := e ▸ (chart f x c).left_inv hx; rw [inv]
  exact
    ⟨fun m ↦ ⟨u, ⟨ball_subset_closedBall hx, m⟩, e⟩, fun ⟨y, ⟨hy, ys⟩, ey⟩ ↦
      unique_lift f x c hy hx (ey.trans e.symm) ▸ ys⟩

private def idx (c : Code) : Index (dim (code c)) :=
  ⟨c, rfl⟩

private lemma cell_of (z : MappingCylinder f) :
    z ∈ cellMap f x (idx (stamp f x z)) '' ball 0 1 := by
  obtain ⟨u, hu, e⟩ := represents f x z; let i := idx (stamp f x z)
  refine ⟨probe i u, in_probe i u hu, ?_⟩; change put f x _ (fill i (probe i u)) = z
  rw [recover i u hu]; exact e

private lemma lower {n : ℕ} (c : Index n) {v : V n} (h : v ∈ sphere 0 1) :
    ∃ m < n, ∃ b : Index m, cellMap f x c v ∈ cellMap f x b '' closedBall 0 1 := by
  have hv : v ∉ ball 0 1 := by rw [mem_ball, mem_sphere.mp h]; exact lt_irrefl _
  obtain ⟨k, hk, e⟩ := read_put f x c.val (fill c v); let z := cellMap f x c v
  let l := stamp f x z; have el : l = normalize c.val (mark (fill c v)) k := e
  refine ⟨dim (code l), ?_, idx l, image_mono ball_subset_closedBall (cell_of f x z)⟩
  rw [el]
  exact
    lt_of_lt_of_eq
      ((classification _ _ k (refines_fill c v) hk).2
        (fun eq ↦ hv ((fill_open_iff c (sphere_subset_closedBall h)).mp eq)))
      c.property

private lemma disjoint_cells :
    (univ : Set (Σ n, Index n)).PairwiseDisjoint
      (fun ni ↦ cellMap f x ni.2 '' ball 0 1) := by
  intro ⟨n, c⟩ _ ⟨m, d⟩ _ ne; apply disjoint_left.mpr; rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  have h : d.val = c.val :=
    ((label_open f x d (ball_subset_closedBall hw)).mpr hw).symm.trans
      ((congrArg (stamp f x) e).trans
        ((label_open f x c (ball_subset_closedBall hv)).mpr hv))
  have mn : m = n :=
    d.property.symm.trans ((congrArg (fun p ↦ dim (code p)) h).trans c.property)
  subst m; exact ne (congrArg (Sigma.mk n) (Subtype.ext h.symm))

private instance finiteIndex (n : ℕ) : Fintype (Index n) :=
  inferInstanceAs (Fintype { c : Code // dim (code c) = n })

@[implicit_reducible]
def decomposition : CWComplex (univ : Set (MappingCylinder f)) where
  cell := Index
  map _ := chart f x
  source_eq _ _ := rfl
  continuousOn _ c := (cellC f x c).continuousOn
  continuousOn_symm _ c := inverseC f x c
  pairwiseDisjoint' := disjoint_cells f x
  mapsTo' n
    c := by
    refine ⟨fun _ ↦ Finset.univ, ?_⟩; intro v h
    obtain ⟨m, lt, d, w⟩ := lower f x c h; apply mem_iUnion.mpr
    refine
      ⟨m, mem_iUnion.mpr ⟨lt, mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨Finset.mem_univ _, w⟩⟩⟩⟩
  closed' S _
    h := by
    have eq : S = ⋃ c : Code, S ∩ cellMap f x (idx c) '' closedBall 0 1 := by
      ext z
      rw [mem_iUnion]; constructor
      · intro m
        exact ⟨stamp f x z, m, image_mono ball_subset_closedBall (cell_of f x z)⟩
      · rintro ⟨_, m, _⟩; exact m
    rw [eq]; exact isClosed_iUnion_of_finite (fun c ↦ h _ (idx c))
  union' := by
    apply eq_univ_of_forall; intro z; let c := stamp f x z
    have h := image_mono ball_subset_closedBall (cell_of f x z)
    apply mem_iUnion.mpr; exact ⟨_, mem_iUnion.mpr ⟨idx c, h⟩⟩

private lemma dims : ∀ c : Code, dim (code c) ≤ 2 := by decide

private lemma index_card (n : ℕ) :
    Nat.card (Index n) = Fintype.card { c : Code // dim (code c) = n } := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- **Two vertices, three edges and one face in a circle mapping cylinder.**

For every continuous self-map $f$ of the circle and every choice of source vertex $x$, the CW
structure on its entire mapping cylinder has two zero-cells, three one-cells, one two-cell and
no cells in higher dimensions.

Source: The CW assertion is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 17(a), printed p. 19. The counts of this marked structure are derived
here. -/
lemma cell_counts :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 0) = 2 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 1) = 3 ∧
        Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 2) = 1 ∧
          ∀ n : ℕ,
            IsEmpty (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) (n + 3)) := by
  change
    Nat.card (Index 0) = 2 ∧
      Nat.card (Index 1) = 3 ∧ Nat.card (Index 2) = 1 ∧ ∀ n, IsEmpty (Index (n + 3))
  rw [index_card, index_card, index_card]; refine ⟨by decide, by decide, by decide, ?_⟩
  intro n; exact ⟨fun c ↦ by have h := dims c.val; have e := c.property; omega⟩

lemma finite_cells :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    CWComplex.Finite (univ : Set (MappingCylinder f)) := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  exact
    { eventually_isEmpty_cell :=
        Filter.eventually_atTop.mpr
          ⟨3, fun n hn ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [Nat.add_comm]; exact (cell_counts f x).2.2.2 m⟩
      finite_cell := fun n ↦ (inferInstance : Finite (Index n)) }

private def labelLevel (top : Bool) : Fin 3 :=
  if top then 2 else 0

private def endMap (top : Bool) : C(T, MappingCylinder f) :=
  if top then target f else source f

private lemma end_level (top : Bool) (z : MappingCylinder f) :
    z ∈ range (endMap f top) ↔ (stamp f x z).2 = labelLevel top := by
  constructor
  · rintro ⟨a, rfl⟩; cases top
    · change (if (0 : I) = 1 then _ else (flag a x, level 0)).2 = 0; simp [level]
    · rfl
  · obtain ⟨p | a⟩ := z
    · by_cases h : p.2 = 1
      · change (stamp f x (cylinder f p)).2 = _ → cylinder f p ∈ range (endMap f top)
        rw [show p = (p.1, 1) from Prod.ext rfl h, cylinder_one]; cases top
        · intro e; exact ((by decide : (2 : Fin 3) ≠ 0) e).elim
        · intro _; exact ⟨f p.1, rfl⟩
      · change (if p.2 = 1 then _ else (flag p.1 x, level p.2)).2 = _ → _
        rw [ite_eq_right h]; cases top
        · intro e
          have e' : p.2 = 0 := by
            change level p.2 = 0 at e; unfold level at e
            split_ifs at e <;> simp_all
          exact ⟨p.1, congrArg (cylinder f) (Prod.ext rfl e'.symm)⟩
        · intro e; change level p.2 = 2 at e; unfold level at e
          split_ifs at e <;> simp_all
    · cases top
      · intro h; exact ((by decide : (2 : Fin 3) ≠ 0) h).elim
      · intro _; exact ⟨a, rfl⟩

private lemma open_iff {n : ℕ} (c : Index n) (z : MappingCylinder f) :
    z ∈ cellMap f x c '' ball 0 1 ↔ stamp f x z = c.val := by
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (label_open f x c (ball_subset_closedBall hv)).mpr hv
  · intro e
    obtain ⟨u, hu, h⟩ := represents f x z
    rw [e] at hu h
    refine ⟨probe c u, in_probe c u hu, ?_⟩
    change put f x c.val (fill c (probe c u)) = z
    rw [recover c u hu, h]

private lemma end_cells (top : Bool) (b : Bool) :
    {z | stamp f x z = (b, labelLevel top)} =
      endMap f top '' {a | flag a (if top then f x else x) = b} := by
  have end_stamp (a : T) : stamp f x (endMap f top a) =
      (flag a (if top then f x else x), labelLevel top) := by
    cases top
    · change (if (0 : I) = 1 then _ else (flag a x, level 0)) = (flag a x, 0)
      simp [level]
    · rfl
  ext z; constructor
  · intro h
    obtain ⟨a, rfl⟩ := (end_level f x top z).mpr (congrArg Prod.snd h)
    exact ⟨a, congrArg Prod.fst ((end_stamp a).symm.trans h), rfl⟩
  · rintro ⟨a, h, rfl⟩
    exact (end_stamp a).trans (Prod.ext h rfl)

lemma marked_vertices :
    letI := decomposition f x
    ∃ a b : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 0,
      Topology.CWComplex.openCell (C := univ) 0 a = {source f x} ∧
      Topology.CWComplex.openCell (C := univ) 0 b = {target f (f x)} := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  let a : Index 0 := ⟨(false, 0), by decide⟩
  let b : Index 0 := ⟨(false, 2), by decide⟩
  have eq (i : Index 0) : Topology.CWComplex.openCell (C := univ) 0 i =
      {z | stamp f x z = i.val} := Set.ext (open_iff f x i)
  refine ⟨a, b, ?_, ?_⟩
  · rw [eq]; simpa [a, flag, endMap, labelLevel] using end_cells f x false false
  · rw [eq]; simpa [b, flag, endMap, labelLevel] using end_cells f x true false

/-- **The three open edges in a circle mapping cylinder.**

Fix $x$ on the source circle of a continuous circle self-map $f$. Three open one-cells of the
marked cylinder structure are the source circle minus its marked point $x$, the target circle
minus its marked point $f(x)$, and the open vertical interval over $x$.

Source: Derived here for the CW structure posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 17(a), printed p. 19. -/
lemma marked_edges :
    letI := decomposition f x
    ∃ a b c : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 1,
      Topology.CWComplex.openCell (C := univ) 1 a = source f '' {y | y ≠ x} ∧
      Topology.CWComplex.openCell (C := univ) 1 b = target f '' {y | y ≠ f x} ∧
      Topology.CWComplex.openCell (C := univ) 1 c = (fun t : I ↦ cylinder f (x, t)) '' Ioo 0 1 := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  let a : Index 1 := ⟨(true, 0), by decide⟩
  let b : Index 1 := ⟨(true, 2), by decide⟩
  let c : Index 1 := ⟨(false, 1), by decide⟩
  have eq (i : Index 1) : Topology.CWComplex.openCell (C := univ) 1 i = {z | stamp f x z = i.val} :=
    Set.ext (open_iff f x i)
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · rw [eq]; simpa [a, flag, endMap, labelLevel] using end_cells f x false true
  · rw [eq]; simpa [b, flag, endMap, labelLevel] using end_cells f x true true
  · rw [eq]; ext z; constructor
    · intro h; obtain ⟨p | y⟩ := z
      · change (if p.2 = 1 then (_, (2 : Fin 3)) else (flag p.1 x, level p.2)) = (false, 1) at h
        split_ifs at h with ht
        · simp at h
        · have ea := (flag_false ..).mp (congrArg Prod.fst h)
          have eb : level p.2 = 1 := congrArg Prod.snd h
          have h0 : p.2 ≠ 0 := fun e ↦ by simp [e, level] at eb
          refine ⟨p.2, ⟨lt_of_le_of_ne (bot_le : 0 ≤ p.2) h0.symm,
            lt_of_le_of_ne (le_top : p.2 ≤ 1) ht⟩, congrArg (cylinder f) (Prod.ext ea.symm rfl)⟩
      · exact (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd h) |>.elim
    · rintro ⟨t, ⟨hl, hr⟩, rfl⟩
      change (if t = 1 then _ else (flag x x, level t)) = (false, 1)
      simp [hr.ne, hl.ne', flag, level]

private def endComplex (top : Bool) :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    Topology.CWComplex.Subcomplex (univ : Set (MappingCylinder f)) := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  refine
    { carrier := range (endMap f top),
      «I» := fun n ↦ {c : Index n | c.val.2 = labelLevel top},
      closed' := (isCompact_range (endMap f top).continuous).isClosed, union' := ?_ }
  rw [empty_union]; ext z; constructor
  · intro h; obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨⟨c, hc⟩, v, hv, rfl⟩ := mem_iUnion.mp hn; apply (end_level f x top _).mpr
    change (stamp f x (cellMap f x c v)).2 = labelLevel top
    rw [(label_open f x c (ball_subset_closedBall hv)).mpr hv]; exact hc
  · intro h; let c := idx (stamp f x z); apply mem_iUnion.mpr
    refine ⟨_, mem_iUnion.mpr ⟨⟨c, (end_level f x top z).mp h⟩, cell_of f x z⟩⟩

/-- **The source and target circles are subcomplexes of the marked mapping cylinder.**

For a continuous circle self-map $f$ and a choice of vertex on its source, the marked CW
structure on the mapping cylinder has two subcomplexes whose underlying sets are exactly the
images of the source and target inclusions, respectively.

Source: Derived here for the CW structure posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 17(a), printed p. 19. -/
lemma circle_subcomplexes :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    ∃ A B : Topology.CWComplex.Subcomplex (univ : Set (MappingCylinder f)),
      (A : Set (MappingCylinder f)) = range (source f) ∧
        (B : Set (MappingCylinder f)) = range (target f) := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  exact ⟨endComplex f x false, endComplex f x true, rfl, rfl⟩

@[expose]
def spine : Set (MappingCylinder f) :=
  range (source f) ∪ range (target f) ∪ range (fun t : I ↦ cylinder f (x, t))

private lemma spine_iff (z : MappingCylinder f) :
    z ∈ spine f x ↔ dim (code (stamp f x z)) ≤ 1 := by
  have table : ∀ c : Code, dim (code c) ≤ 1 ↔ c.2 = 0 ∨ c.2 = 2 ∨ c.1 = false := by
    decide
  rw [table]; constructor
  · rintro ((a | b) | ⟨t, rfl⟩)
    · exact .inl ((end_level f x false z).mp a)
    · exact .inr (.inl ((end_level f x true z).mp b))
    · by_cases h : t = 1
      · subst t
        exact
          .inr
            (.inl
              (by change (stamp f x (cylinder f (x, 1))).2 = 2; rw [cylinder_one]; rfl))
      · right; right; change (if t = 1 then _ else (flag x x, level t)).1 = false
        simp [h, flag]
  · rintro (a | b | c)
    · exact .inl (.inl ((end_level f x false z).mpr a))
    · exact .inl (.inr ((end_level f x true z).mpr b))
    · obtain ⟨p | a⟩ := z
      · by_cases h : p.2 = 1
        · left; right
          exact
            ⟨f p.1,
              (show cylinder f p = target f (f p.1) by
                  rw [show p = (p.1, 1) from Prod.ext rfl h, cylinder_one]).symm⟩
        · right; change (if p.2 = 1 then _ else (flag p.1 x, level p.2)).1 = false at c
          rw [ite_eq_right h] at c; have eq : p.1 = x := (flag_false ..).mp c
          exact ⟨p.2, congrArg (cylinder f) (Prod.ext eq.symm rfl)⟩
      · exact .inl (.inr ⟨a, rfl⟩)

lemma skeleton_one :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    (Topology.CWComplex.skeleton (univ : Set (MappingCylinder f)) 1 :
        Set (MappingCylinder f)) =
      spine f x := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  ext z
  change z ∈ Topology.CWComplex.skeleton (univ : Set (MappingCylinder f)) 1 ↔ _
  rw [Topology.CWComplex.mem_skeleton_iff, spine_iff]; constructor
  · rintro ⟨n, hn, c, v, hv, rfl⟩; change dim (code (stamp f x (cellMap f x c v))) ≤ 1
    rw [(label_open f x c (ball_subset_closedBall hv)).mpr hv, c.property]
    exact_mod_cast hn
  · intro h; refine ⟨_, ?_, idx (stamp f x z), cell_of f x z⟩; exact_mod_cast h

/-- **A characteristic square for the two-cell of a circle mapping cylinder.**

For every continuous circle self-map $f$ and choice of source vertex $x$, there is a two-cell
and a homeomorphism of the parameter square to its closed characteristic ball under which its
characteristic map is $(s,t)\mapsto[(x+[s],t)]$. Brackets on $s$ denote reduction modulo one;
the outer brackets denote a point of the mapping cylinder.

Source: Derived here for the CW structure posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 17(a), printed p. 19. -/
lemma characteristic :
    let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
    ∃ i : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 2,
      ∃ e : (I × I) ≃ₜ closedBall (0 : Fin 2 → ℝ) 1,
        ∀ p, Topology.CWComplex.map (C := univ) 2 i (e p).val = square f x p := by
  let _ : CWComplex (univ : Set (MappingCylinder f)) := decomposition f x
  let c : Index 2 := ⟨(true, 1), by decide⟩
  let u (p : I × I) : Cube := ![bk p.1, bk p.2]
  let F (p : I × I) : Fin 2 → ℝ := probe c (u p)
  have allFree (j : Fin 2) : code c.val j = 1 := by fin_cases j <;> rfl
  have recoverAll (p : I × I) : fill c (F p) = u p := by
    funext j
    rw [fill, dite_eq_left (allFree j)]
    change clamp ((u p) ((indexing c).symm (indexing c ⟨j, _⟩)).val).val = _
    rw [(indexing c).symm_apply_apply]; exact Set.projIcc_val ..
  have cb : Continuous bk :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  have cu : Continuous u := by
    apply continuous_pi; intro j; fin_cases j
    · exact cb.comp continuous_fst
    · exact cb.comp continuous_snd
  have cF : Continuous F := by
    apply continuous_pi; intro j
    exact continuous_subtype_val.comp ((continuous_apply _).comp cu)
  let G (p : I × I) : closedBall (0 : Fin 2 → ℝ) 1 :=
    ⟨F p,
      (closed_cond _).mpr
        (fun j ↦ abs_le.mpr (((u p) (((indexing c).symm j).val)).property))⟩
  have bu : Bijective G := by
    constructor
    · intro p q e
      have h := congrArg (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ fill c y.val) e
      change fill c (F p) = fill c (F q) at h; rw [recoverAll, recoverAll] at h
      exact
        Prod.ext ((cv_bk _).symm.trans ((congrArg cv (congrFun h 0)).trans (cv_bk _)))
          ((cv_bk _).symm.trans ((congrArg cv (congrFun h 1)).trans (cv_bk _)))
    · intro v; let w := fill c v.val; let p : I × I := (cv (w 0), cv (w 1))
      have eq : u p = w := by
        funext j
        fin_cases j <;> apply Subtype.ext <;>
          first
          | change 2 * (((w 0).val + 1) / 2) - 1 = (w 0).val; ring
          | change 2 * (((w 1).val + 1) / 2) - 1 = (w 1).val; ring
      exact ⟨p, Subtype.ext ((congrArg (probe c) eq).trans (read_fill c v.property))⟩
  let e : (I × I) ≃ₜ closedBall (0 : Fin 2 → ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G bu) (cF.subtype_mk _)
  refine ⟨c, e, ?_⟩; intro p; change put f x c.val (fill c (F p)) = square f x p
  rw [recoverAll]; change cylinder f (x + clock (cv (bk p.1)), cv (bk p.2)) = _
  rw [cv_bk, cv_bk]; rfl

end CircleCylinder
