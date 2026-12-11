/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Turning

/-!
# Secant angles of honeycomb walks

Embed the honeycomb lattice in the plane (scaled by `√3`, vertex `v` at `ca v + cb v * ω` with
`ω = exp (iπ/3)`). The turn of a walk at a vertex is its exterior angle in units of `π / 3`.
For a self-avoiding walk, the angle subtended at a vertex by an edge not containing it is less
than `π / 2`, so the secant directions between walk vertices vary continuously over the
triangle of index pairs. Summing angle increments around elementary squares gives a discrete
version of Hopf's secant argument: the winding of a self-avoiding walk equals the rotation of
the secant from its first vertex plus the rotation of the secant to its last vertex. A closed
version computes the winding of a simple loop from the rotation of the secant at one vertex.

## References

* H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2
  (1935), 50–62.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

namespace Umlauf

/-- First Eisenstein coordinate of the embedding scaled by $\sqrt{3}$. -/
def ca (v : HoneycombVertex) : ℤ := 3 * v.x + if v.side then 1 else 0

/-- Second Eisenstein coordinate of the embedding scaled by $\sqrt{3}$. -/
def cb (v : HoneycombVertex) : ℤ := 3 * v.y + if v.side then 1 else 0

/-- The standard embedding scaled by $\sqrt{3}$: the point
$\mathrm{ca}(v) + \mathrm{cb}(v)\,\omega$, where $\omega = e^{i\pi/3}$. -/
noncomputable def pos (v : HoneycombVertex) : ℂ :=
  ⟨(ca v : ℝ) + (cb v : ℝ) / 2, (cb v : ℝ) * (Real.sqrt 3 / 2)⟩

/-- The vector from `u` to `v`. -/
noncomputable def dir (u v : HoneycombVertex) : ℂ := pos v - pos u

/-- The signed angle from the direction `z` to the direction `w`, in $(-\pi, \pi]$. -/
noncomputable def ang (z w : ℂ) : ℝ := Complex.arg (w / z)

theorem normSq_pos_sub (u v : HoneycombVertex) :
    Complex.normSq (pos u - pos v) =
      ((ca u - ca v : ℤ) : ℝ) ^ 2 + ((ca u - ca v : ℤ) : ℝ) * ((cb u - cb v : ℤ) : ℝ) +
        ((cb u - cb v : ℤ) : ℝ) ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Complex.normSq_apply, pos, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination (((cb u : ℝ) - cb v) ^ 2 / 4) * h3

theorem ca_sub_cb (v : HoneycombVertex) : ca v - cb v = 3 * (v.x - v.y) := by
  simp only [ca, cb]; ring

private theorem int_three_le {m n : ℤ} (hmn : 3 ∣ m - n) (h : m ≠ 0 ∨ n ≠ 0) :
    3 ≤ m ^ 2 + m * n + n ^ 2 := by
  obtain ⟨k, hk⟩ := hmn
  have hm : m = n + 3 * k := by linarith
  subst hm
  have hpos : 0 < n ^ 2 + 3 * n * k + 3 * k ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have : n ≠ 0 := by rcases h with h | h <;> simpa using h
      nlinarith [sq_pos_of_ne_zero this]
    · nlinarith [sq_nonneg (2 * n + 3 * k), sq_pos_of_ne_zero hk0]
  nlinarith

theorem three_le_normSq {u v : HoneycombVertex} (h : u ≠ v) :
    3 ≤ Complex.normSq (pos u - pos v) := by
  rw [normSq_pos_sub]
  have hdvd : 3 ∣ (ca u - ca v) - (cb u - cb v) :=
    ⟨(u.x - u.y) - (v.x - v.y), by linear_combination ca_sub_cb u - ca_sub_cb v⟩
  have hne : ca u - ca v ≠ 0 ∨ cb u - cb v ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    apply h
    rcases u with ⟨xu, yu, su⟩
    rcases v with ⟨xv, yv, sv⟩
    simp only [ca, cb] at hc
    cases su <;> cases sv <;> simp at hc <;> simp <;> omega
  have := int_three_le hdvd hne
  exact_mod_cast this

theorem normSq_adj {u v : HoneycombVertex} (h : Adjacent u v) :
    Complex.normSq (pos u - pos v) = 3 := by
  obtain ⟨d, rfl⟩ := h
  rw [normSq_pos_sub]
  rcases u with ⟨x, y, s⟩
  fin_cases d <;> cases s <;> simp [step, ca, cb] <;> norm_num <;> ring_nf

theorem dir_ne_zero {u v : HoneycombVertex} (h : u ≠ v) : dir u v ≠ 0 := by
  intro h0
  have := three_le_normSq (Ne.symm h)
  simp only [dir] at h0
  rw [h0, Complex.normSq_zero] at this
  norm_num at this

theorem dir_neg (u v : HoneycombVertex) : dir v u = -dir u v := by
  simp only [dir]; ring

theorem ang_neg_neg (z w : ℂ) : ang (-z) (-w) = ang z w := by
  simp only [ang, neg_div_neg_eq]

theorem ang_zero_left (w : ℂ) : ang 0 w = 0 := by simp [ang]

theorem ang_zero_right (z : ℂ) : ang z 0 = 0 := by simp [ang]

theorem re_mul_conj_pos {a b c : HoneycombVertex} (hbc : Adjacent b c) (hab : a ≠ b)
    (hac : a ≠ c) : 0 < (dir a c * (starRingEnd ℂ) (dir a b)).re := by
  have h1 := three_le_normSq (Ne.symm hab)
  have h2 := three_le_normSq (Ne.symm hac)
  have h3 := normSq_adj hbc.symm
  have key := Complex.normSq_sub (dir a c) (dir a b)
  have e : dir a c - dir a b = pos c - pos b := by simp only [dir]; ring
  rw [e] at key
  simp only [dir] at key ⊢
  linarith

theorem abs_ang_lt {z w : ℂ} (h : 0 < (w * (starRingEnd ℂ) z).re) :
    |ang z w| < Real.pi / 2 := by
  unfold ang
  rw [Complex.abs_arg_lt_pi_div_two_iff]
  left
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have e : (w * (starRingEnd ℂ) z).re = w.re * z.re + w.im * z.im := by
    simp [Complex.mul_re]
  rw [e] at h
  rw [Complex.div_re, ← add_div]
  exact div_pos h hn

theorem ang_add {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : |ang x y| < Real.pi / 2) (h2 : |ang y z| < Real.pi / 2) :
    ang x z = ang x y + ang y z := by
  unfold ang at *
  have e : z / x = (y / x) * (z / y) := by field_simp
  rw [e, Complex.arg_mul (div_ne_zero hy hx) (div_ne_zero hz hy)]
  rw [abs_lt] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The angle subtended at `a` by an edge `bc` not containing `a` has absolute value less than
$\pi/2$. -/
theorem small_base {a b c : HoneycombVertex} (hbc : Adjacent b c) (hab : a ≠ b) (hac : a ≠ c) :
    |ang (dir a b) (dir a c)| < Real.pi / 2 :=
  abs_ang_lt (re_mul_conj_pos hbc hab hac)

/-- The same angle, seen with the edge as the moving base. -/
theorem small_target {a b c : HoneycombVertex} (hbc : Adjacent b c) (hab : a ≠ b)
    (hac : a ≠ c) : |ang (dir b a) (dir c a)| < Real.pi / 2 := by
  rw [dir_neg a b, dir_neg a c, ang_neg_neg]
  exact small_base hbc hab hac

theorem adj_ne {u v : HoneycombVertex} (h : Adjacent u v) : u ≠ v := by
  obtain ⟨d, rfl⟩ := h
  rcases u with ⟨x, y, s⟩
  fin_cases d <;> cases s <;> simp [step]

/-- Zero holonomy of an elementary square of secants: bases $a \sim b$, targets $x \sim y$, each
base distinct from each target. -/
theorem square {a b x y : HoneycombVertex} (hab : Adjacent a b) (hxy : Adjacent x y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    ang (dir a x) (dir a y) + ang (dir a y) (dir b y) =
      ang (dir a x) (dir b x) + ang (dir b x) (dir b y) := by
  rw [← ang_add (dir_ne_zero hax) (dir_ne_zero hay) (dir_ne_zero hby)
      (small_base hxy hax hay) (small_target hab (Ne.symm hay) (Ne.symm hby)),
    ← ang_add (dir_ne_zero hax) (dir_ne_zero hbx) (dir_ne_zero hby)
      (small_target hab (Ne.symm hax) (Ne.symm hbx)) (small_base hxy hbx hby)]

/-- The turn at `b` splits along the chord `ac`. -/
theorem triangle {a b c : HoneycombVertex} (hab : Adjacent a b) (hbc : Adjacent b c)
    (hac : a ≠ c) :
    ang (dir a b) (dir a c) + ang (dir a c) (dir b c) = ang (dir a b) (dir b c) :=
  (ang_add (dir_ne_zero (adj_ne hab)) (dir_ne_zero hac) (dir_ne_zero (adj_ne hbc))
    (small_base hbc (adj_ne hab) hac)
    (small_target hab (Ne.symm hac) (Ne.symm (adj_ne hbc)))).symm

theorem ang_mul {z ζ : ℂ} (hz : z ≠ 0) : ang z (z * ζ) = Complex.arg ζ := by
  simp only [ang, mul_div_cancel_left₀ _ hz]

theorem arg_zeta_pos : Complex.arg ⟨1 / 2, Real.sqrt 3 / 2⟩ = Real.pi / 3 := by
  have h : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) =
      Complex.cos ↑(Real.pi / 3) + Complex.sin ↑(Real.pi / 3) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [h, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

theorem arg_zeta_neg : Complex.arg ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ = -(Real.pi / 3) := by
  have h : (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) =
      Complex.cos ↑(-(Real.pi / 3)) + Complex.sin ↑(-(Real.pi / 3)) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [h, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

theorem dirTo_step (v : HoneycombVertex) (i : Fin 3) : dirTo v (step v i) = some i := by
  have h1 : ∀ z : ℤ, ¬ (z = z - 1) := fun z => by omega
  rcases v with ⟨x, y, s⟩
  fin_cases i <;> cases s <;> simp [dirTo, step, List.finRange, List.find?, h1]

theorem dir_rot_pos (v : HoneycombVertex) (i : Fin 3) :
    dir v (step v (i + 2)) = dir (step v i) v * ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases v with ⟨x, y, s⟩
  fin_cases i <;> cases s <;> apply Complex.ext <;>
    simp [dir, pos, ca, cb, step, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

theorem dir_rot_neg (v : HoneycombVertex) (i : Fin 3) :
    dir v (step v (i + 1)) = dir (step v i) v * ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases v with ⟨x, y, s⟩
  fin_cases i <;> cases s <;> apply Complex.ext <;>
    simp [dir, pos, ca, cb, step, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

theorem ang_turn_step (v : HoneycombVertex) {i j : Fin 3} (hij : i ≠ j) :
    ang (dir (step v i) v) (dir v (step v j)) =
      (turn (step v i) v (step v j) : ℝ) * (Real.pi / 3) := by
  have hne : dir (step v i) v ≠ 0 := dir_ne_zero (adj_ne ⟨i, rfl⟩).symm
  have hj : j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hj with rfl | rfl
  · have h12 : ¬ (i + 1 = i + 2) := by fin_cases i <;> decide
    rw [dir_rot_neg, ang_mul hne, arg_zeta_neg]
    simp [turn, dirTo_step, h12]
  · rw [dir_rot_pos, ang_mul hne, arg_zeta_pos]
    simp [turn, dirTo_step]

/-- The turn of a walk at `v` is its exterior angle at `v`, in units of $\pi/3$. -/
theorem ang_turn {u v w : HoneycombVertex} (hu : Adjacent u v) (hw : Adjacent v w)
    (huw : u ≠ w) : ang (dir u v) (dir v w) = (turn u v w : ℝ) * (Real.pi / 3) := by
  obtain ⟨i, rfl⟩ := hu.symm
  obtain ⟨j, rfl⟩ := hw
  have hij : i ≠ j := by rintro rfl; exact huw rfl
  exact ang_turn_step v hij

/-- Sum of `f` over the consecutive pairs of a list. -/
def chainSum (f : HoneycombVertex → HoneycombVertex → ℝ) : List HoneycombVertex → ℝ
  | a :: b :: l => f a b + chainSum f (b :: l)
  | _ => 0

@[simp] theorem chainSum_nil (f : HoneycombVertex → HoneycombVertex → ℝ) :
    chainSum f [] = 0 := rfl

@[simp] theorem chainSum_single (f : HoneycombVertex → HoneycombVertex → ℝ) (a) :
    chainSum f [a] = 0 := rfl

@[simp] theorem chainSum_cons_cons (f : HoneycombVertex → HoneycombVertex → ℝ) (a b l) :
    chainSum f (a :: b :: l) = f a b + chainSum f (b :: l) := rfl

/-- The total rotation of the secant from `o` along a list of vertices. -/
noncomputable def sweepFrom (o : HoneycombVertex) : List HoneycombVertex → ℝ :=
  chainSum fun x y ↦ ang (dir o x) (dir o y)

/-- The total rotation of the secant to `o` along a list of vertices. -/
noncomputable def sweepTo (o : HoneycombVertex) : List HoneycombVertex → ℝ :=
  chainSum fun x y ↦ ang (dir x o) (dir y o)

theorem dir_self (u : HoneycombVertex) : dir u u = 0 := sub_self _

/-- Moving the base of the secant along an edge $a \sim b$: telescoping over elementary
squares. -/
theorem sweepFrom_sub {a b : HoneycombVertex} (hab : Adjacent a b) :
    ∀ (x : HoneycombVertex) (l : List HoneycombVertex), (x :: l).IsChain Adjacent →
      (∀ y ∈ x :: l, y ≠ a ∧ y ≠ b) →
      sweepFrom a (x :: l) - sweepFrom b (x :: l) =
        ang (dir a x) (dir b x) - ang (dir a ((x :: l).getLast (List.cons_ne_nil _ _)))
          (dir b ((x :: l).getLast (List.cons_ne_nil _ _)))
  | x, [], _, _ => by simp [sweepFrom]
  | x, y :: l, hc, hm => by
    have hxy : Adjacent x y := List.IsChain.rel hc
    have ih := sweepFrom_sub hab y l hc.tail fun z hz ↦ hm z (List.mem_cons_of_mem _ hz)
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    have hsq := square hab hxy (Ne.symm hx.1) (Ne.symm hy.1) (Ne.symm hx.2) (Ne.symm hy.2)
    simp only [sweepFrom, chainSum_cons_cons] at ih ⊢
    rw [List.getLast_cons_cons]
    linarith

/-- Moving the target of the secant along an edge $p \sim q$. -/
theorem sweepTo_sub {p q : HoneycombVertex} (hpq : Adjacent p q) :
    ∀ (x : HoneycombVertex) (l : List HoneycombVertex), (x :: l).IsChain Adjacent →
      (∀ y ∈ x :: l, y ≠ p ∧ y ≠ q) →
      sweepTo p (x :: l) - sweepTo q (x :: l) =
        ang (dir x p) (dir x q) - ang (dir ((x :: l).getLast (List.cons_ne_nil _ _)) p)
          (dir ((x :: l).getLast (List.cons_ne_nil _ _)) q)
  | x, [], _, _ => by simp [sweepTo]
  | x, y :: l, hc, hm => by
    have hxy : Adjacent x y := List.IsChain.rel hc
    have ih := sweepTo_sub hpq y l hc.tail fun z hz ↦ hm z (List.mem_cons_of_mem _ hz)
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    have hsq := square hxy hpq hx.1 hx.2 hy.1 hy.2
    simp only [sweepTo, chainSum_cons_cons] at ih ⊢
    rw [List.getLast_cons_cons]
    linarith

theorem winding_cons_cons_cons (a b c : HoneycombVertex) (l : List HoneycombVertex) :
    winding (a :: b :: c :: l) = turn a b c + winding (b :: c :: l) := rfl

/-- **Discrete Hopf identity for open arcs.** The winding of a self-avoiding walk is the
rotation of the secant from its first vertex plus the rotation of the secant to its last. -/
theorem hopf_open : ∀ (a : HoneycombVertex) (l : List HoneycombVertex), IsSAWList (a :: l) →
    (winding (a :: l) : ℝ) * (Real.pi / 3) =
      sweepFrom a (a :: l) + sweepTo ((a :: l).getLast (List.cons_ne_nil _ _)) (a :: l)
  | a, [], _ => by simp [winding, sweepFrom, sweepTo]
  | a, [b], _ => by
    simp [winding, sweepFrom, sweepTo, dir_self, ang_zero_left, ang_zero_right]
  | a, b :: c :: l, ⟨hnd, hc⟩ => by
    have ih := hopf_open b (c :: l) ⟨hnd.of_cons, hc.tail⟩
    have hab : Adjacent a b := List.IsChain.rel hc
    have hbc : Adjacent b c := List.IsChain.rel hc.tail
    have ha : a ∉ b :: c :: l := (List.nodup_cons.mp hnd).1
    have hb : b ∉ c :: l := (List.nodup_cons.mp hnd.of_cons).1
    have hac : a ≠ c := fun h ↦ ha (by simp [h])
    have htel := sweepFrom_sub hab c l hc.tail.tail fun y hy ↦
      ⟨fun h ↦ ha (by rw [← h]; exact List.mem_cons_of_mem _ hy),
        fun h ↦ hb (by rw [← h]; exact hy)⟩
    have htri := triangle hab hbc hac
    have hturn := ang_turn hab hbc hac
    rw [List.getLast_cons_cons] at ih
    rw [List.getLast_cons_cons, List.getLast_cons_cons]
    simp only [sweepFrom, sweepTo, chainSum_cons_cons, dir_self, ang_zero_left] at ih htel ⊢
    rw [winding_cons_cons_cons]
    push_cast
    linarith

theorem chainSum_append_pair (f : HoneycombVertex → HoneycombVertex → ℝ) :
    ∀ (l : List HoneycombVertex) (y z : HoneycombVertex),
      chainSum f (l ++ [y, z]) = chainSum f (l ++ [y]) + f y z
  | [], y, z => by simp
  | [a], y, z => by simp
  | a :: b :: l, y, z => by
    have ih := chainSum_append_pair f (b :: l) y z
    simp only [List.cons_append] at ih ⊢
    rw [chainSum_cons_cons, chainSum_cons_cons, ih]; ring

theorem winding_append_triple :
    ∀ (l : List HoneycombVertex) (x y z : HoneycombVertex),
      winding (l ++ [x, y, z]) = winding (l ++ [x, y]) + turn x y z
  | [], x, y, z => by simp [winding]
  | [a], x, y, z => by simp [winding]
  | a :: b :: l, x, y, z => by
    have ih := winding_append_triple (b :: l) x y z
    simp only [List.cons_append] at ih ⊢
    cases l with
    | nil => simp [winding] at ih ⊢; linarith
    | cons c l =>
      simp only [List.cons_append] at ih ⊢
      rw [winding_cons_cons_cons, winding_cons_cons_cons, ih]; ring

theorem ang_dir_to (u v w : HoneycombVertex) :
    ang (dir u w) (dir v w) = ang (dir w u) (dir w v) := by
  rw [dir_neg w u, dir_neg w v, ang_neg_neg]

theorem sweepTo_eq_sweepFrom (o : HoneycombVertex) (l : List HoneycombVertex) :
    sweepTo o l = sweepFrom o l := by
  unfold sweepTo sweepFrom
  congr 1
  funext x y
  exact ang_dir_to x y o

theorem side_ne_of_adj {u v : HoneycombVertex} (h : Adjacent u v) : u.side ≠ v.side := by
  obtain ⟨d, rfl⟩ := h
  rcases u with ⟨x, y, s⟩
  fin_cases d <;> cases s <;> simp [step]

/-- **Discrete Hopf identity for simple loops.** The winding of a simple loop through `v` is
twice the rotation of the secant from `v` plus twice the exterior angle at `v`. -/
theorem hopf_closed {v c₁ y z : HoneycombVertex} {l : List HoneycombVertex}
    (h : IsSAWList (v :: c₁ :: (l ++ [y, z]))) (hzv : Adjacent z v) :
    (cycleWinding (v :: c₁ :: (l ++ [y, z])) : ℝ) * (Real.pi / 3) =
      2 * sweepFrom v (v :: c₁ :: (l ++ [y, z])) + 2 * ((turn z v c₁ : ℝ) * (Real.pi / 3)) := by
  obtain ⟨hnd, hc⟩ := h
  have hopen := hopf_open v (c₁ :: (l ++ [y, z])) ⟨hnd, hc⟩
  have hlast : (v :: c₁ :: (l ++ [y, z])).getLast (List.cons_ne_nil _ _) = z := by
    simp
  rw [hlast] at hopen
  -- the shape of the loop
  have hvc : Adjacent v c₁ := List.IsChain.rel hc
  have hc' : (c₁ :: l ++ [y, z]).IsChain Adjacent := hc.tail
  have hyz : Adjacent y z := by
    have := List.IsChain.right_of_append (l₁ := c₁ :: l) (l₂ := [y, z])
      (by simpa using hc')
    exact List.IsChain.rel this
  have hcy : (c₁ :: (l ++ [y])).IsChain Adjacent := by
    have : ((c₁ :: l ++ [y]) ++ [z]).IsChain Adjacent := by simpa using hc'
    simpa using List.IsChain.left_of_append this
  -- distinctness
  have h0 := List.nodup_cons.mp hnd
  have h1 := List.nodup_cons.mp h0.2
  obtain ⟨hv1, hvl, hvy, hvz⟩ : v ≠ c₁ ∧ v ∉ l ∧ v ≠ y ∧ v ≠ z := by simpa [not_or] using h0.1
  obtain ⟨-, -, hc1z⟩ : c₁ ∉ l ∧ c₁ ≠ y ∧ c₁ ≠ z := by simpa [not_or] using h1.1
  have hzly : z ∉ l ++ [y] := by
    have h2 : ((l ++ [y]) ++ [z]).Nodup := by simpa using h1.2
    rw [List.nodup_append] at h2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
    exact fun hz ↦ h2.2.2 z (by simpa using hz) z rfl rfl
  have hmem : ∀ w ∈ c₁ :: (l ++ [y]), w ≠ z ∧ w ≠ v := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases List.mem_cons.mp hw with h | h
      · exact hc1z h.symm
      · exact hzly h
    · rintro rfl
      exact h0.1 (by simp at hw ⊢; tauto)
  have hyz' : y ≠ z := fun h ↦ hzly (by simp [h])
  -- telescoping the target from `z` to `v` along `c₁, …, y`
  have htel := sweepTo_sub hzv c₁ (l ++ [y]) hcy hmem
  have hgl : (c₁ :: (l ++ [y])).getLast (List.cons_ne_nil _ _) = y := by simp
  rw [hgl, sweepTo_eq_sweepFrom v] at htel
  have hsplitTo : sweepTo z (v :: c₁ :: (l ++ [y, z])) =
      ang (dir v z) (dir c₁ z) + sweepTo z (c₁ :: (l ++ [y])) := by
    have e := chainSum_append_pair (fun x y ↦ ang (dir x z) (dir y z)) (c₁ :: l) y z
    simp only [List.cons_append, dir_self, ang_zero_right, add_zero] at e
    simp only [sweepTo, chainSum_cons_cons, e]
  have hsplitFrom : sweepFrom v (v :: c₁ :: (l ++ [y, z])) =
      sweepFrom v (c₁ :: (l ++ [y])) + ang (dir v y) (dir v z) := by
    have e := chainSum_append_pair (fun x y ↦ ang (dir v x) (dir v y)) (c₁ :: l) y z
    simp only [List.cons_append] at e
    simp only [sweepFrom, chainSum_cons_cons, e, dir_self, ang_zero_left, zero_add]
  -- the corner at `z`
  have htz := triangle hyz hzv hvy.symm
  have hturnz := ang_turn hyz hzv hvy.symm
  rw [ang_dir_to y z v] at htz
  -- the corner at `v`
  have hcorner : ang (dir v z) (dir c₁ z) + ang (dir c₁ z) (dir c₁ v) =
      (turn z v c₁ : ℝ) * (Real.pi / 3) := by
    rw [← ang_add (dir_ne_zero hvz) (dir_ne_zero hc1z) (dir_ne_zero (Ne.symm hv1))
      (small_target hvc (Ne.symm hvz) (Ne.symm hc1z)) (small_base hzv hc1z (Ne.symm hv1)),
      dir_neg z v, dir_neg v c₁, ang_neg_neg]
    exact ang_turn hzv hvc (Ne.symm hc1z)
  -- the winding of the loop
  have hcw : cycleWinding (v :: c₁ :: (l ++ [y, z])) =
      turn z v c₁ + winding (v :: c₁ :: (l ++ [y, z])) + turn y z v := by
    have hg : (v :: c₁ :: (l ++ [y, z])).getLast? = some z := by
      rw [List.getLast?_eq_some_iff]
      exact ⟨v :: c₁ :: (l ++ [y]), by simp⟩
    have e := winding_append_triple (v :: c₁ :: l) y z v
    simp only [List.cons_append] at e
    have e2 : (v :: c₁ :: (l ++ [y, z])) ++ [v] = v :: c₁ :: (l ++ [y, z, v]) := by simp
    unfold cycleWinding
    rw [hg, List.head?_cons]
    dsimp only
    rw [e2]
    change turn z v c₁ + winding (v :: c₁ :: (l ++ [y, z, v])) = _
    rw [e]; ring
  rw [hcw]
  push_cast
  linarith

theorem ang_eq_sub_arg {z w n : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (hsmall : |ang z w| < Real.pi / 2) (hzn : |Complex.arg (z / n)| ≤ Real.pi / 2) :
    ang z w = Complex.arg (w / n) - Complex.arg (z / n) := by
  unfold ang at *
  have e : w / n = z / n * (w / z) := by field_simp
  rw [e, Complex.arg_mul (div_ne_zero hz hn) (div_ne_zero hw hz)]
  · ring
  · rw [abs_lt] at hsmall
    rw [abs_le] at hzn
    exact ⟨by linarith, by linarith⟩

/-- Telescoping the secant from `o` when every secant lies in the closed half-plane of `n`. -/
theorem sweepFrom_halfplane (o : HoneycombVertex) {n : ℂ} (hn : n ≠ 0) :
    ∀ (x : HoneycombVertex) (l : List HoneycombVertex), (x :: l).IsChain Adjacent →
      (∀ y ∈ x :: l, y ≠ o ∧ |Complex.arg (dir o y / n)| ≤ Real.pi / 2) →
      sweepFrom o (x :: l) =
        Complex.arg (dir o ((x :: l).getLast (List.cons_ne_nil _ _)) / n) -
          Complex.arg (dir o x / n)
  | x, [], _, _ => by simp [sweepFrom]
  | x, y :: l, hc, hm => by
    have hxy : Adjacent x y := List.IsChain.rel hc
    have ih := sweepFrom_halfplane o hn y l hc.tail fun z hz ↦ hm z (List.mem_cons_of_mem _ hz)
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    have h := ang_eq_sub_arg (dir_ne_zero (Ne.symm hx.1)) (dir_ne_zero (Ne.symm hy.1)) hn
      (small_base hxy (Ne.symm hx.1) (Ne.symm hy.1)) hx.2
    simp only [sweepFrom, chainSum_cons_cons] at ih ⊢
    rw [List.getLast_cons_cons, h, ih]
    ring

/-- Telescoping the secant to `o` when every secant lies in the closed half-plane of `n`. -/
theorem sweepTo_halfplane (o : HoneycombVertex) {n : ℂ} (hn : n ≠ 0) :
    ∀ (x : HoneycombVertex) (l : List HoneycombVertex), (x :: l).IsChain Adjacent →
      (∀ y ∈ x :: l, y ≠ o ∧ |Complex.arg (dir y o / n)| ≤ Real.pi / 2) →
      sweepTo o (x :: l) =
        Complex.arg (dir ((x :: l).getLast (List.cons_ne_nil _ _)) o / n) -
          Complex.arg (dir x o / n)
  | x, [], _, _ => by simp [sweepTo]
  | x, y :: l, hc, hm => by
    have hxy : Adjacent x y := List.IsChain.rel hc
    have ih := sweepTo_halfplane o hn y l hc.tail fun z hz ↦ hm z (List.mem_cons_of_mem _ hz)
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    have h := ang_eq_sub_arg (dir_ne_zero hx.1) (dir_ne_zero hy.1) hn
      (small_target hxy (Ne.symm hx.1) (Ne.symm hy.1)) hx.2
    simp only [sweepTo, chainSum_cons_cons] at ih ⊢
    rw [List.getLast_cons_cons, h, ih]
    ring

theorem chainSum_append_single (f : HoneycombVertex → HoneycombVertex → ℝ) :
    ∀ (l : List HoneycombVertex) (x : HoneycombVertex) (h : l ≠ []),
      chainSum f (l ++ [x]) = chainSum f l + f (l.getLast h) x
  | [], _, h => absurd rfl h
  | [a], x, _ => by simp
  | a :: b :: l, x, _ => by
    have ih := chainSum_append_single f (b :: l) x (List.cons_ne_nil _ _)
    simp only [List.cons_append] at ih ⊢
    rw [chainSum_cons_cons, chainSum_cons_cons, ih, List.getLast_cons_cons]
    ring

theorem abs_arg_div_le {z n : ℂ} (h : 0 ≤ (z * (starRingEnd ℂ) n).re) :
    |Complex.arg (z / n)| ≤ Real.pi / 2 := by
  rw [Complex.abs_arg_le_pi_div_two_iff, Complex.div_re, ← add_div]
  have e : (z * (starRingEnd ℂ) n).re = z.re * n.re + z.im * n.im := by simp [Complex.mul_re]
  rw [e] at h
  exact div_nonneg h (Complex.normSq_nonneg n)

/-- **Winding of a walk between two boundary points.** For a self-avoiding walk `below, l, e`
whose secants from `below` lie in the closed half-plane of `n₁` and whose secants to `e` lie in
the closed half-plane of `n₂`, the winding is read off from four secant directions. -/
theorem hopf_exit {l : List HoneycombVertex} {e : HoneycombVertex} (hl : l ≠ [])
    (hsaw : IsSAWList (below :: (l ++ [e]))) {n₁ n₂ : ℂ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (h₁ : ∀ y ∈ l ++ [e], |Complex.arg (dir below y / n₁)| ≤ Real.pi / 2)
    (h₂ : ∀ y ∈ below :: l, |Complex.arg (dir y e / n₂)| ≤ Real.pi / 2) :
    (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) =
      Complex.arg (dir below e / n₁) - Complex.arg (dir below (l.head hl) / n₁) +
        (Complex.arg (dir (l.getLast hl) e / n₂) - Complex.arg (dir below e / n₂)) := by
  obtain ⟨hnd, hc⟩ := hsaw
  have hopen := hopf_open below (l ++ [e]) ⟨hnd, hc⟩
  have hlast : (below :: (l ++ [e])).getLast (List.cons_ne_nil _ _) = e := by simp
  rw [hlast] at hopen
  obtain ⟨x, rest, hxr⟩ := List.exists_cons_of_ne_nil hl
  have hbel : below ∉ l ++ [e] := (List.nodup_cons.mp hnd).1
  have he : e ∉ below :: l := by
    have h2 : ((below :: l) ++ [e]).Nodup := by simpa using hnd
    rw [List.nodup_append] at h2
    simp only [List.nodup_cons, List.mem_cons] at h2
    intro hm
    exact h2.2.2 e (List.mem_cons.mp hm) e (by simp) rfl
  -- the secant from `below`
  have hfrom : sweepFrom below (below :: (l ++ [e])) =
      Complex.arg (dir below e / n₁) - Complex.arg (dir below (l.head hl) / n₁) := by
    have hc1 : (l ++ [e]).IsChain Adjacent := hc.tail
    subst hxr
    have t := sweepFrom_halfplane below hn₁ x (rest ++ [e]) (by simpa using hc1)
      (fun y hy ↦ ⟨fun h ↦ hbel (h ▸ (by simpa using hy)), h₁ y (by simpa using hy)⟩)
    have hge : (x :: (rest ++ [e])).getLast (List.cons_ne_nil _ _) = e := by simp
    rw [hge] at t
    simp only [sweepFrom, List.cons_append, chainSum_cons_cons, dir_self, ang_zero_left,
      zero_add] at t ⊢
    rw [t]
    simp
  -- the secant to `e`
  have hto : sweepTo e (below :: (l ++ [e])) =
      Complex.arg (dir (l.getLast hl) e / n₂) - Complex.arg (dir below e / n₂) := by
    have hc2 : (below :: l).IsChain Adjacent := by
      have : ((below :: l) ++ [e]).IsChain Adjacent := by simpa using hc
      exact List.IsChain.left_of_append this
    have t := sweepTo_halfplane e hn₂ below l hc2
      (fun y hy ↦ ⟨fun h ↦ he (h ▸ hy), h₂ y hy⟩)
    have a := chainSum_append_single (fun x y ↦ ang (dir x e) (dir y e)) (below :: l) e
      (List.cons_ne_nil _ _)
    simp only [dir_self, ang_zero_right, add_zero] at a
    have hgl : (below :: l).getLast (List.cons_ne_nil _ _) = l.getLast hl :=
      List.getLast_cons hl
    rw [hgl] at t
    unfold sweepTo
    rw [show below :: (l ++ [e]) = below :: l ++ [e] from rfl, a]
    exact t
  rw [hopen, hfrom, hto]

theorem chainSum_append_cons (f : HoneycombVertex → HoneycombVertex → ℝ) :
    ∀ (l : List HoneycombVertex) (a : HoneycombVertex) (m : List HoneycombVertex),
      chainSum f (l ++ a :: m) = chainSum f (l ++ [a]) + chainSum f (a :: m)
  | [], a, m => by simp
  | [b], a, m => by simp
  | b :: c :: l, a, m => by
    have ih := chainSum_append_cons f (c :: l) a m
    simp only [List.cons_append] at ih ⊢
    rw [chainSum_cons_cons, chainSum_cons_cons, ih]; ring

theorem winding_append_cons_cons :
    ∀ (l : List HoneycombVertex) (a b : HoneycombVertex) (m : List HoneycombVertex),
      winding (l ++ a :: b :: m) = winding (l ++ [a, b]) + winding (a :: b :: m)
  | [], a, b, m => by simp [winding]
  | [c], a, b, m => by
    cases m with
    | nil => simp [winding]
    | cons d m => simp [winding_cons_cons_cons, winding]
  | c :: d :: l, a, b, m => by
    have ih := winding_append_cons_cons (d :: l) a b m
    simp only [List.cons_append] at ih ⊢
    cases l with
    | nil =>
      simp only [List.nil_append] at ih ⊢
      simp [winding]
      ring
    | cons e l =>
      simp only [List.cons_append] at ih ⊢
      rw [winding_cons_cons_cons, winding_cons_cons_cons, ih]; ring

/-- At a vertex with three distinct neighbors `a`, `b`, `c`, the turns from `a` toward `b`
and toward `c` are opposite, and so are the turns into `b` from `a` and from `c`. -/
theorem turn_three {v a b c : HoneycombVertex} (ha : Adjacent v a) (hb : Adjacent v b)
    (hc : Adjacent v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    turn a v c = -turn a v b ∧ turn c v b = -turn a v b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  have hij : i ≠ j := fun h ↦ hab (h ▸ rfl)
  have hik : i ≠ k := fun h ↦ hac (h ▸ rfl)
  have hjk : j ≠ k := fun h ↦ hbc (h ▸ rfl)
  simp only [turn, dirTo_step]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem dir_re (u v : HoneycombVertex) :
    (dir u v).re = ((ca v - ca u : ℤ) : ℝ) + ((cb v - cb u : ℤ) : ℝ) / 2 := by
  simp only [dir, pos, Complex.sub_re]; push_cast; ring

theorem dir_im (u v : HoneycombVertex) :
    (dir u v).im = ((cb v - cb u : ℤ) : ℝ) * (Real.sqrt 3 / 2) := by
  simp only [dir, pos, Complex.sub_im]; push_cast; ring

theorem re_mul_conj_I (z : ℂ) : (z * (starRingEnd ℂ) Complex.I).re = z.im := by
  simp [Complex.mul_re]

theorem cb_nonneg {u : HoneycombVertex} (h : 0 ≤ u.y) : 0 ≤ cb u := by
  simp only [cb]; split_ifs <;> omega

theorem cb_below : cb below = -2 := by simp [cb, below]

theorem ne_below_of_y {u : HoneycombVertex} (h : 0 ≤ u.y) : u ≠ below := by
  rintro rfl; simp [below] at h

/-- The secant from `below` to a walk in the upper half-plane telescopes. -/
theorem sweepFrom_below {a : HoneycombVertex} {m : List HoneycombVertex}
    (hc : (a :: m).IsChain Adjacent) (hy : ∀ u ∈ a :: m, 0 ≤ u.y) :
    sweepFrom below (below :: a :: m) =
      Complex.arg (dir below ((a :: m).getLast (List.cons_ne_nil _ _)) / Complex.I) -
        Complex.arg (dir below a / Complex.I) := by
  have t := sweepFrom_halfplane below Complex.I_ne_zero a m hc fun u hu ↦
    ⟨ne_below_of_y (hy u hu), abs_arg_div_le (by
      rw [re_mul_conj_I, dir_im, cb_below]
      have := cb_nonneg (hy u hu)
      have h3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
      apply mul_nonneg _ h3
      exact_mod_cast (show (0 : ℤ) ≤ cb u - -2 by omega))⟩
  simp only [sweepFrom, chainSum_cons_cons, dir_self, ang_zero_left, zero_add] at t ⊢
  exact t

theorem isChain_append_pair :
    ∀ (l : List HoneycombVertex) (v z : HoneycombVertex), (l ++ [v]).IsChain Adjacent →
      Adjacent v z → (l ++ [v, z]).IsChain Adjacent
  | [], v, z, _, h => by simpa using h
  | [a], v, z, h1, h => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨h1.1, h, List.isChain_singleton z⟩
  | a :: b :: l, v, z, h1, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨h1.1, by simpa using isChain_append_pair (b :: l) v z (by simpa using h1.2) h⟩

/-- **Winding of a loop closed by a walk from `below`.** If `below`, then the vertices of `pre`,
then $v, w_1, \ldots, z$ form a self-avoiding walk in the upper half-plane (after `below`) and
$z \sim v$, the loop $v, w_1, \ldots, z$ winds $-6$ times the turn of the walk at $v$. -/
theorem loop_core {pre l : List HoneycombVertex} {v w₁ y z : HoneycombVertex}
    (hsaw : IsSAWList (below :: (pre ++ v :: w₁ :: (l ++ [y, z]))))
    (hy : ∀ u ∈ pre ++ v :: w₁ :: (l ++ [y, z]), 0 ≤ u.y) (hzv : Adjacent z v) :
    cycleWinding (v :: w₁ :: (l ++ [y, z])) =
      -6 * turn ((below :: pre).getLast (List.cons_ne_nil _ _)) v w₁ := by
  set C := v :: w₁ :: (l ++ [y, z]) with hC
  set P := below :: pre with hP
  obtain ⟨hnd, hc⟩ := hsaw
  have hnd' : (P ++ C).Nodup := hnd
  have hc' : (P ++ C).IsChain Adjacent := hc
  obtain ⟨hndP, hndC, hdisj⟩ := List.nodup_append.mp hnd'
  have hcC : C.IsChain Adjacent := List.IsChain.right_of_append hc'
  have hcPv : (P ++ [v]).IsChain Adjacent := by
    have e : P ++ C = (P ++ [v]) ++ (w₁ :: (l ++ [y, z])) := by simp [hC]
    rw [e] at hc'
    exact List.IsChain.left_of_append hc'
  set p := P.getLast (List.cons_ne_nil _ _) with hp
  have hPdl : P.dropLast ++ [p] = P := List.dropLast_append_getLast (List.cons_ne_nil _ _)
  have hpmem : p ∈ P := List.getLast_mem _
  have hvC : v ∈ C := by simp [hC]
  have hwC : w₁ ∈ C := by simp [hC]
  have hzC : z ∈ C := by simp [hC]
  have hvz : v ≠ z := by
    have := (List.nodup_cons.mp hndC).1
    intro h; exact this (by simp [h])
  have hwz : w₁ ≠ z := by
    have := (List.nodup_cons.mp (List.nodup_cons.mp hndC).2).1
    intro h; exact this (by simp [h])
  have hpv : Adjacent p v := by
    have e : P ++ [v] = P.dropLast ++ [p, v] := by rw [← hPdl]; simp
    rw [e] at hcPv
    exact List.IsChain.rel (List.IsChain.right_of_append hcPv)
  -- the shortcut walk `below, pre, v, z`
  have hsaw' : IsSAWList (P ++ [v, z]) := by
    refine ⟨List.nodup_append.mpr ⟨hndP, by simp [hvz], ?_⟩,
      isChain_append_pair P v z hcPv hzv.symm⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hdisj a ha b hvC
    · exact hdisj a ha b hzC
  -- open Hopf identities
  have h1 := hopf_open below (pre ++ C) ⟨hnd, hc⟩
  have h2 := hopf_open below (pre ++ [v, z]) hsaw'
  have h3 := hopf_open v (w₁ :: (l ++ [y, z])) ⟨hndC, hcC⟩
  have hl1 : (below :: (pre ++ C)).getLast (List.cons_ne_nil _ _) = z := by simp [hC]
  have hl2 : (below :: (pre ++ [v, z])).getLast (List.cons_ne_nil _ _) = z := by simp
  have hl3 : (v :: w₁ :: (l ++ [y, z])).getLast (List.cons_ne_nil _ _) = z := by simp
  rw [hl1] at h1
  rw [hl2] at h2
  rw [hl3] at h3
  -- the secants from `below` agree
  have hy2 : ∀ u ∈ pre ++ [v, z], 0 ≤ u.y := by
    intro u hu
    apply hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr hvC
    · exact Or.inr hzC
  have hc1 : (pre ++ C).IsChain Adjacent := (List.isChain_cons.mp hc).2
  have hc2 : (pre ++ [v, z]).IsChain Adjacent := (List.isChain_cons.mp hsaw'.2).2
  have hsf : sweepFrom below (below :: (pre ++ C)) =
      sweepFrom below (below :: (pre ++ [v, z])) := by
    cases pre with
    | nil =>
      simp only [List.nil_append, hC] at hc1 hc2 hy hy2 ⊢
      rw [sweepFrom_below hc1 hy, sweepFrom_below hc2 hy2]
      simp
    | cons q pre =>
      simp only [List.cons_append, hC] at hc1 hc2 hy hy2 ⊢
      rw [sweepFrom_below hc1 hy, sweepFrom_below hc2 hy2]
      simp
  -- the secants to `z` split at `v`
  have hst1 : sweepTo z (P ++ C) = sweepTo z (P ++ [v]) + sweepTo z C :=
    chainSum_append_cons _ _ _ _
  have hst2 : sweepTo z (P ++ [v, z]) = sweepTo z (P ++ [v]) := by
    have := chainSum_append_cons (fun x y ↦ ang (dir x z) (dir y z)) P v [z]
    simp only [chainSum_cons_cons, chainSum_single, dir_self, ang_zero_right, add_zero] at this
    exact this
  -- the windings split at `v`
  have hw1 : winding (P ++ C) = winding (P ++ [v]) + turn p v w₁ + winding C := by
    have a := winding_append_cons_cons P v w₁ (l ++ [y, z])
    have b := winding_append_triple P.dropLast p v w₁
    rw [show P.dropLast ++ [p, v, w₁] = (P.dropLast ++ [p]) ++ [v, w₁] by simp,
      show P.dropLast ++ [p, v] = (P.dropLast ++ [p]) ++ [v] by simp, hPdl] at b
    rw [a, b]
  have hw2 : winding (P ++ [v, z]) = winding (P ++ [v]) + turn p v z := by
    have b := winding_append_triple P.dropLast p v z
    rw [show P.dropLast ++ [p, v, z] = (P.dropLast ++ [p]) ++ [v, z] by simp,
      show P.dropLast ++ [p, v] = (P.dropLast ++ [p]) ++ [v] by simp, hPdl] at b
    exact b
  -- the closed identity and the three labels at `v`
  have hcl := hopf_closed ⟨hndC, hcC⟩ hzv
  have hp1 : p ≠ w₁ := hdisj p hpmem w₁ hwC
  have hp2 : p ≠ z := hdisj p hpmem z hzC
  obtain ⟨ht1, ht2⟩ := turn_three hpv.symm (List.IsChain.rel hcC) hzv.symm hp1 hp2 hwz
  have h1' : (winding (P ++ C) : ℝ) * (Real.pi / 3) =
      sweepFrom below (below :: (pre ++ C)) + sweepTo z (P ++ C) := h1
  have h2' : (winding (P ++ [v, z]) : ℝ) * (Real.pi / 3) =
      sweepFrom below (below :: (pre ++ [v, z])) + sweepTo z (P ++ [v, z]) := h2
  rw [hw1, hst1] at h1'
  rw [hw2, hst2, ← hsf, ht1] at h2'
  rw [ht2] at hcl
  have key : (cycleWinding C : ℝ) * (Real.pi / 3) =
      ((-6 * turn p v w₁ : ℤ) : ℝ) * (Real.pi / 3) := by
    push_cast at h1' h2' h3 hcl ⊢
    linear_combination hcl - 2 * h3 + 2 * h1' - 2 * h2'
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hpi key

theorem arg_div_eq_add_of_halfplanes {D n m : ℂ} (hD : D ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0)
    (h1 : |Complex.arg (D / m)| ≤ Real.pi / 2) (h2 : |Complex.arg (D / n)| ≤ Real.pi / 2)
    (hθ : |Complex.arg (n / m)| < Real.pi) :
    Complex.arg (D / m) = Complex.arg (D / n) + Complex.arg (n / m) := by
  have e : D / m = D / n * (n / m) := by field_simp
  have ha := Complex.arg_mul_coe_angle (div_ne_zero hD hn) (div_ne_zero hn hm)
  rw [← e, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at ha
  obtain ⟨k, hk⟩ := ha
  rw [abs_le] at h1 h2
  rw [abs_lt] at hθ
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp at hk
  linarith

theorem below_adj_origin : Adjacent below origin := ⟨2, by simp [step, below, origin]⟩

theorem below_y : below.y = -1 := rfl

/-- A list with at least two elements ends with two named elements. -/
theorem exists_eq_append_pair {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    ∃ m a b, l = m ++ [a, b] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp at h
  rcases List.eq_nil_or_concat L with rfl | ⟨M, a, rfl⟩
  · simp at h
  exact ⟨M, a, b, by simp⟩

theorem getLast_of_getLast? {l : List HoneycombVertex} {z : HoneycombVertex}
    (hz : l.getLast? = some z) (hne : l ≠ []) : l.getLast hne = z := by
  rw [List.getLast?_eq_some_getLast hne] at hz
  exact Option.some_injective _ hz

theorem dir_below_origin : dir below origin = ⟨0, Real.sqrt 3⟩ := by
  apply Complex.ext
  · simp [dir_re, ca, cb, below, origin]
  · simp [dir_im, cb, below, origin]
    ring

theorem arg_div_I_of_up {r : ℝ} (hr : 0 < r) : Complex.arg (⟨0, r⟩ / Complex.I) = 0 := by
  have e : (⟨0, r⟩ : ℂ) / Complex.I = (r : ℂ) := by
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp
  rw [e, Complex.arg_ofReal_of_nonneg hr.le]

theorem im_nonneg_halfplane {u v : HoneycombVertex} (h : cb u ≤ cb v) :
    |Complex.arg (dir u v / Complex.I)| ≤ Real.pi / 2 := by
  apply abs_arg_div_le
  rw [re_mul_conj_I, dir_im]
  apply mul_nonneg _ (by positivity)
  exact_mod_cast (show (0 : ℤ) ≤ cb v - cb u by omega)

theorem re_mul_conj_neg_I (z : ℂ) : (z * (starRingEnd ℂ) (-Complex.I)).re = -z.im := by
  simp [Complex.mul_re]

theorem im_nonpos_halfplane {u v : HoneycombVertex} (h : cb v ≤ cb u) :
    |Complex.arg (dir u v / -Complex.I)| ≤ Real.pi / 2 := by
  apply abs_arg_div_le
  rw [re_mul_conj_neg_I, dir_im, neg_nonneg]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact_mod_cast (show cb v - cb u ≤ (0 : ℤ) by omega)

theorem arg_up {r : ℝ} (hr : 0 < r) : Complex.arg ⟨0, r⟩ = Real.pi / 2 := by
  have e : (⟨0, r⟩ : ℂ) = (r : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [e, Complex.arg_real_mul _ hr, Complex.arg_I]

theorem arg_down {r : ℝ} (hr : r < 0) : Complex.arg ⟨0, r⟩ = -(Real.pi / 2) := by
  have e : (⟨0, r⟩ : ℂ) = ((-r : ℝ) : ℂ) * -Complex.I := by apply Complex.ext <;> simp
  rw [e, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]

theorem arg_div_neg_I_of_down {r : ℝ} (hr : 0 < r) :
    Complex.arg (⟨0, -r⟩ / -Complex.I) = 0 := by
  have e : (⟨0, -r⟩ : ℂ) / -Complex.I = (r : ℂ) := by
    rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]
    apply Complex.ext <;> simp
  rw [e, Complex.arg_ofReal_of_nonneg hr.le]

/-- The direction of the step from the `false` side to the `true` side along label $1$
(heading $150^\circ$). -/
noncomputable def nL : ℂ := ⟨-(3 / 2), Real.sqrt 3 / 2⟩

/-- The direction of the step from the `true` side to the `false` side along label $1$
(heading $330^\circ$). -/
noncomputable def nR : ℂ := ⟨3 / 2, -(Real.sqrt 3 / 2)⟩

theorem nL_ne_zero : nL ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp [nL] at this

theorem nR_ne_zero : nR ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp [nR] at this

theorem re_mul_conj_nL (u v : HoneycombVertex) :
    (dir u v * (starRingEnd ℂ) nL).re = -(3 / 2) * ((ca v - ca u : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, dir_re, dir_im, nL]
  linear_combination (((cb v - cb u : ℤ) : ℝ) / 4) * h3

theorem re_mul_conj_nR (u v : HoneycombVertex) :
    (dir u v * (starRingEnd ℂ) nR).re = 3 / 2 * ((ca v - ca u : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, dir_re, dir_im, nR]
  linear_combination (-((cb v - cb u : ℤ) : ℝ) / 4) * h3

theorem arg_nL_div_I : Complex.arg (nL / Complex.I) = Real.pi / 3 := by
  have e : nL / Complex.I = ((Real.sqrt 3 : ℝ) : ℂ) * ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp [nL] <;> nlinarith [h3]
  rw [e, Complex.arg_real_mul _ (by positivity), arg_zeta_pos]

theorem arg_nR_div_I : Complex.arg (nR / Complex.I) = -(2 * Real.pi / 3) := by
  have e : nR / Complex.I = ((Real.sqrt 3 : ℝ) : ℂ) *
      (Complex.cos ↑(-(2 * Real.pi / 3)) + Complex.sin ↑(-(2 * Real.pi / 3)) * Complex.I) := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hc, hs,
      div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp [nR] <;> nlinarith [h3]
  rw [e, Complex.arg_real_mul _ (by positivity),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

theorem halfplane_nL {u v : HoneycombVertex} (h : ca v ≤ ca u) :
    |Complex.arg (dir u v / nL)| ≤ Real.pi / 2 := by
  apply abs_arg_div_le
  rw [re_mul_conj_nL]
  have : ((ca v - ca u : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show ca v - ca u ≤ 0 by omega)
  nlinarith

theorem halfplane_nR {u v : HoneycombVertex} (h : ca u ≤ ca v) :
    |Complex.arg (dir u v / nR)| ≤ Real.pi / 2 := by
  apply abs_arg_div_le
  rw [re_mul_conj_nR]
  have : (0 : ℝ) ≤ ((ca v - ca u : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ ca v - ca u by omega)
  nlinarith

end Umlauf

end Combinatorics.HoneycombSAW
