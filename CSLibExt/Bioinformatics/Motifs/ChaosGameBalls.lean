/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.ChaosGameRepresentation
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Module

/-!
# Controlled balls of the chaos game representation

The chaos game reads a word letter by letter and moves a point towards the vertex of each letter:
for vertices `V : α → E`, a contraction ratio `t` and a seed `x`, `forwardPoint V t x s` is `x` for
the empty word and `(1 - t) • V a + t • y` for a word whose last letter is `a`, where `y` is the
point of the word without its last letter. The dyadic forward map `forwardCoord` is the ratio
`1 / 2` towards the Boolean vertices (`forwardCoord_eq_forwardPoint`).

Start from the centre `c` of a ball of radius `r > 0` whose boundary holds every vertex, and let
`0 < t < 1 / 2` with `2 * t * r ≤ (1 - t) * dist (V a) (V b)` for distinct letters `a ≠ b`. The
point of a word `w` of length `k` is the centre of the closed ball of radius `t ^ k * r` controlled
by `w`, and:

* after `a + k` letters of a sequence, the point lies in the open ball of the window of length `k`
  ending there (`forwardPointAt_mem_ball`);
* the points of distinct words of length `k` are at least `2 * t ^ k * r` apart
  (`two_mul_pow_mul_le_dist`), so the point at a cut lies in the closed ball of a word exactly when
  the word ends at that cut (`forwardPointAt_mem_closedBall_iff`,
  `forwardPointAt_notMem_closedBall`);
* the number of cuts of a sequence whose point lies in the closed ball of a word equals the number
  of occurrences of the word (`card_mem_closedBall_eq_card_window`);
* the point of a word determines the word, its length included (`eq_of_forwardPoint_eq`).

The balls of distinct letters have disjoint interiors (`disjoint_interior_closedBall_one`). In a
strictly convex space (`StrictConvexSpace ℝ E`), the ball of a letter is inscribed in the ball of
radius `r` at the letter's vertex, the ball of a two-letter word `ab` is inscribed in the ball of
`b` (`closedBall_one_inscribed`, `closedBall_two_inscribed`), and the balls of `a` and `b` meet in
exactly one point when `(1 - t) * dist (V a) (V b) = 2 * t * r`
(`closedBall_one_inter_closedBall_one`).

For the twenty vertices of a regular dodecahedron, Z. Sun, S. Pei, R. L. He and S. S.-T. Yau,
*A novel numerical representation for proteins: three-dimensional chaos game representation and
its extended natural vector*, Computational and Structural Biotechnology Journal 18 (2020),
1904–1913, Theorem 1, state for words of one and two letters the inscribed balls, the balls that
contain the points and the counts, and that the balls of distinct letters do not meet (parts
(1)–(6)), and that the point after `n` letters of one sequence determines its first `n` letters
(part (7)). They do not state the separation `2 * t ^ k * r` of the points or the characterization
of the cuts whose point lies in a ball, and they do not say whether their balls are open or closed.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.ChaosGameRepresentation

open Metric

variable {α E : Type*} {D n k : ℕ}

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- **Chaos game representation point for any vertices and contraction ratio.** For vertices
`V : α → E` in a real vector space `E`, a contraction ratio `t` and a seed `x`, the point reached by
reading a word `s` of length `n` from left to right: `x` for the empty word, and
`(1 - t) • V a + t • y` for a word whose last letter is `a`, where `y` is the point of the word
without its last letter.

Source: H. J. Jeffrey, *Chaos game representation of gene structure*, Nucleic Acids Research 18
(1990), 2163–2170, <https://doi.org/10.1093/nar/18.8.2163>, with ratio one half towards the
corners of a square; Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation
for proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Eq. (1),
<https://doi.org/10.1016/j.csbj.2020.07.004>, with a general ratio towards the vertices of a
dodecahedron. -/
noncomputable def forwardPoint (V : α → E) (t : ℝ) (x : E) : {n : ℕ} → (Fin n → α) → E
  | 0, _ => x
  | n + 1, s => (1 - t) • V (s (Fin.last n)) + t • forwardPoint V t x (Fin.init s)

-- The point at cut `i`, after precisely the first `i` letters.
noncomputable def forwardPointAt (V : α → E) (t : ℝ) (x : E) (s : Fin n → α) (i : ℕ)
    (h : i ≤ n) : E :=
  forwardPoint V t x (s ∘ Fin.castLE h)

variable (V : α → E) (t : ℝ)

@[simp] theorem forwardPoint_zero (x : E) (s : Fin 0 → α) : forwardPoint V t x s = x := rfl

theorem forwardPoint_succ (x : E) (s : Fin (n + 1) → α) :
    forwardPoint V t x s = (1 - t) • V (s (Fin.last n)) + t • forwardPoint V t x (Fin.init s) :=
  rfl

theorem forwardPoint_one (x : E) (a : α) : forwardPoint V t x ![a] = (1 - t) • V a + t • x :=
  rfl

theorem forwardPoint_two (x : E) (a b : α) :
    forwardPoint V t x ![a, b] = (1 - t) • V b + t • ((1 - t) • V a + t • x) :=
  rfl

-- A word read through a cast of its own length has the same point.
theorem forwardPoint_castLE {m : ℕ} (x : E) (s : Fin n → α) (h : m ≤ n) (he : m = n) :
    forwardPoint V t x (s ∘ Fin.castLE h) = forwardPoint V t x s := by
  subst he
  rfl

-- The dyadic forward map is the chaos game with ratio one half towards the Boolean vertices.
theorem forwardCoord_eq_forwardPoint (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α) :
    forwardCoord U x s = forwardPoint (fun a j => bitReal (U a j)) 2⁻¹ x s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [forwardCoord, forwardPoint, ih, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

-- The same holds for the dyadic points at the cuts.
theorem forwardAt_eq_forwardPointAt (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (h : i ≤ n) :
    forwardAt U x s i h = forwardPointAt (fun a j => bitReal (U a j)) 2⁻¹ x s i h :=
  forwardCoord_eq_forwardPoint U x _

theorem forwardPointAt_succ (x : E) (s : Fin n → α) (i : Fin n) :
    forwardPointAt V t x s (i.val + 1) i.isLt =
      (1 - t) • V (s i) + t • forwardPointAt V t x s i.val i.isLt.le :=
  rfl

-- Splitting at a cut leaves the chaos game on the following window, seeded at the cut's point.
theorem forwardPointAt_window (x : E) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    forwardPointAt V t x s (a + k) h =
      forwardPoint V t (forwardPointAt V t x s a (by omega)) (s ∘ Fin.castLE h ∘ Fin.natAdd a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (forwardPointAt_succ V t x s ⟨a + k, by omega⟩).trans (by
      change _ + t • forwardPointAt V t x s (a + k) _ = _
      rw [ih (by omega)]
      rfl)

-- Reading the same word from two seeds scales their difference by `t ^ n`.
theorem forwardPoint_sub_forwardPoint (x y : E) (s : Fin n → α) :
    forwardPoint V t x s - forwardPoint V t y s = t ^ n • (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [forwardPoint_succ, forwardPoint_succ, add_sub_add_left_eq_sub, ← smul_sub, ih,
      smul_smul, pow_succ']

theorem forwardPoint_sub_of_last_eq (x : E) {s s' : Fin (n + 1) → α}
    (h : s (Fin.last n) = s' (Fin.last n)) :
    forwardPoint V t x s - forwardPoint V t x s' =
      t • (forwardPoint V t x (Fin.init s) - forwardPoint V t x (Fin.init s')) := by
  rw [forwardPoint_succ, forwardPoint_succ, h, add_sub_add_left_eq_sub, smul_sub]

theorem forwardPoint_succ_sub (x c : E) (s : Fin (n + 1) → α) :
    forwardPoint V t x s - c =
      (1 - t) • (V (s (Fin.last n)) - c) + t • (forwardPoint V t x (Fin.init s) - c) := by
  rw [forwardPoint_succ]
  module

end Module

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {V : α → E} {t r : ℝ} {c : E}

theorem dist_forwardPoint_forwardPoint (ht : 0 ≤ t) (x y : E) (s : Fin n → α) :
    dist (forwardPoint V t x s) (forwardPoint V t y s) = t ^ n * dist x y := by
  rw [dist_eq_norm, forwardPoint_sub_forwardPoint, norm_smul,
    Real.norm_of_nonneg (pow_nonneg ht n), dist_eq_norm]

-- Started at the centre, the point stays within `(1 - t ^ n) * r` of it.
theorem dist_forwardPoint_le (hV : ∀ a, dist (V a) c ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s : Fin n → α) : dist (forwardPoint V t c s) c ≤ (1 - t ^ n) * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dist_eq_norm, forwardPoint_succ_sub]
    have h1 := mul_le_mul_of_nonneg_left (hV (s (Fin.last n))) (sub_nonneg.2 ht1)
    have h2 := mul_le_mul_of_nonneg_left (ih (Fin.init s)) ht0
    rw [dist_eq_norm] at h1 h2
    calc _ ≤ ‖(1 - t) • (V (s (Fin.last n)) - c)‖ +
          ‖t • (forwardPoint V t c (Fin.init s) - c)‖ := norm_add_le _ _
      _ = (1 - t) * ‖V (s (Fin.last n)) - c‖ + t * ‖forwardPoint V t c (Fin.init s) - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1),
            Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * r + t * ((1 - t ^ n) * r) := add_le_add h1 h2
      _ = (1 - t ^ (n + 1)) * r := by ring

theorem dist_forwardPoint_lt (hV : ∀ a, dist (V a) c ≤ r) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hr : 0 < r) (s : Fin n → α) : dist (forwardPoint V t c s) c < r := by
  have h := dist_forwardPoint_le hV ht0.le ht1 s
  have hp : 0 < t ^ n * r := by positivity
  linarith [show (1 - t ^ n) * r = r - t ^ n * r by ring]

-- After `a + k` letters, the point lies in the open ball of the window of length `k` ending there.
theorem forwardPointAt_mem_ball (hV : ∀ a, dist (V a) c ≤ r) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hr : 0 < r) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    forwardPointAt V t c s (a + k) h ∈
      ball (forwardPoint V t c (s ∘ Fin.castLE h ∘ Fin.natAdd a)) (t ^ k * r) := by
  rw [forwardPointAt_window, mem_ball, dist_forwardPoint_forwardPoint ht0.le]
  exact mul_lt_mul_of_pos_left (dist_forwardPoint_lt hV ht0 ht1 hr _) (pow_pos ht0 k)

-- The points of distinct words of length `k` are at least `2 * t ^ k * r` apart.
theorem two_mul_pow_mul_le_dist (hV : ∀ a, dist (V a) c ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b)) {k : ℕ} {w w' : Fin k → α}
    (hw : w ≠ w') : 2 * t ^ k * r ≤ dist (forwardPoint V t c w) (forwardPoint V t c w') := by
  induction k with
  | zero => exact absurd (funext fun i => i.elim0) hw
  | succ k ih =>
    by_cases hl : w (Fin.last k) = w' (Fin.last k)
    · have hi : Fin.init w ≠ Fin.init w' := by
        intro hi
        apply hw
        rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hi, hl]
      rw [dist_eq_norm, forwardPoint_sub_of_last_eq V t c hl, norm_smul,
        Real.norm_of_nonneg ht0, ← dist_eq_norm]
      calc 2 * t ^ (k + 1) * r = t * (2 * t ^ k * r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih hi) ht0
    · have h1 := hsep _ _ hl
      have hy := dist_forwardPoint_le hV ht0 ht1 (Fin.init w)
      have hy' := dist_forwardPoint_le hV ht0 ht1 (Fin.init w')
      set A := V (w (Fin.last k)) - V (w' (Fin.last k))
      set B := forwardPoint V t c (Fin.init w) - forwardPoint V t c (Fin.init w')
      have key : forwardPoint V t c w - forwardPoint V t c w' = (1 - t) • A + t • B := by
        rw [forwardPoint_succ, forwardPoint_succ]
        module
      have hB : ‖B‖ ≤ 2 * ((1 - t ^ k) * r) := by
        have := dist_triangle_right (forwardPoint V t c (Fin.init w))
          (forwardPoint V t c (Fin.init w')) c
        rw [dist_eq_norm] at this
        linarith
      have hA : ‖(1 - t) • A‖ = (1 - t) * dist (V (w (Fin.last k))) (V (w' (Fin.last k))) := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), dist_eq_norm]
      have htB : ‖t • B‖ ≤ t * (2 * ((1 - t ^ k) * r)) := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_left hB ht0
      have htri := norm_sub_le ((1 - t) • A + t • B) (t • B)
      rw [add_sub_cancel_right] at htri
      rw [dist_eq_norm, key, pow_succ]
      linarith

theorem forwardPointAt_mem_closedBall_iff (hV : ∀ a, dist (V a) c ≤ r) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hr : 0 < r) (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b))
    (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) (w : Fin k → α) :
    forwardPointAt V t c s (a + k) h ∈ closedBall (forwardPoint V t c w) (t ^ k * r) ↔
      s ∘ Fin.castLE h ∘ Fin.natAdd a = w := by
  have hb := forwardPointAt_mem_ball hV ht0 ht1 hr s a k h
  refine ⟨fun hw => ?_, fun hw => hw ▸ ball_subset_closedBall hb⟩
  by_contra hne
  have h2 := two_mul_pow_mul_le_dist hV ht0.le ht1 hsep hne
  rw [mem_ball] at hb
  rw [mem_closedBall] at hw
  linarith [dist_triangle_left (forwardPoint V t c (s ∘ Fin.castLE h ∘ Fin.natAdd a))
    (forwardPoint V t c w) (forwardPointAt V t c s (a + k) h)]

-- With every vertex on the sphere and `t < 1 / 2`, a nonempty word moves the point more than
-- `t ^ l * r` away from the centre.
theorem pow_mul_lt_dist_forwardPoint (hV : ∀ a, dist (V a) c = r) (ht0 : 0 ≤ t) (ht : t < 2⁻¹)
    (hr : 0 < r) {l : ℕ} (hl : 0 < l) (w : Fin l → α) :
    t ^ l * r < dist (forwardPoint V t c w) c := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have hy := dist_forwardPoint_le (fun a => (hV a).le) ht0 (by linarith) (Fin.init w)
  have htri := norm_sub_le ((1 - t) • (V (w (Fin.last j)) - c) +
    t • (forwardPoint V t c (Fin.init w) - c)) (t • (forwardPoint V t c (Fin.init w) - c))
  rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg ht0, ← dist_eq_norm, ← dist_eq_norm, hV] at htri
  rw [dist_eq_norm, forwardPoint_succ_sub]
  have h3 := mul_le_mul_of_nonneg_left hy ht0
  have h4 : 0 < (1 - 2 * t) * r := mul_pos (by linarith) hr
  nlinarith [pow_succ t j]

-- A cut before the end of a word's window gives a point outside the word's closed ball.
theorem forwardPointAt_notMem_closedBall (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t)
    (ht : t < 2⁻¹) (hr : 0 < r) (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b))
    (s : Fin n → α) (m : ℕ) (hm : m ≤ n) (w : Fin k → α) (hmk : m < k) :
    forwardPointAt V t c s m hm ∉ closedBall (forwardPoint V t c w) (t ^ k * r) := by
  have hV' : ∀ a, dist (V a) c ≤ r := fun a => (hV a).le
  have ht1 : t ≤ 1 := by linarith
  have hk : k - m + m ≤ k := by omega
  set w₂ := w ∘ Fin.castLE hk ∘ Fin.natAdd (k - m)
  set P₁ := forwardPointAt V t c w (k - m) (by omega)
  have hsplit : forwardPoint V t c w = forwardPoint V t P₁ w₂ := by
    rw [← forwardPointAt_window, forwardPointAt, forwardPoint_castLE V t c w hk (by omega)]
  have hball : forwardPoint V t c w ∈ ball (forwardPoint V t c w₂) (t ^ m * r) := by
    have := forwardPointAt_mem_ball hV' ht0 ht1 hr w (k - m) m hk
    rwa [forwardPointAt, forwardPoint_castLE V t c w hk (by omega)] at this
  intro hmem
  rw [mem_closedBall] at hmem
  rw [mem_ball] at hball
  have hpow : t ^ k ≤ t ^ m := pow_le_pow_of_le_one ht0.le ht1 hmk.le
  have heq : s ∘ Fin.castLE hm = w₂ := by
    by_contra hne
    have h2 := two_mul_pow_mul_le_dist hV' ht0.le ht1 hsep hne
    have := dist_triangle (forwardPoint V t c (s ∘ Fin.castLE hm)) (forwardPoint V t c w)
      (forwardPoint V t c w₂)
    change dist (forwardPoint V t c (s ∘ Fin.castLE hm)) _ ≤ _ at hmem
    nlinarith
  have hP := pow_mul_lt_dist_forwardPoint hV ht0.le ht hr (show 0 < k - m by omega)
    (w ∘ Fin.castLE (show k - m ≤ k by omega))
  change dist (forwardPoint V t c (s ∘ Fin.castLE hm)) _ ≤ _ at hmem
  rw [heq, hsplit, dist_forwardPoint_forwardPoint ht0.le, dist_comm] at hmem
  have : t ^ m * (t ^ (k - m) * r) < t ^ m * dist P₁ c :=
    mul_lt_mul_of_pos_left hP (pow_pos ht0 m)
  rw [← mul_assoc, ← pow_add, show m + (k - m) = k by omega] at this
  linarith

open scoped Classical in
/- The number of cuts of a sequence whose point lies in the closed ball of a word equals the
number of occurrences of the word. -/
theorem card_mem_closedBall_eq_card_window (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t)
    (ht : t < 2⁻¹) (hr : 0 < r) (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b))
    (s : Fin n → α) (w : Fin k → α) :
    (Finset.univ.filter fun i : Fin (n + 1) =>
      forwardPointAt V t c s i (Nat.lt_succ_iff.mp i.isLt) ∈
        closedBall (forwardPoint V t c w) (t ^ k * r)).card =
    (Finset.univ.filter fun a : Fin (n + 1 - k) =>
      s ∘ Fin.castLE (show a.val + k ≤ n by omega) ∘ Fin.natAdd a.val = w).card := by
  have hV' : ∀ a, dist (V a) c ≤ r := fun a => (hV a).le
  have ht1 : t ≤ 1 := by linarith
  symm
  refine Finset.card_bij (fun a _ => ⟨a.val + k, by omega⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (forwardPointAt_mem_closedBall_iff hV' ht0 ht1 hr hsep s a.val k _ w).2 ha
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hki : k ≤ i.val := by
      by_contra hlt
      exact forwardPointAt_notMem_closedBall hV ht0 ht hr hsep s i _ w (by omega) hi
    refine ⟨⟨i.val - k, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi' : i.val - k + k = i.val := by omega
    have hcut : ∀ (j : ℕ) (hj : j = i.val) (h : j ≤ n),
        forwardPointAt V t c s j h = forwardPointAt V t c s i (Nat.lt_succ_iff.mp i.isLt) := by
      intro j hj h
      subst hj
      rfl
    rw [← hcut (i.val - k + k) hi' (by omega)] at hi
    exact (forwardPointAt_mem_closedBall_iff hV' ht0 ht1 hr hsep s _ k _ w).1 hi

private theorem eq_of_forwardPoint_eq_of_le (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t)
    (ht : t < 2⁻¹) (hr : 0 < r) (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b))
    {n n' : ℕ} (hnn : n ≤ n') (s : Fin n → α) (s' : Fin n' → α)
    (h : forwardPoint V t c s = forwardPoint V t c s') :
    n = n' ∧ ∀ i (hi : i < n) (hi' : i < n'), s ⟨i, hi⟩ = s' ⟨i, hi'⟩ := by
  have hV' : ∀ a, dist (V a) c ≤ r := fun a => (hV a).le
  have ht1 : t ≤ 1 := by linarith
  have hk : n' - n + n ≤ n' := by omega
  set w₂ := s' ∘ Fin.castLE hk ∘ Fin.natAdd (n' - n)
  set P := forwardPointAt V t c s' (n' - n) (by omega)
  have hsplit : forwardPoint V t c s' = forwardPoint V t P w₂ := by
    rw [← forwardPointAt_window, forwardPointAt, forwardPoint_castLE V t c s' hk (by omega)]
  have hball : forwardPoint V t c s' ∈ ball (forwardPoint V t c w₂) (t ^ n * r) := by
    have := forwardPointAt_mem_ball hV' ht0 ht1 hr s' (n' - n) n hk
    rwa [forwardPointAt, forwardPoint_castLE V t c s' hk (by omega)] at this
  rw [mem_ball, ← h] at hball
  have hpos : 0 < t ^ n * r := by positivity
  have heq : s = w₂ := by
    by_contra hne
    have h2 := two_mul_pow_mul_le_dist hV' ht0.le ht1 hsep hne
    linarith
  have hd : dist (forwardPoint V t c s) (forwardPoint V t P s) = 0 := by
    rw [h, hsplit, heq, dist_self]
  rw [dist_forwardPoint_forwardPoint ht0.le, mul_eq_zero, dist_eq_zero] at hd
  have hPc : P = c := by
    rcases hd with hd | hd
    · exact absurd hd (pow_pos ht0 n).ne'
    · exact hd.symm
  have hnn' : n = n' := by
    by_contra hne
    have := pow_mul_lt_dist_forwardPoint hV ht0.le ht hr (show 0 < n' - n by omega)
      (s' ∘ Fin.castLE (show n' - n ≤ n' by omega))
    change _ < dist P c at this
    rw [hPc, dist_self] at this
    have : 0 < t ^ (n' - n) * r := by positivity
    linarith
  refine ⟨hnn', fun i hi hi' => ?_⟩
  rw [heq]
  exact congrArg s' (Fin.ext (by simp; omega))

-- The point of a word determines the word, its length included.
theorem eq_of_forwardPoint_eq (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t) (ht : t < 2⁻¹)
    (hr : 0 < r) (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b)) {n n' : ℕ}
    (s : Fin n → α) (s' : Fin n' → α) (h : forwardPoint V t c s = forwardPoint V t c s') :
    n = n' ∧ ∀ i (hi : i < n) (hi' : i < n'), s ⟨i, hi⟩ = s' ⟨i, hi'⟩ := by
  rcases le_total n n' with hnn | hnn
  · exact eq_of_forwardPoint_eq_of_le hV ht0 ht hr hsep hnn s s' h
  · obtain ⟨he, hs⟩ := eq_of_forwardPoint_eq_of_le hV ht0 ht hr hsep hnn s' s h.symm
    exact ⟨he.symm, fun i hi hi' => (hs i hi' hi).symm⟩

theorem dist_forwardPoint_one (ht1 : t ≤ 1) (a b : α) :
    dist (forwardPoint V t c ![a]) (forwardPoint V t c ![b]) = (1 - t) * dist (V a) (V b) := by
  rw [forwardPoint_one, forwardPoint_one, dist_eq_norm,
    show (1 - t) • V a + t • c - ((1 - t) • V b + t • c) = (1 - t) • (V a - V b) by module,
    norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]

theorem disjoint_interior_closedBall_one (ht0 : 0 < t) (ht1 : t ≤ 1) (hr : 0 < r)
    (hsep : ∀ a b, a ≠ b → 2 * t * r ≤ (1 - t) * dist (V a) (V b)) {a b : α} (hab : a ≠ b) :
    Disjoint (interior (closedBall (forwardPoint V t c ![a]) (t * r)))
      (interior (closedBall (forwardPoint V t c ![b]) (t * r))) := by
  rw [interior_closedBall _ (by positivity), interior_closedBall _ (by positivity)]
  apply ball_disjoint_ball
  rw [dist_forwardPoint_one ht1]
  linarith [hsep a b hab]

variable [StrictConvexSpace ℝ E]

-- A closed ball of radius `ρ` whose centre is `R - ρ` from `c` and `ρ` from a point `v` of the
-- sphere of radius `R > ρ` about `c` lies in the closed ball about `c` and meets its sphere only
-- at `v`.
private theorem closedBall_inscribed {q v : E} {ρ R : ℝ} (hρR : ρ < R) (hvq : dist v q = ρ)
    (hqc : dist q c = R - ρ) (hvc : dist v c = R) :
    closedBall q ρ ⊆ closedBall c R ∧ closedBall q ρ ∩ sphere c R = {v} := by
  have hρ : 0 ≤ ρ := hvq ▸ dist_nonneg
  have hR : 0 < R := by linarith
  refine ⟨closedBall_subset_closedBall' (by rw [hqc]; linarith), ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, mem_closedBall, mem_sphere, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxq, hxc⟩
      have hxq' : dist x q = ρ := by linarith [dist_triangle x q c]
      have hline (y : E) (hyq : dist y q = ρ) (hyc : dist y c = R) :
          q = AffineMap.lineMap c y ((R - ρ) / R) := by
        apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
        · rw [dist_comm c q, hqc, dist_comm c y, hyc]
          field_simp
        · rw [dist_comm q y, hyq, dist_comm c y, hyc]
          field_simp
          ring
      have h1 := (hline x hxq' hxc).symm.trans (hline v hvq hvc)
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h1
      have hθ : (R - ρ) / R ≠ 0 := div_ne_zero (by linarith) hR.ne'
      have h2 := smul_right_injective E hθ (add_right_cancel h1)
      simpa using h2
    · rintro rfl
      exact ⟨hvq.le, hvc⟩

-- Two closed balls of radius `ρ` whose centres are `2 * ρ` apart meet only at the midpoint.
private theorem closedBall_inter_closedBall_eq {p q : E} {ρ : ℝ} (h : dist p q = 2 * ρ) :
    closedBall p ρ ∩ closedBall q ρ = {midpoint ℝ p q} := by
  ext x
  simp only [Set.mem_inter_iff, mem_closedBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxp, hxq⟩
    have := dist_triangle p x q
    rw [dist_comm p x] at this
    apply eq_midpoint_of_dist_eq_half <;> linarith [dist_comm p x]
  · rintro rfl
    have h2 : ‖(2 : ℝ)‖⁻¹ * dist p q = ρ := by
      rw [h, show ‖(2 : ℝ)‖ = 2 by norm_num]
      ring
    rw [dist_midpoint_left, dist_midpoint_right, h2]
    exact ⟨le_rfl, le_rfl⟩

theorem closedBall_one_inscribed (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (a : α) :
    closedBall (forwardPoint V t c ![a]) (t * r) ⊆ closedBall c r ∧
      closedBall (forwardPoint V t c ![a]) (t * r) ∩ sphere c r = {V a} := by
  apply closedBall_inscribed (by nlinarith)
  · rw [forwardPoint_one, dist_eq_norm, show V a - ((1 - t) • V a + t • c) = t • (V a - c) by
      module, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm, hV]
  · rw [forwardPoint_one, dist_eq_norm, show (1 - t) • V a + t • c - c = (1 - t) • (V a - c) by
      module, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hV]
    ring
  · exact hV a

theorem closedBall_two_inscribed (hV : ∀ a, dist (V a) c = r) (ht0 : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (a b : α) :
    closedBall (forwardPoint V t c ![a, b]) (t ^ 2 * r) ⊆
        closedBall (forwardPoint V t c ![b]) (t * r) ∧
      closedBall (forwardPoint V t c ![a, b]) (t ^ 2 * r) ∩
          sphere (forwardPoint V t c ![b]) (t * r) = {(1 - t) • V b + t • V a} := by
  have hn (s : ℝ) (hs : 0 ≤ s) (y : E) : ‖s • y‖ = s * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hlt : t ^ 2 * r < t * r := by
    have := mul_pos (mul_pos ht0 hr) (sub_pos.2 ht1)
    nlinarith
  apply closedBall_inscribed hlt
  · rw [forwardPoint_two, dist_eq_norm, show (1 - t) • V b + t • V a -
      ((1 - t) • V b + t • ((1 - t) • V a + t • c)) = (t * t) • (V a - c) by module,
      hn _ (by positivity), ← dist_eq_norm, hV]
    ring
  · rw [forwardPoint_two, forwardPoint_one, dist_eq_norm, show (1 - t) • V b +
      t • ((1 - t) • V a + t • c) - ((1 - t) • V b + t • c) = (t * (1 - t)) • (V a - c) by module,
      hn _ (mul_nonneg ht0.le (by linarith)), ← dist_eq_norm, hV]
    ring
  · rw [forwardPoint_one, dist_eq_norm, show (1 - t) • V b + t • V a - ((1 - t) • V b + t • c) =
      t • (V a - c) by module, hn _ ht0.le, ← dist_eq_norm, hV]

theorem closedBall_one_inter_closedBall_one (ht1 : t ≤ 1) {a b : α}
    (h : (1 - t) * dist (V a) (V b) = 2 * t * r) :
    closedBall (forwardPoint V t c ![a]) (t * r) ∩ closedBall (forwardPoint V t c ![b]) (t * r) =
      {midpoint ℝ (forwardPoint V t c ![a]) (forwardPoint V t c ![b])} := by
  apply closedBall_inter_closedBall_eq
  rw [dist_forwardPoint_one ht1, h]
  ring

end Normed

end Cslib.Bioinformatics.Motifs.ChaosGameRepresentation
