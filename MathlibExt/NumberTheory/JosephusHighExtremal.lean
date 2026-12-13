/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.Enumerative.JosephusFunction
import MathlibExt.NumberTheory.JosephusJosephusAddEqOfLe
import MathlibExt.NumberTheory.JosephusLinearStepBound
import MathlibExt.NumberTheory.JosephusWrapAround

/-!
# Linear growth and extremal points of the Josephus function

For $k \ge 2$ and a high extremal point $n_e \ge 2k - 3$, the Josephus function $J_k$
increases by $k$ per step from $n_e+1$ through the next high extremal point. The formulas
below identify that point and its survivor, and evaluate $J_k$ throughout this interval.
For $k \ge 2$ and a low extremal point $n_e \ge 2k - 3$, the first wrap-around gives the
next low extremal point and its survivor.

## References

* Yunier Bello-Cruz and Roy Quintero-Contreras, *Analytical Study and Efficient Evaluation
  of the Josephus Function*, Journal of Integer Sequences 27 (2024), Article 24.3.8,
  pp. 1–19, Corollary 10 (pp. 11–12) and Corollary 11, equations (17)–(18) (p. 12).
  The proofs use Theorem 9(a) (p. 9), Lemma 6 (p. 6), and the single-wrap case of Theorem 2 (p. 3).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Cruz/cruz4.pdf
* The low-extremal proof uses the same quotient and borrow calculation as
  `josephus_next_high_extremal` in this module, but starts from the low point itself.
* Leonhard Euler, *Observationes circa novum et singulare progressionum genus*, Novi
  Commentarii academiae scientiarum Petropolitanae 20 (1776), pp. 123–139, especially
  pp. 130–131. Bello-Cruz and Quintero-Contreras credit Euler for the recurrence in Theorem 2.
* W. J. Robinson, *The Josephus problem*, The Mathematical Gazette 44 (1960), pp. 47–52.
  Bello-Cruz and Quintero-Contreras credit Robinson's earlier generalization of Euler's formula
  in the introduction to Lemma 6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.JosephusWanted

/-- **Low extremal point of the Josephus function.** For natural numbers $k$ and $m$, the point
$m$ is a low extremal point of the Josephus function $J_k$ if $1 \le J_k(m) \le k - 1$, where
$k - 1$ is truncated at $0$. -/
def IsLowExtremal (k m : ℕ) : Prop :=
  1 ≤ MetaMathlibExt.josephus k m ∧
    MetaMathlibExt.josephus k m ≤ k - 1

/-- **High extremal point of the Josephus function.** For natural numbers $k$ and $m$, the point
$m$ is a high extremal point of the Josephus function $J_k$ if $m + 1$ is a low extremal point
of $J_k$, that is, if $1 \le J_k(m + 1) \le k - 1$. -/
def IsHighExtremal (k m : ℕ) : Prop := IsLowExtremal k (m + 1)

/-- **Low extremality from an upper bound.** For $k \ge 2$ and $m \ge 1$, the Josephus
range bound makes $m$ low extremal exactly when $J_k(m) \le k - 1$. -/
theorem isLowExtremal_iff_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    IsLowExtremal k m ↔ MetaMathlibExt.josephus k m ≤ k - 1 :=
  ⟨fun h => h.2, fun h => ⟨(MetaMathlibExt.josephus_range k m hk hm).1, h⟩⟩

open MetaMathlibExt in
/-- **High extremality and wrap-around.** For $k \ge 2$ and $m \ge 2k - 3$, the point $m$
is high extremal exactly when adding $k$ to $J_k(m)$ crosses the new circle size $m+1$. -/
theorem isHighExtremal_iff_lt_add {k m : ℕ} (hk : 2 ≤ k) (hm : 2 * k - 3 ≤ m) :
    IsHighExtremal k m ↔ m + 1 < josephus k m + k := by
  have hmpos : 1 ≤ m := by omega
  change IsLowExtremal k (m + 1) ↔ _
  rw [isLowExtremal_iff_le hk (Nat.succ_pos m)]
  constructor
  · intro hj
    by_contra! h
    have hno := josephus_add_eq_of_le k m 1 hk hmpos (by simpa only [Nat.mul_one] using h)
    rw [hno, Nat.mul_one] at hj
    omega
  · intro h
    have hle := (josephus_range k m hk hmpos).2
    have hwrap : 1 * (m + 1) + 1 ≤ josephus k m + k ∧
        josephus k m + k ≤ (1 + 1) * (m + 1) := by
      simp only [Nat.one_mul, Nat.reduceAdd]
      omega
    rw [josephus_succ_eq_sub k m 1 hk hmpos hwrap, Nat.one_mul]
    omega

/-- **Linear growth of the Josephus function after a high extremal point.** Let $k \ge 2$ and
$n_e \ge 2k - 3$ be natural numbers such that $n_e$ is a high extremal point of the Josephus
function $J_k$, that is, $1 \le J_k(n_e + 1) \le k - 1$, and write $j = J_k(n_e + 1)$. Then
$J_k(n_e + 1 + m) = j + km$ for every natural number
$m \le \lfloor (n_e - (j - 1)) / (k - 1) \rfloor$.

Source: Yunier Bello-Cruz and Roy Quintero-Contreras,
"Analytical Study and Efficient Evaluation of the
Josephus Function", Theorem 9. -/
theorem josephus_add_eq_of_high (k ne m : ℕ)
    (hk : 2 ≤ k) (hne : 2 * k - 3 ≤ ne)
    (hhigh : IsHighExtremal k ne)
    (hm : m ≤ (ne - (MetaMathlibExt.josephus k (ne + 1) - 1)) / (k - 1)) :
    MetaMathlibExt.josephus k (ne + 1 + m) =
      MetaMathlibExt.josephus k (ne + 1) + k * m := by
  obtain ⟨hj_pos, hj_le⟩ := hhigh
  induction m with
  | zero => simp
  | succ m ih =>
    -- The floor bound ensures that adding k once more stays within the new circle.
    have hstep := (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mp hm
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (m + 1) k, Nat.mul_succ] at hstep
    rw [Nat.add_succ, MetaMathlibExt.josephus_succ k _ hk (by omega), ih (by omega),
      Nat.mul_succ, Nat.mod_eq_of_lt (by omega)]
    omega

-- Subtracting at most one divisor reduces the quotient precisely when the remainder is too small.
private lemma sub_div_eq_div_sub_ite_mod_lt {n d a : ℕ} (hd : 0 < d) (hq : 1 ≤ n / d)
    (ha : a ≤ d) : (n - a) / d = n / d - (if n % d < a then 1 else 0) := by
  have hqr : n % d + (n / d) * d = n := by
    rw [Nat.mul_comm (n / d) d]
    exact Nat.mod_add_div n d
  have han : a ≤ n := ha.trans (by
    simpa only [Nat.one_mul] using (Nat.le_div_iff_mul_le hd).1 hq)
  have hr : n % d < d := Nat.mod_lt n hd
  by_cases hb : n % d < a
  · rw [ite_eq_left hb]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul]
      omega
    · rw [Nat.sub_add_cancel hq]
      omega
  · rw [ite_eq_right hb, Nat.sub_zero]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

/-- For `2 ≤ k`, `k - 1 ≤ n`, `a ≤ k - 1` and any `t`, the quotient
`(k * (n + t) - (n % (k - 1) + t)) / (k - 1)`, reduced by one borrow exactly when
`n % (k - 1) < a`, equals `n + t + (n - a) / (k - 1)`. -/
private lemma mul_add_sub_mod_div_sub_ite_mod_lt {k n a : ℕ} (t : ℕ) (hk : 2 ≤ k)
    (hn : k - 1 ≤ n) (ha : a ≤ k - 1) :
    (k * (n + t) - (n % (k - 1) + t)) / (k - 1) - (if n % (k - 1) < a then 1 else 0) =
      n + t + (n - a) / (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hn ha ⊢
  have hd : 0 < d := by omega
  have hq : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by simpa only [Nat.one_mul] using hn)
  have hcq : (if n % d < a then 1 else 0) ≤ n / d := by split <;> omega
  have hquot : ((d + 1) * (n + t) - (n % d + t)) / d = n + t + n / d := by
    apply Nat.div_eq_of_eq_mul_right hd
    have hqr : n % d + d * (n / d) = n := Nat.mod_add_div n d
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add d (n + t)]
    omega
  rw [hquot, sub_div_eq_div_sub_ite_mod_lt hd hq ha, Nat.add_sub_assoc hcq]

open MetaMathlibExt in
/-- **Corollary 10**: for a high extremal point `n_e ≥ 2k - 3`, with
`r = n_e mod (k - 1)` and `c = 1` if `r < k - 2 - n_e + J_k(n_e)`, else `0`,
the next high extremal point is
`n_e' = (k(n_e + 1) - (r + 1))/(k - 1) - c`, with
`J_k(n_e') = (k - 1) - n_e + J_k(n_e) + k⌊(2n_e - J_k(n_e) - (k - 2))/(k - 1)⌋`,
and `J_k(n) = k(n - n_e') + J_k(n_e')` for `n ∈ [[n_e + 1, n_e']]`
(integer division by the positive `k - 1` is the floor).

Source: Yunier Bello-Cruz and Roy Quintero-Contreras,
"Analytical Study and Efficient Evaluation of the Josephus
Function", Journal of Integer Sequences 27 (2024), Article
24.3.8, Corollary 10. -/
theorem josephus_next_high_extremal (k ne : ℕ) (hk : 2 ≤ k) (hne : 2 * k - 3 ≤ ne)
    (hh : IsHighExtremal k ne) :
    let r := ne % (k - 1)
    let c : ℕ := if (r : ℤ) < (k : ℤ) - 2 - ne + MetaMathlibExt.josephus k ne then 1 else 0
    let ne' := (k * (ne + 1) - (r + 1)) / (k - 1) - c
    ne < ne' ∧ IsHighExtremal k ne' ∧ (∀ m, ne < m → m < ne' → ¬ IsHighExtremal k m) ∧
      (MetaMathlibExt.josephus k ne' : ℤ) =
        ((k : ℤ) - 1) - ne + MetaMathlibExt.josephus k ne +
          k * ((2 * (ne : ℤ) - MetaMathlibExt.josephus k ne - ((k : ℤ) - 2)) / ((k : ℤ) - 1)) ∧
      ∀ n, ne + 1 ≤ n → n ≤ ne' →
        (MetaMathlibExt.josephus k n : ℤ) = k * ((n : ℤ) - ne') + MetaMathlibExt.josephus k ne'
    := by
  intro r c ne'
  let d := k - 1
  let j := josephus k (ne + 1)
  have hd : 0 < d := by omega
  have hne₁ : 1 ≤ ne := by omega
  have hj : 1 ≤ j ∧ j ≤ d := hh
  obtain ⟨hj₁, hjd⟩ := hj
  have hcross := (isHighExtremal_iff_lt_add hk hne).1 hh
  have hstart : j = josephus k ne + k - (ne + 1) := by
    have hupper := (josephus_range k ne hk hne₁).2
    simpa only [Nat.one_mul] using josephus_succ_eq_sub k ne 1 hk hne₁ (by
      simp only [Nat.one_mul, Nat.reduceAdd]
      omega)
  have hjZ : (j : ℤ) = ((k : ℤ) - 1) - ne + josephus k ne := by omega
  let a := ne - (j - 1)
  let m := a / d
  let s := a % d
  let N := ne + 1 + m
  have hline (t : ℕ) (ht : t ≤ m) : josephus k (ne + 1 + t) = j + k * t :=
    josephus_add_eq_of_high k ne t hk hne hh ht
  have hNvalue : josephus k N = j + k * m := hline m le_rfl
  -- At the end of the linear segment the gap to the diagonal is the remainder s.
  have hgap : N = josephus k N + s := by
    have hs : s + d * m = a := Nat.mod_add_div a d
    have hmul : k * m = d * m + m := by
      rw [show k = d + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [N, a] at hs ⊢
    rw [hNvalue, hmul]
    omega
  have hs : s < d := Nat.mod_lt a hd
  have hneN : ne < N := (Nat.lt_succ_self ne).trans_le (Nat.le_add_right (ne + 1) m)
  have hNhigh : IsHighExtremal k N := by
    have hstep := josephus_succ_eq_sub k N 1 hk (hne₁.trans hneN.le) (by
      simp only [Nat.one_mul, Nat.reduceAdd]
      omega)
    change 1 ≤ josephus k (N + 1) ∧ josephus k (N + 1) ≤ d
    rw [hstep, Nat.one_mul]
    omega
  have hleast (x : ℕ) (hx : ne < x) (hxN : x < N) : ¬ IsHighExtremal k x := by
    intro h
    have ht : x - ne ≤ m := by dsimp [N] at hxN; omega
    have hxJ := hline (x - ne) ht
    rw [show ne + 1 + (x - ne) = x + 1 by omega] at hxJ
    have hupper : josephus k (x + 1) ≤ d :=
      (show 1 ≤ josephus k (x + 1) ∧ josephus k (x + 1) ≤ d from h).2
    have hmul : k ≤ k * (x - ne) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ x - ne by omega)
    omega
  -- The printed quotient uses ne's remainder. Subtracting j - 1 costs one borrow
  -- precisely when that remainder is smaller than j - 1.
  have hc : c = if r < j - 1 then 1 else 0 := by
    have htest : ((r : ℤ) < (k : ℤ) - 2 - ne + josephus k ne) ↔ r < j - 1 := by omega
    simp only [c, htest]
  have hindex : ne' = N := by
    change (k * (ne + 1) - (r + 1)) / d - c = ne + 1 + m
    rw [hc]
    exact mul_add_sub_mod_div_sub_ite_mod_lt 1 hk (by omega) (show j - 1 ≤ k - 1 by omega)
  have hvalueQuot : (2 * (ne : ℤ) - josephus k ne - ((k : ℤ) - 2)) / ((k : ℤ) - 1) =
      (m : ℤ) := by
    have ha : 2 * (ne : ℤ) - josephus k ne - ((k : ℤ) - 2) = (a : ℤ) := by
      dsimp only [a]
      omega
    have hdZ : (k : ℤ) - 1 = (d : ℤ) := by omega
    rw [ha, hdZ, ← Int.natCast_ediv]
  rw [hindex]
  refine ⟨by dsimp [N]; omega, hNhigh, hleast, ?_, ?_⟩
  · rw [hvalueQuot, hNvalue, Nat.cast_add, Nat.cast_mul, hjZ]
  · intro n hn hnN
    have ht : n - (ne + 1) ≤ m := by dsimp [N] at hnN; omega
    have hJ := hline (n - (ne + 1)) ht
    rw [show ne + 1 + (n - (ne + 1)) = n by omega] at hJ
    rw [hJ, hNvalue]
    dsimp only [N]
    push_cast [Nat.cast_sub hn]
    ring

open MetaMathlibExt in
/-- **Corollary 11** (first two formulas): for `k ≥ 2` and a low extremal point `ň ≥ 2k - 3`, with
`ř = ň mod (k - 1)` and `č = 1` if `ř < J_k(ň)`, else `0`, the next low extremal
point is `ň' = (kň - ř)/(k - 1) - č + 1`, with
`J_k(ň') = k - ň' + J_k(ň) + k⌊(ň - J_k(ň))/(k - 1)⌋`. The corollary's last
formula is omitted: false as printed (`k = 2`, `ň = 1`, `n = 2`).

Source: Yunier Bello-Cruz and Roy Quintero-Contreras,
"Analytical Study and Efficient Evaluation of the Josephus
Function", Journal of Integer Sequences 27 (2024), Article
24.3.8, Corollary 11. -/
theorem josephus_next_low_extremal (k ne : ℕ) (hk : 2 ≤ k) (hne : 2 * k - 3 ≤ ne)
    (hl : IsLowExtremal k ne) :
    let r := ne % (k - 1)
    let c : ℕ := if r < MetaMathlibExt.josephus k ne then 1 else 0
    let ne' := (k * ne - r) / (k - 1) - c + 1
    ne < ne' ∧ IsLowExtremal k ne' ∧ (∀ m, ne < m → m < ne' → ¬ IsLowExtremal k m) ∧
      (MetaMathlibExt.josephus k ne' : ℤ) =
        (k : ℤ) - ne' + MetaMathlibExt.josephus k ne +
          k * (((ne : ℤ) - MetaMathlibExt.josephus k ne) / ((k : ℤ) - 1)) := by
  intro r c ne'
  let d := k - 1
  let j := josephus k ne
  let q := (ne - j) / d
  let s := (ne - j) % d
  let N := ne + (q + 1)
  have hd : 0 < d := by dsimp only [d]; omega
  have hdne : d ≤ ne := by dsimp only [d]; omega
  have hn : 1 ≤ ne := by omega
  obtain ⟨hjpos, hjne⟩ : 1 ≤ j ∧ j ≤ ne := josephus_range k ne hk hn
  have hjd : j ≤ d := (isLowExtremal_iff_le hk hn).1 hl
  have hs : s < d := Nat.mod_lt _ hd
  have hqs : s + d * q = ne - j := Nat.mod_add_div _ _
  have hmul (t : ℕ) : k * t = d * t + t := by
    rw [show k = d + 1 by dsimp only [d]; omega, Nat.add_mul, Nat.one_mul]
  -- The linear steps stay within the circle up to q, then overshoot by d - s.
  have hbefore (t : ℕ) (ht : t ≤ q) : j + k * t ≤ ne + t := by
    have hsucc : ne - 1 + 1 = ne := Nat.sub_add_cancel hn
    have hsub : ne - 1 - (j - 1) = ne - j := by omega
    have hjd' : josephus k (ne - 1 + 1) ≤ d := hsucc.symm ▸ hjd
    have h := (shift_le_iff_le_div k (ne - 1) hk hjd').1 t
    rw [hsucc] at h
    change _ ↔ t ≤ (ne - 1 - (j - 1)) / d at h
    rw [hsub] at h
    exact h.2 ht
  have hcross : j + k * (q + 1) = N + (d - s) := by
    dsimp only [N]
    rw [hmul, Nat.mul_succ]
    omega
  have hdN : d ≤ N := hdne.trans (Nat.le_add_right ne (q + 1))
  have hcross' : N < j + k * (q + 1) := by
    rw [hcross]
    omega
  have hvalue : josephus k N = j + k * (q + 1) - N :=
    josephus_add_eq_sub_of_minimal k ne (q + 1) hk hn
      ⟨fun t ht => hbefore t (Nat.le_of_lt_succ ht), hcross'⟩ (by
        change j + k * (q + 1) ≤ 2 * N
        rw [hcross]
        omega)
  have hNlow : IsLowExtremal k N :=
    (isLowExtremal_iff_le hk (by dsimp only [N]; omega)).2 (by rw [hvalue, hcross]; omega)
  have hleast (m : ℕ) (hm : ne < m) (hmN : m < N) : ¬ IsLowExtremal k m := by
    intro h
    have ht : m - ne ≤ q := by dsimp only [N] at hmN; omega
    have hJ := josephus_add_eq_of_le k ne (m - ne) hk hn (hbefore (m - ne) ht)
    rw [show ne + (m - ne) = m by omega] at hJ
    have hstep : k ≤ k * (m - ne) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ m - ne by omega)
    have hlow := (isLowExtremal_iff_le hk (hn.trans hm.le)).1 h
    change josephus k m ≤ d at hlow
    omega
  -- In the paper's quotient, subtracting the starting survivor borrows iff r < j.
  have hindex : ne' = N := by
    have hquot : (k * ne - r) / d - c = ne + q :=
      mul_add_sub_mod_div_sub_ite_mod_lt 0 hk hdne hjd
    change (k * ne - r) / d - c + 1 = ne + (q + 1)
    rw [hquot, Nat.add_assoc]
  have hquotZ : ((ne : ℤ) - j) / ((k : ℤ) - 1) = (q : ℤ) := by
    have hdZ : (k : ℤ) - 1 = (d : ℤ) := by dsimp only [d]; omega
    rw [← Nat.cast_sub hjne, hdZ, ← Int.natCast_ediv]
  rw [hindex]
  refine ⟨Nat.lt_add_of_pos_right (Nat.succ_pos q), hNlow, hleast, ?_⟩
  change (josephus k N : ℤ) = (k : ℤ) - N + j + k * (((ne : ℤ) - j) / ((k : ℤ) - 1))
  rw [hquotZ, hvalue, Nat.cast_sub hcross'.le, Nat.mul_succ]
  push_cast
  ring

end MathlibExt.NumberTheory.JosephusWanted
