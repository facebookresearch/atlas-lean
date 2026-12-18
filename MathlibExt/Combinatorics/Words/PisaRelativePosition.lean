/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Data.Nat.Count

/-!
# Relative position of the extended Pisa fixed point

Let `k ≥ 1`, `l ≥ 0` and `m ≥ 1`, and let `w` be a one-sided fixed point of the extended Pisa
substitution `σ : a ↦ aᵏ b aˡ, b ↦ aᵐ`, with `a` encoded as `true` and `b` as `false`. The main
result, `pisa_relativePosition_of_letterPosition_b`, expresses the relative position function
`r(n) = p_b(n) - p_a(n)` of `w` through the positions `p_b(n)` of the letter `b`.

The proof follows Theorem 4.20 and Corollary 4.21 of arXiv:2410.12173v1, the preprint of the
article by Coons, Ramsey and Strungaru cited in the docstring of the main result. Cut
`w = σ(w)` into the blocks `σ(w₀) σ(w₁) ⋯`. Every block starts with `a`, so `a` occurs infinitely
often in `w`. The block `σ(a) = aᵏ b aˡ` contains exactly one `b`, at offset `k`, and the block
`σ(b) = aᵐ` contains none, so the `n`-th `b` of `w` is the `b` of the block of the `n`-th `a`.
If that `a` is at position `j = p_a(n)`, the first `j` letters of `w` contain `n - 1` letters `a`
and `j - n + 1` letters `b`, hence
`p_b(n) = (n - 1)(k + l + 1) + (p_a(n) - n + 1) m + k`;
solving this identity for `p_a(n)` gives the formula for `r(n)`. The hypothesis `w 0 = true` of
the main result follows from the fixed point equation.
-/

namespace MetaMathlibExt

namespace pisa_relativePosition_of_letterPosition_b

/-- The image under `ϱ` of the prefix of length `j` of `w`. -/
private def img (ϱ : Bool → List Bool) (w : ℕ → Bool) (j : ℕ) : List Bool :=
  (List.ofFn fun i : Fin j => w i).flatMap ϱ

private theorem img_zero (ϱ : Bool → List Bool) (w : ℕ → Bool) : img ϱ w 0 = [] := by
  simp [img]

private theorem img_succ (ϱ : Bool → List Bool) (w : ℕ → Bool) (j : ℕ) :
    img ϱ w (j + 1) = img ϱ w j ++ ϱ (w j) := by
  rw [img, List.ofFn_succ']
  simp [img]

/-- In a fixed point of `ϱ`, the image of the letter at position `j` follows the image of the
first `j` letters. -/
private theorem apply_length_add {ϱ : Bool → List Bool} {w : ℕ → Bool}
    (hfix : IsSubstitutionImage ϱ w w) (j : ℕ) {i : ℕ} (hi : i < (ϱ (w j)).length) :
    w ((img ϱ w j).length + i) = (ϱ (w j)).getD i false := by
  have hlen : (img ϱ w j).length + i < (img ϱ w (j + 1)).length := by
    rw [img_succ, List.length_append]
    omega
  have h : w _ = (img ϱ w (j + 1)).getD _ false := hfix.2 (j + 1) _ hlen
  rw [h, img_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The extended Pisa substitution `a ↦ aᵏ b aˡ`, `b ↦ aᵐ`. -/
private def pisa (k l m : ℕ) : Bool → List Bool := fun x : Bool =>
  if x then List.replicate k true ++ [false] ++ List.replicate l true else List.replicate m true

variable {k l m : ℕ} {w : ℕ → Bool}

private theorem length_pisa_true : (pisa k l m true).length = k + 1 + l := by
  simp [pisa]
  omega

private theorem length_pisa_false : (pisa k l m false).length = m := by
  simp [pisa]

/-- The only `b` of `aᵏ b aˡ` is at position `k`. -/
private theorem getD_pisa_true {i : ℕ} (hi : i < k + 1 + l) :
    (pisa k l m true).getD i false = decide (i ≠ k) := by
  simp only [pisa, ite_true]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_replicate _ h]
    simp [h.ne]
  · rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_replicate _ (by simp; omega)]
    simp [h.ne']

private theorem getD_pisa_false {i : ℕ} (hi : i < m) :
    (pisa k l m false).getD i false = true := by
  simp only [pisa, Bool.false_eq_true, ite_false]
  exact List.getD_replicate _ hi

/-- A letter at offset `i < |σ(w j)|` of the block `σ(w j)` of the fixed point is `b` if and
only if `w j = a` and `i = k`. -/
private theorem eq_false_iff_of_lt_length (hfix : IsSubstitutionImage (pisa k l m) w w) (j : ℕ)
    {i : ℕ} (hi : i < (pisa k l m (w j)).length) :
    w ((img (pisa k l m) w j).length + i) = false ↔ w j = true ∧ i = k := by
  rw [apply_length_add hfix j hi]
  cases h : w j with
  | false =>
    rw [getD_pisa_false (by rwa [h, length_pisa_false] at hi)]
    simp
  | true =>
    rw [getD_pisa_true (by rwa [h, length_pisa_true] at hi)]
    simp

/-- Every block of the fixed point starts with `a`. -/
private theorem apply_length_img (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) (j : ℕ) :
    w (img (pisa k l m) w j).length = true := by
  have hpos : 0 < (pisa k l m (w j)).length := by
    cases w j
    · rwa [length_pisa_false]
    · simp [length_pisa_true]
  simpa using mt (eq_false_iff_of_lt_length hfix j hpos).1 (by omega)

private theorem le_length_img (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ) :
    j ≤ (img (pisa k l m) w j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [img_succ, List.length_append]
    cases w j
    · rw [length_pisa_false]
      omega
    · rw [length_pisa_true]
      omega

end pisa_relativePosition_of_letterPosition_b

open pisa_relativePosition_of_letterPosition_b in
/-- **Infinitely many occurrences of $a$ in a Pisa fixed point.** Let $k,m \ge 1$ and $l \ge 0$
be integers. In every one-sided fixed point of the substitution $a \mapsto a^k b a^l$,
$b \mapsto a^m$, the set of positions occupied by $a$ is infinite.

Source: Proved here from the defining substitution. -/
public theorem pisa_infinite_true {k l m : ℕ} {w : ℕ → Bool} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (fun x : Bool => if x then List.replicate k true ++ [false] ++
      List.replicate l true else List.replicate m true) w w) :
    (Set.ofPred fun i => w i = true).Infinite := by
  change IsSubstitutionImage (pisa k l m) w w at hfix
  exact Set.infinite_of_forall_exists_gt fun N =>
    ⟨_, apply_length_img hk hm hfix (N + 1),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_length_img (w := w) (l := l) hk hm (N + 1))⟩

namespace pisa_relativePosition_of_letterPosition_b

variable {k l m : ℕ} {w : ℕ → Bool}

private theorem count_add_count (j : ℕ) :
    Nat.count (fun i => w i = true) j + Nat.count (fun i => w i = false) j = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases w j <;> simp <;> omega

/-- The image of a prefix with `c` letters `a` and `d` letters `b` has length
`c (k + 1 + l) + d m`. -/
private theorem length_img (j : ℕ) :
    (img (pisa k l m) w j).length =
      Nat.count (fun i => w i = true) j * (k + 1 + l) + Nat.count (fun i => w i = false) j * m := by
  induction j with
  | zero => simp [img_zero]
  | succ j ih =>
    rw [img_succ, List.length_append, ih, Nat.count_succ, Nat.count_succ]
    cases w j
    · simp [length_pisa_false]
      ring
    · simp [length_pisa_true]
      ring

/-- Each block `aᵏ b aˡ` contains one `b`, and each block `aᵐ` none. -/
private theorem count_false_length_img (hfix : IsSubstitutionImage (pisa k l m) w w) (j : ℕ) :
    Nat.count (fun i => w i = false) (img (pisa k l m) w j).length =
      Nat.count (fun i => w i = true) j := by
  induction j with
  | zero => simp [img_zero]
  | succ j ih =>
    have hone : Nat.count (fun i => i = k) (k + 1 + l) = 1 := by
      rw [Nat.count_eq_card_filter_range, Finset.filter_eq']
      simp [show k < k + 1 + l by omega]
    rw [img_succ, List.length_append, Nat.count_add, ih, Nat.count_succ,
      Nat.count_congr fun i hi => eq_false_iff_of_lt_length hfix j hi]
    cases w j <;> simp [length_pisa_true, hone]

end pisa_relativePosition_of_letterPosition_b

open pisa_relativePosition_of_letterPosition_b in
/-- **Positions of successive $b$'s in a Pisa fixed point.** Let $k,m \ge 1$ and $l \ge 0$
be integers, and let $w$ be a one-sided fixed point of $a \mapsto a^k b a^l$, $b \mapsto a^m$.
Write $p_a(r)$ and $p_b(r)$ for the positions, counted from zero, of the $r$-th $a$ and $b$.
For every integer $n \ge 0$,
$$p_b(n+1)+nm=n(k+1+l)+mp_a(n+1)+k.$$

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5,
[proof of Theorem 57, p. 26](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=26),
with occurrence rank $n+1$. -/
public theorem pisa_letterPosition_false_succ {k l m : ℕ} {w : ℕ → Bool} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (fun x : Bool => if x then List.replicate k true ++ [false] ++
      List.replicate l true else List.replicate m true) w w) (n : ℕ) :
    letterPosition w false (n + 1) + n * m =
      n * (k + 1 + l) + letterPosition w true (n + 1) * m + k := by
  change IsSubstitutionImage (pisa k l m) w w at hfix
  have hinf := pisa_infinite_true hk hm hfix
  have hwj : w (Nat.nth (fun i => w i = true) n) = true := Nat.nth_mem_of_infinite hinf n
  have hcj := Nat.count_nth_of_infinite hinf n
  have hj : letterPosition w true (n + 1) = Nat.nth (fun i => w i = true) n := by
    simp [letterPosition]
  rw [hj]
  generalize Nat.nth (fun i => w i = true) n = j at hwj hcj
  have hlt : k < (pisa k l m (w j)).length := by
    rw [hwj, length_pisa_true]
    omega
  have hb : w ((img (pisa k l m) w j).length + k) = false :=
    (eq_false_iff_of_lt_length hfix j hlt).2 ⟨hwj, rfl⟩
  have hcount : Nat.count (fun i => w i = false) ((img (pisa k l m) w j).length + k) = n := by
    rw [Nat.count_add, count_false_length_img hfix, hcj,
      Nat.count_congr fun i hi => eq_false_iff_of_lt_length hfix j (hi.trans hlt),
      Nat.count_of_forall_not fun i hi => by omega, Nat.add_zero]
  have hpos : letterPosition w false (n + 1) = (img (pisa k l m) w j).length + k := by
    have := Nat.nth_count (p := fun i => w i = false) hb
    rw [hcount] at this
    simpa [letterPosition] using this
  have hsum := count_add_count (w := w) j
  rw [hcj] at hsum
  rw [hpos, length_img, hcj]
  generalize Nat.count (fun i => w i = false) j = c at hsum ⊢
  subst hsum
  ring

/-- **Relative position of the extended Pisa fixed point via the positions of $b$.** Let
$k \ge 1$, $l \ge 0$ and $m \ge 1$ be natural numbers, let $\sigma$ be the substitution
$a \mapsto a^k b a^l$, $b \mapsto a^m$, and let $w$ be a one-sided fixed point of $\sigma$ (so
$\sigma(w) = w$) that begins with $a$. Let $p_a(n)$ and $p_b(n)$ be the positions (counted from
$0$) of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then for
every $n \ge 1$,
$$r(n) = \frac{m - 1}{m}\,p_b(n) + \frac{k + l + 1 - m}{m}\,n + \frac{m - l - 1}{m}.$$

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 58
(`jis-2025-25.1.5-cor-58`). -/
public theorem pisa_relativePosition_of_letterPosition_b (k l m : ℕ) (hk : 1 ≤ k)
    (hm : 1 ≤ m) {w : ℕ → Bool}
        (hfix : IsSubstitutionImage (fun x : Bool => if x then List.replicate k true ++ [false] ++
        List.replicate l true else List.replicate m true) w w)
    (h₀ : w 0 = true) (n : ℕ) (hn : 1 ≤ n) :
    (relativePosition w n : ℚ) = (m - 1) / m * letterPosition w false n +
      (k + l + 1 - m) / m * n + (m - l - 1) / m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := pisa_letterPosition_false_succ hk hm hfix n
  have hq : (letterPosition w false (n + 1) : ℚ) + n * m =
      n * (k + 1 + l) + letterPosition w true (n + 1) * m + k := by
    exact_mod_cast h
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [relativePosition, Int.cast_sub, Int.cast_natCast]
  field_simp
  push_cast
  by_cases hfirst : n = 0
  · subst n
    have ha := letterPosition_one_of_head h₀
    simp only [ha, Nat.cast_zero, zero_mul, zero_add] at hq ⊢
    linear_combination hq
  · linear_combination hq

end MetaMathlibExt
