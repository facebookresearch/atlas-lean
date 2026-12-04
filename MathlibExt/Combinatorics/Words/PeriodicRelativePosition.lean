/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate

/-!
# Relative position differences of periodic binary words

Advancing by one block shifts the occurrence index of each letter by its count in the block.
At a common multiple of the two counts, the resulting position shifts are constant in the
occurrence index, so they cancel when taking successive differences of the relative position.

For an infinite binary word in which both letters occur infinitely often, the gaps between
successive `b`s are periodic exactly when the word is purely periodic after deleting its initial
run of `a`s. In one direction, a repeating block of gaps translates the set of `b` positions;
in the other, each period of the shortened word contributes a fixed number of occurrences.

If both letters occur infinitely often and the word starts with `a`, the reverse implication
uses the gaps between `a` positions: a period of those gaps shifts every `a` position by the
same amount. Because the first `a` is at zero, that shift is a period of the entire binary word.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36.
  Lemma 16 (p. 10) and Corollary 17 (p. 11) relate periods to occurrence and relative
  position gaps, and Lemma 19 (p. 11) treats the gaps after removing the initial run of `a`s.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

namespace relativePosition_diff_periodic_of_periodic

variable {w : ℕ → Bool} {q : ℕ} {α : Bool}

private theorem letterCount_pos (hper : Function.Periodic w q) (hq : 0 < q)
    (hα : {i | w i = α}.Infinite) : 0 < letterCount w α q := by
  obtain ⟨i, hi⟩ := hα.nonempty
  have hmod : w (i % q + (i / q) * q) = w (i % q) := hper.nat_mul (i / q) (i % q)
  rw [Nat.mul_comm (i / q) q, Nat.mod_add_div] at hmod
  rw [letterCount_eq_count]
  exact Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.mpr
    ⟨i % q, Nat.mod_lt i hq, hmod.symm.trans hi⟩)

private theorem letterPosition_add_count (hper : Function.Periodic w q)
    (hα : {i | w i = α}.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    letterPosition w α (n + letterCount w α q) = letterPosition w α n + q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let p := fun i => w i = α
  let j := Nat.nth p n
  -- `j` is occurrence `n + 1`, so exactly `n` occurrences precede it.
  have hj : p j := Nat.nth_mem_of_infinite hα _
  have hjcount : Nat.count p j = n := Nat.count_nth_of_infinite hα _
  have hshift : (fun i => p (q + i)) = p := by
    funext i
    simp only [p, Nat.add_comm q i, hper i]
  have hj' : p (q + j) := congrFun hshift j ▸ hj
  have hqcount : Nat.count p q = letterCount w α q := (letterCount_eq_count w α q).symm
  have hcount : Nat.count p (q + j) = n + letterCount w α q := by
    simp only [Nat.count_add, hshift, hjcount, hqcount]
    exact Nat.add_comm _ _
  rw [Nat.add_right_comm n 1, letterPosition_succ, letterPosition_succ]
  change Nat.nth p (n + letterCount w α q) = j + q
  rw [← hcount, Nat.nth_count hj', Nat.add_comm]

private theorem letterPosition_add_mul_count (hper : Function.Periodic w q)
    (hα : {i | w i = α}.Infinite) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    letterPosition w α (n + letterCount w α q * k) = letterPosition w α n + q * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, letterPosition_add_count hper hα (by omega), ih,
      Nat.mul_succ, Nat.add_assoc]

private theorem diff_period_of_period (hw : BothLettersInfinite w)
    (hper : Function.Periodic w q) (hq : 0 < q) :
    let L := Nat.lcm (letterCount w true q) (letterCount w false q)
    0 < L ∧ ∀ n, 1 ≤ n →
      relativePosition w (n + L + 1) - relativePosition w (n + L) =
        relativePosition w (n + 1) - relativePosition w n := by
  let a := letterCount w true q
  let b := letterCount w false q
  let L := Nat.lcm a b
  change 0 < L ∧ _
  have hinf := bothLettersInfinite_iff.mp hw
  refine ⟨Nat.lcm_pos (letterCount_pos hper hq (hinf true))
    (letterCount_pos hper hq (hinf false)), ?_⟩
  obtain ⟨ka, ha⟩ := Nat.dvd_lcm_left a b
  obtain ⟨kb, hb⟩ := Nat.dvd_lcm_right a b
  have ashift (n : ℕ) (hn : 1 ≤ n) :
      letterPosition w true (n + L) = letterPosition w true n + q * ka := by
    rw [show L = a * ka from ha]
    exact letterPosition_add_mul_count hper (hinf true) hn ka
  have bshift (n : ℕ) (hn : 1 ≤ n) :
      letterPosition w false (n + L) = letterPosition w false n + q * kb := by
    rw [show L = b * kb from hb]
    exact letterPosition_add_mul_count hper (hinf false) hn kb
  intro n hn
  have hn' : 1 ≤ n + 1 := by omega
  change relativePosition w (n + L + 1) - relativePosition w (n + L) =
    relativePosition w (n + 1) - relativePosition w n
  rw [show n + L + 1 = n + 1 + L by ac_rfl]
  simp only [relativePosition_eq_sub, ashift n hn, bshift n hn, ashift (n + 1) hn',
    bshift (n + 1) hn', Int.natCast_add]
  omega

private theorem letterCount_eq_count_of_prefix (w : ℕ → Bool) (α : Bool) (u : List Bool)
    (h : ∀ i < u.length, w i = u.getD i false) : letterCount w α u.length = u.count α := by
  induction u generalizing w with
  | nil => simp [letterCount_zero]
  | cons b u ih =>
    have h₀ : w 0 = b := h 0 (by simp)
    have hs (i : ℕ) (hi : i < u.length) : w (i + 1) = u.getD i false := by
      simpa only [List.getD_cons_succ] using h (i + 1) (Nat.succ_lt_succ hi)
    have htail := ih (fun i => w (i + 1)) hs
    simp only [letterCount_eq_count] at htail ⊢
    rw [List.length_cons, Nat.count_add', Nat.count_one, htail, h₀, List.count_cons]
    cases b <;> cases α <;> rfl

-- If the word has no `false` before `m`, deleting `m` leading `true`s shifts it by `m`.
private theorem iterate_deleteFirst_true_eq_shift {w : ℕ → Bool} {m : ℕ}
    (h : ∀ i < m, w i = true) :
    (fun v => deleteFirst v true)^[m] w = fun i => w (i + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      deleteFirst_of_head (by simpa only [Nat.zero_add] using h m (Nat.lt_succ_self m))]
    funext i
    congr 1
    omega

-- A repeated gap block translates the increasing enumeration of positions of a letter.
private theorem exists_pos_periodic_of_letterPosition_diff_periodic {v : ℕ → Bool} {α : Bool}
    {q : ℕ} (hq : 0 < q) (hv : {i | v i = α}.Infinite) (h₀ : v 0 = α)
    (h : ∀ n, 1 ≤ n → letterPosition v α (n + q + 1) - letterPosition v α (n + q) =
      letterPosition v α (n + 1) - letterPosition v α n) :
    ∃ t, 0 < t ∧ Function.Periodic v t := by
  let p : ℕ → Prop := fun i => v i = α
  let P := Nat.nth p
  have hP₀ : P 0 = 0 := Nat.nth_zero_of_zero h₀
  have hm : StrictMono P := Nat.nth_strictMono hv
  have hgap (k : ℕ) : P (k + q + 1) - P (k + q) = P (k + 1) - P k := by
    have hg := h (k + 1) (Nat.le_add_left 1 k)
    rw [Nat.add_right_comm k 1 q] at hg
    simpa only [letterPosition_succ, P, p] using hg
  have hshift (k : ℕ) : P (k + q) = P k + P q := by
    induction k with
    | zero => simp only [Nat.zero_add, hP₀]
    | succ k ih =>
      have hg := hgap k
      have hl : P (k + q) ≤ P (k + q + 1) := hm.monotone (Nat.le_succ (k + q))
      have hr : P k ≤ P (k + 1) := hm.monotone (Nat.le_succ k)
      change P (k + 1 + q) = P (k + 1) + P q
      rw [Nat.add_right_comm k 1 q]
      omega
  refine ⟨P q, hP₀ ▸ hm hq, fun i => ?_⟩
  have hletter : p (i + P q) ↔ p i := by
    constructor
    · intro hi
      have he : P (Nat.count p (i + P q)) = i + P q := Nat.nth_count hi
      have hq' : q ≤ Nat.count p (i + P q) := hm.le_iff_le.mp (by rw [he]; omega)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq'
      rw [hk, Nat.add_comm q k, hshift] at he
      have hi' : P k = i := Nat.add_right_cancel he
      rw [← hi']
      exact Nat.nth_mem_of_infinite hv k
    · intro hi
      rw [← Nat.nth_count hi, ← hshift]
      exact Nat.nth_mem_of_infinite hv _
  change (v (i + P q) = α ↔ v i = α) at hletter
  cases α <;> cases hi : v i <;> cases hj : v (i + P q) <;> simp_all

private theorem letterPosition_diff_period (hper : Function.Periodic w q)
    (hα : {i | w i = α}.Infinite) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition w α (n + letterCount w α q + 1) - letterPosition w α (n + letterCount w α q) =
      letterPosition w α (n + 1) - letterPosition w α n := by
  rw [Nat.add_right_comm n (letterCount w α q) 1,
    letterPosition_add_count hper hα (by omega : 1 ≤ n + 1),
    letterPosition_add_count hper hα hn, Nat.add_sub_add_right]

end relativePosition_diff_periodic_of_periodic

open relativePosition_diff_periodic_of_periodic in
/-- **Periodicity of the relative position differences.** Let $w = w_0 w_1 w_2 \cdots$ be an
infinite word over $\{a, b\}$ in which both letters occur infinitely often, let $p_a(n)$ and
$p_b(n)$ be the positions of the $n$-th $a$ and the $n$-th $b$ in $w$, let
$r(n) = p_b(n) - p_a(n)$, and let $\Delta r(n) = r(n + 1) - r(n)$. If $w$ is purely periodic
(there is $q > 0$ with $w_{i + q} = w_i$ for all $i \ge 0$), then there is $q > 0$ with
$\Delta r(n + q) = \Delta r(n)$ for all $n \ge 1$. Moreover, if $w = uuu\cdots$ for a nonempty
finite word $u$ containing $k$ letters $a$ and $j$ letters $b$, then
$\Delta r(n + \operatorname{lcm}(k, j)) = \Delta r(n)$ for all $n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 17
(`jis-2025-25.1.5-cor-17`). -/
public theorem relativePosition_diff_periodic_of_periodic {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    let dr := fun n => relativePosition w (n + 1) - relativePosition w n
    ((∃ q, 0 < q ∧ ∀ i, w (i + q) = w i) → ∃ q, 0 < q ∧ ∀ n, 1 ≤ n → dr (n + q) = dr n) ∧
      ∀ u : List Bool, 0 < u.length → (∀ i, w i = u.getD (i % u.length) false) →
        ∀ n, 1 ≤ n → dr (n + Nat.lcm (u.count true) (u.count false)) = dr n := by
  dsimp only
  constructor
  · rintro ⟨q, hq, hper⟩
    exact ⟨_, diff_period_of_period hw hper hq⟩
  · intro u hu h
    have hper : Function.Periodic w u.length := by
      intro i
      rw [h (i + u.length), Nat.add_mod_right, ← h i]
    have hcount (α : Bool) : letterCount w α u.length = u.count α :=
      letterCount_eq_count_of_prefix w α u fun i hi => by
        simpa only [Nat.mod_eq_of_lt hi] using h i
    have hdiff := (diff_period_of_period hw hper hu).2
    rwa [hcount true, hcount false] at hdiff

open relativePosition_diff_periodic_of_periodic in
/-- **Periodicity of the gaps between the $b$'s.** Let $w$ be an infinite binary word over the
letters $a$ and $b$ in which both letters occur infinitely often, let $p_b(n)$ be the position
(counting from $0$) of the $n$-th $b$ in $w$, and let $\Delta p_b(n) = p_b(n+1) - p_b(n)$. Let
$D_a$ delete the first $a$ of a word, and let $v = D_a^{p_b(1)}(w)$, the word $w$ with its initial
run of $a$'s deleted. Then there is $q > 0$ with $\Delta p_b(n + q) = \Delta p_b(n)$ for all
$n \ge 1$ if and only if there is $q > 0$ such that, for every $i \ge 0$, the letters of $v$ at
positions $i + q$ and $i$ are equal.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 19
(`jis-2025-25.1.5-lem-19`). -/
public theorem letterPosition_diff_periodic_iff_deleteFirst_periodic {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    (∃ q, 0 < q ∧ ∀ n, 1 ≤ n → letterPosition w false (n + q + 1) - letterPosition w false (n + q) =
        letterPosition w false (n + 1) - letterPosition w false n) ↔
      ∃ q, 0 < q ∧ ∀ i,
        (fun v => deleteFirst v true)^[letterPosition w false 1] w (i + q) =
          (fun v => deleteFirst v true)^[letterPosition w false 1] w i := by
  let m := letterPosition w false 1
  let p : ℕ → Prop := fun i => w i = false
  let v : ℕ → Bool := fun i => w (i + m)
  have hp := bothLettersInfinite_iff.mp hw false
  have hm : m = Nat.nth p 0 := letterPosition_succ w false 0
  have hmin {i : ℕ} (hi : p i) : m ≤ i := by
    rw [hm, ← Nat.nth_count hi]
    exact Nat.nth_monotone hp (Nat.zero_le _)
  have htrim : (fun v => deleteFirst v true)^[m] w = v := by
    apply iterate_deleteFirst_true_eq_shift
    intro i hi
    cases he : w i with
    | false => exact False.elim (hi.not_ge (hmin he))
    | true => rfl
  have hcover : {i | p i} ⊆ Set.range (fun i => i + m) := by
    intro i hi
    exact ⟨i - m, Nat.sub_add_cancel (hmin hi)⟩
  have hv : {i | v i = false}.Infinite := hp.preimage hcover
  have h₀ : v 0 = false := by
    simp only [v, Nat.zero_add, hm]
    exact Nat.nth_mem_of_infinite hp 0
  have hpos (n : ℕ) (hn : 1 ≤ n) :
      letterPosition v false n + m = letterPosition w false n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [letterPosition_succ]
    exact Nat.nth_comp_of_strictMono (p := p) (f := fun i => i + m)
      (fun _ _ h => Nat.add_lt_add_right h m) (fun _ hi => hcover hi) (fun hf => (hp hf).elim)
  have hgap (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      letterPosition w false a - letterPosition w false b =
        letterPosition v false a - letterPosition v false b := by
    rw [← hpos a ha, ← hpos b hb, Nat.add_sub_add_right]
  change _ ↔ ∃ q, 0 < q ∧ Function.Periodic ((fun v => deleteFirst v true)^[m] w) q
  rw [htrim]
  constructor
  · rintro ⟨q, hq, h⟩
    apply exists_pos_periodic_of_letterPosition_diff_periodic hq hv h₀
    intro n hn
    simpa (disch := omega) only [hgap] using h n hn
  · rintro ⟨q, hq, h⟩
    refine ⟨letterCount v false q, letterCount_pos h hq hv, fun n hn => ?_⟩
    simp (disch := omega) only [hgap]
    exact letterPosition_diff_period h hv n hn

open relativePosition_diff_periodic_of_periodic in
/-- **Periodicity of a word and of the gaps between occurrences of its letters.** Let
$w = w_0 w_1 w_2 \cdots$ be an infinite binary word over $\{a, b\}$ that starts with $a$ and in
which both letters occur infinitely often. Let $p_\alpha(n)$ be the position (counted from $0$)
of the $n$-th occurrence of the letter $\alpha$ in $w$, and $\Delta p_\alpha(n) =
p_\alpha(n+1) - p_\alpha(n)$. Call a sequence $s$ periodic if there is $q > 0$ with
$s(n + q) = s(n)$ for all $n \ge 1$. The following are equivalent: $w$ is periodic, that is,
$w_{i+q} = w_i$ for some $q > 0$ and all $i \ge 0$; $\Delta p_a$ is periodic; $\Delta p_a$ and
$\Delta p_b$ are both periodic. Moreover, if $w = u^\omega$ for a nonempty finite word $u$ with
$k$ letters $a$ and $j$ letters $b$, then $\Delta p_a(n + k) = \Delta p_a(n)$ and
$\Delta p_b(n + j) = \Delta p_b(n)$ for all $n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 16
(`jis-2025-25.1.5-lem-16`). -/
public theorem periodic_iff_letterPosition_diff_periodic {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    let dpa := fun n => letterPosition w true (n + 1) - letterPosition w true n
    let dpb := fun n => letterPosition w false (n + 1) - letterPosition w false n
    let Per := fun f : ℕ → ℕ => ∃ q, 0 < q ∧ ∀ n, 1 ≤ n → f (n + q) = f n
    ((∃ q, 0 < q ∧ ∀ i, w (i + q) = w i) ↔ Per dpa) ∧ (Per dpa ↔ Per dpa ∧ Per dpb) ∧
      ∀ u : List Bool, 0 < u.length → (∀ i, w i = u.getD (i % u.length) false) →
        (∀ n, 1 ≤ n → dpa (n + u.count true) = dpa n) ∧
          ∀ n, 1 ≤ n → dpb (n + u.count false) = dpb n := by
  dsimp only
  have hInf := bothLettersInfinite_iff.mp hw
  have forward (α : Bool) (h : ∃ q, 0 < q ∧ ∀ i, w (i + q) = w i) :
      ∃ q, 0 < q ∧ ∀ n, 1 ≤ n →
        letterPosition w α (n + q + 1) - letterPosition w α (n + q) =
          letterPosition w α (n + 1) - letterPosition w α n := by
    obtain ⟨q, hq, hper⟩ := h
    exact ⟨_, letterCount_pos hper hq (hInf α), letterPosition_diff_period hper (hInf α)⟩
  have backward (h : ∃ q, 0 < q ∧ ∀ n, 1 ≤ n →
      letterPosition w true (n + q + 1) - letterPosition w true (n + q) =
        letterPosition w true (n + 1) - letterPosition w true n) :
      ∃ q, 0 < q ∧ ∀ i, w (i + q) = w i := by
    obtain ⟨q, hq, hgap⟩ := h
    exact exists_pos_periodic_of_letterPosition_diff_periodic hq (hInf true) h₀ hgap
  refine ⟨⟨forward true, backward⟩, ⟨fun h => ⟨h, forward false (backward h)⟩, And.left⟩, ?_⟩
  · intro u _ hu
    have hper : Function.Periodic w u.length := by
      intro i
      rw [hu (i + u.length), Nat.add_mod_right, ← hu i]
    have hc (α : Bool) : letterCount w α u.length = u.count α :=
      letterCount_eq_count_of_prefix w α u fun i hi => by
        simpa only [Nat.mod_eq_of_lt hi] using hu i
    exact ⟨hc true ▸ letterPosition_diff_period hper (hInf true),
      hc false ▸ letterPosition_diff_period hper (hInf false)⟩

end MetaMathlibExt
