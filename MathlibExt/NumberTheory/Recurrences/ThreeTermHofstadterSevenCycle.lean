/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.GetD
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadter
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The seven-cycle of the padded three-term Hofstadter-like recurrence

Fox's seven-cycle lemma gives the terms through a residue-dependent endpoint. With padding
and the linear initial conditions `1, …, N` for `72 ≤ N`, the first 69 additional terms
are affine in `N`. The last three initialize the period-seven pattern at index `N + 67`,
which continues through the endpoint determined by `N % 7`.

## References

* Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
  Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4,
  Lemma 3, Theorem 2 (period-seven part, pp. 5–6), and Tables 1 and 2.
-/

namespace MetaMathlibExt
namespace threeTermHofstadter_sevenCycle

private def value (K L M lam mu k : ℤ) (r : ℕ) : ℤ :=
  [L + 7 * k + 7, M + 7 * k + 2, M + 7 * k + 4, 7, 2 * K + 2 * k + lam,
    2 * K + k + mu, K - 2].getD r 0

-- Only these parts of a computed prefix are ever read. In particular, no hypothesis
-- about the values of the arbitrary middle block is needed.
private structure Pattern (K L M lam mu : ℤ) (xs : Array ℤ) : Prop where
  linear (j : ℤ) : 1 ≤ j → j ≤ K → threeTermHofstadterLookup true xs j = some j
  six : threeTermHofstadterLookup true xs (K + 1) = some 6
  cycle (k : ℤ) (r : ℕ) : r < 7 → M - 3 ≤ M + 7 * k + r → M + 7 * k + r ≤ xs.size →
    threeTermHofstadterLookup true xs (M + 7 * k + r) = some (value K L M lam mu k r)

-- The endpoint ensures that the small linear lookup stays within 1,...,K, and that
-- subtracting a large term in positions 4 or 5 selects a padded zero.
private structure Bounds (K lam mu n k : ℤ) (r : ℕ) : Prop where
  small : r ≤ 2 → n ≤ 2 * K - 2
  prevLam : r = 0 → n ≤ 2 * K + 2 * (k - 1) + lam
  prevMu : r ≤ 1 → n ≤ 2 * K + (k - 1) + mu
  currLam : 5 ≤ r → n ≤ 2 * K + 2 * k + lam
  currMu : r = 6 → n ≤ 2 * K + k + mu

private theorem bounds {K M c lam mu k : ℤ} {γ r : ℕ} (hγ : γ ≤ 6) (hr : r < 7)
    (hM : M = 2 * K - 7 * c - γ + 5)
    (hlam : -2 * c + [2, 1, 4, 3, 2, 1, 0].getD γ 0 ≤ lam)
    (hmu : -c + [0, 0, 3, 2, 1, 0, -1].getD γ 0 ≤ mu)
    (hhi : M + 7 * k + r ≤ 2 * K + [-2, -2, 2, 1, 0, -1, -2].getD γ 0) :
    Bounds K lam mu (M + 7 * k + r) k r := by
  interval_cases γ <;>
    dsimp [List.getD, List.getElem?_cons_zero, Option.getD_some] at hlam hmu hhi <;>
    constructor <;> intro h <;> omega

private theorem next {K L M lam mu k : ℤ} {r : ℕ} {xs : Array ℤ}
    (p : Pattern K L M lam mu xs) (hK : 7 ≤ K) (hL : 0 ≤ L) (hM : M = K + L + 5)
    (hk : 0 ≤ k) (hr : r < 7) (hn : (xs.size : ℤ) + 1 = M + 7 * k + r)
    (b : Bounds K lam mu (M + 7 * k + r) k r) :
    threeTermHofstadterNext true xs = some (value K L M lam mu k r) := by
  obtain ⟨hsmall, hprevLam, hprevMu, hcurrLam, hcurrMu⟩ := b
  -- A shift back by i positions can cross into the preceding cycle. Euclidean division
  -- accounts for that crossing even at the first step, where the cycle number becomes -1.
  have back (i : ℤ) (hi : 1 ≤ i) (hlo : M - 3 ≤ M + 7 * k + r - i) :
      threeTermHofstadterLookup true xs (M + 7 * k + r - i) =
        some (value K L M lam mu (k + ((r : ℤ) - i) / 7) (((r : ℤ) - i) % 7).toNat) := by
    have he : M + 7 * k + r - i =
        M + 7 * (k + ((r : ℤ) - i) / 7) + ((((r : ℤ) - i) % 7).toNat : ℤ) := by omega
    rw [he]
    apply p.cycle <;> omega
  have zero (j : ℤ) (hj : j ≤ 0) : threeTermHofstadterLookup true xs j = some 0 := by
    simp [threeTermHofstadterLookup, hj]
  have six (j : ℤ) (hj : j = K + 1) : threeTermHofstadterLookup true xs j = some 6 := hj ▸ p.six
  have seven (j : ℤ) (hj : j = M + 7 * k + r - 7) (hlo : M - 3 ≤ j) :
      threeTermHofstadterLookup true xs j = some (value K L M lam mu (k - 1) r) := by
    rw [show j = M + 7 * (k - 1) + r by omega]
    exact p.cycle _ _ hr (by omega) (by omega)
  simp only [threeTermHofstadterNext, hn, back 1 (by decide) (by omega),
    back 2 (by decide) (by omega), back 3 (by decide) (by omega), Option.bind_some]
  -- The seven residue cases now read padded zeros, initial values, or the same
  -- position in the preceding cycle (when the subtracted term is 7).
  interval_cases r <;>
    dsimp [value, List.getD, List.getElem?_cons_zero, Option.getD_some] <;>
    simp (disch := omega) only [zero, p.linear, six, seven, Option.bind_some,
      Option.map_some, Option.some.injEq] <;>
    (try dsimp [value, List.getD, List.getElem?_cons_zero, Option.getD_some]) <;> omega

private theorem lookup_push (xs : Array ℤ) (v j : ℤ) :
    threeTermHofstadterLookup true (xs.push v) j =
      if j = (xs.size : ℤ) + 1 then some v else threeTermHofstadterLookup true xs j := by
  by_cases hj : j ≤ 0
  · simp [threeTermHofstadterLookup, hj, show j ≠ (xs.size : ℤ) + 1 by omega]
  · simp only [threeTermHofstadterLookup, hj, ite_false, Array.getElem?_push]
    simp only [show ((j - 1).toNat = xs.size) ↔ j = (xs.size : ℤ) + 1 by omega]

private theorem pattern_push {K L M lam mu k : ℤ} {r : ℕ} {xs : Array ℤ}
    (p : Pattern K L M lam mu xs) (hK : K + 1 ≤ xs.size)
    (hr : r < 7) (hn : (xs.size : ℤ) + 1 = M + 7 * k + r) :
    Pattern K L M lam mu (xs.push (value K L M lam mu k r)) := by
  constructor
  · intro j hj h
    simpa [lookup_push, show j ≠ (xs.size : ℤ) + 1 by omega] using p.linear j hj h
  · simpa [lookup_push, show K + 1 ≠ (xs.size : ℤ) + 1 by omega] using p.six
  · intro q s hs hlo hhi
    rw [lookup_push]
    split
    · have hq : q = k := by omega
      have hs' : s = r := by omega
      rw [hq, hs']
    · simp only [Array.size_push] at hhi
      exact p.cycle q s hs hlo (by omega)

private def seed (K : ℕ) (a : List ℤ) (lam mu : ℤ) : List ℤ :=
  (List.range K).map (fun i : ℕ => (i : ℤ) + 1) ++ [6] ++ a ++
    [2 * K + lam - 2, 2 * K + mu - 1, K - 2]

private theorem length_seed (K : ℕ) (a : List ℤ) (lam mu : ℤ) :
    (seed K a lam mu).length = K + a.length + 4 := by
  simp [seed]
  omega

private theorem pattern_seed (K : ℕ) (a : List ℤ) (lam mu : ℤ) :
    Pattern K a.length (K + (a.length : ℤ) + 5) lam mu (seed K a lam mu).toArray := by
  let front := (List.range K).map fun i : ℕ => (i : ℤ) + 1
  have hfront : front.length = K := by simp [front]
  have hlength : (front ++ [6] ++ a).length = K + a.length + 1 := by
    simp [hfront]
    omega
  constructor
  · intro j hj hK
    simp only [threeTermHofstadterLookup, show ¬j ≤ 0 by omega, ite_false, List.getElem?_toArray]
    change (front ++ [6] ++ a ++ _)[(j - 1).toNat]? = some j
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simp [hfront]; omega),
      List.getElem?_append_left (by omega)]
    rw [getElem?_pos front _ (by omega)]
    simp only [front, List.getElem_map, List.getElem_range, Option.some.injEq]
    omega
  · simp only [threeTermHofstadterLookup, show ¬((K : ℤ) + 1 ≤ 0) by omega, ite_false,
      add_sub_cancel_right, Int.toNat_natCast, List.getElem?_toArray]
    change (front ++ [6] ++ a ++ _)[K]? = some 6
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simp [hfront]),
      List.getElem?_append_right (by omega), hfront, Nat.sub_self]
    rfl
  · intro k r hr hlo hhi
    simp only [List.size_toArray, length_seed] at hhi
    have hk : k = -1 := by omega
    subst k
    have hr' : 4 ≤ r := by omega
    simp only [threeTermHofstadterLookup, show ¬((K : ℤ) + a.length + 5 + 7 * (-1) + r ≤ 0)
      by omega, ite_false, List.getElem?_toArray]
    change (front ++ [6] ++ a ++ _)[_]? = _
    rw [List.getElem?_append_right (by omega), hlength]
    rw [show ((K : ℤ) + a.length + 5 + 7 * (-1) + r - 1).toNat - (K + a.length + 1) =
      r - 4 by omega]
    interval_cases r <;>
      dsimp [value, List.getD, List.getElem?_cons_zero, Option.getD_some] <;> congr 1 <;> omega

private theorem extend {K L M lam mu last : ℤ}
    (hK : 7 ≤ K) (hL : 0 ≤ L) (hM : M = K + L + 5)
    (hb : ∀ (k : ℤ) (r : ℕ), r < 7 → M + 7 * k + r ≤ last →
      Bounds K lam mu (M + 7 * k + r) k r)
    (steps : ℕ) {xs : Array ℤ} (p : Pattern K L M lam mu xs)
    (hstart : M - 1 ≤ xs.size) (hend : (xs.size : ℤ) + steps ≤ last) :
    ∃ ys, threeTermHofstadterExtend true steps xs = some ys ∧
      ys.size = xs.size + steps ∧ Pattern K L M lam mu ys := by
  induction steps generalizing xs with
  | zero => exact ⟨xs, rfl, rfl, p⟩
  | succ steps ih =>
    let d := (xs.size : ℤ) + 1 - M
    let k := d / 7
    let r := (d % 7).toNat
    have hr : r < 7 := by dsimp [r]; omega
    have hk : 0 ≤ k := by dsimp [k, d]; omega
    have hn : (xs.size : ℤ) + 1 = M + 7 * k + r := by dsimp [r, k, d]; omega
    have hnext := next p hK hL hM hk hr hn (hb k r hr (by omega))
    have pp := pattern_push p (by omega) hr hn
    obtain ⟨ys, hext, hsize, pat⟩ := ih pp (by simp; omega) (by simp; omega)
    refine ⟨ys, ?_, ?_, pat⟩
    · simpa [threeTermHofstadterExtend, hnext] using hext
    · rw [Array.size_push] at hsize
      omega

end threeTermHofstadter_sevenCycle

open threeTermHofstadter_sevenCycle

/-- **Seven-cycle lemma for the three-term Hofstadter-like recurrence.** Let $K$, $c$ and
$\gamma$ be natural numbers with $K \ge 7$, $c \ge 1$, $\gamma \le 6$ and $7c + \gamma \le K$, and
put $L = K - 7c - \gamma$ and $M = K + L + 5$. For a tuple $(t_0, \dots, t_6)$ write
$(t_0, \dots, t_6)_\gamma$ for its entry $t_\gamma$. Let $\lambda$ and $\mu$ be integers with
$\lambda \ge -2c + (2, 1, 4, 3, 2, 1, 0)_\gamma$ and $\mu \ge -c + (0, 0, 3, 2, 1, 0, -1)_\gamma$,
and put $\nu = (-2, -2, 2, 1, 0, -1, -2)_\gamma$. Let $a_1, \dots, a_L$ be arbitrary integers and
let $B$ be the padded three-term Hofstadter-like sequence with initial conditions
$1, 2, \dots, K, 6, a_1, \dots, a_L, 2K + \lambda - 2, 2K + \mu - 1, K - 2$. Then for every
integer $k$ and every $r \in \{0, 1, \dots, 6\}$ with $M - 3 \le M + 7k + r \le 2K + \nu$, the
term $B(M + 7k + r)$ is defined, and these terms are $B(M + 7k) = L + 7k + 7$,
$B(M + 7k + 1) = M + 7k + 2$, $B(M + 7k + 2) = M + 7k + 4$, $B(M + 7k + 3) = 7$,
$B(M + 7k + 4) = 2K + 2k + \lambda$, $B(M + 7k + 5) = 2K + k + \mu$ and $B(M + 7k + 6) = K - 2$.

Source: Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4, Lemma 3
(`jis-2024-24.7.4-lem-3`). -/
public theorem threeTermHofstadter_sevenCycle {K c γ : ℕ} (hK : 7 ≤ K) (hc : 1 ≤ c)
    (hγ : γ ≤ 6) (hL : 7 * c + γ ≤ K) {lam mu : ℤ}
    (hlam : -2 * (c : ℤ) + [2, 1, 4, 3, 2, 1, 0].getD γ 0 ≤ lam)
    (hmu : -(c : ℤ) + [0, 0, 3, 2, 1, 0, -1].getD γ 0 ≤ mu)
    (a : List ℤ) (ha : a.length = K - 7 * c - γ) (k : ℤ) (r : ℕ) (hr : r < 7)
    (hlo : ((2 * K - 7 * c - γ + 5 : ℕ) : ℤ) - 3 ≤ (2 * K - 7 * c - γ + 5 : ℕ) + 7 * k + r)
    (hhi : ((2 * K - 7 * c - γ + 5 : ℕ) : ℤ) + 7 * k + r ≤
      2 * K + [-2, -2, 2, 1, 0, -1, -2].getD γ 0) :
    threeTermHofstadterTerm true
        ((List.range K).map (fun i : ℕ => (i : ℤ) + 1) ++ [6] ++ a ++
          [2 * K + lam - 2, 2 * K + mu - 1, K - 2])
        (((2 * K - 7 * c - γ + 5 : ℕ) : ℤ) + 7 * k + r).toNat =
      some ([((K - 7 * c - γ : ℕ) : ℤ) + 7 * k + 7, ((2 * K - 7 * c - γ + 5 : ℕ) : ℤ) + 7 * k + 2,
        ((2 * K - 7 * c - γ + 5 : ℕ) : ℤ) + 7 * k + 4, 7, 2 * K + 2 * k + lam, 2 * K + k + mu,
        K - 2].getD r 0) := by
  let L := K - 7 * c - γ
  let M := 2 * K - 7 * c - γ + 5
  let init := seed K a lam mu
  let n := ((M : ℤ) + 7 * k + r).toNat
  change threeTermHofstadterTerm true init n = some (value K L M lam mu k r)
  change (M : ℤ) - 3 ≤ M + 7 * k + r at hlo
  change (M : ℤ) + 7 * k + r ≤ _ at hhi
  have hML : (M : ℤ) = K + (L : ℤ) + 5 := by dsimp [M, L]; omega
  have hn : (n : ℤ) = M + 7 * k + r := by dsimp [n]; omega
  have hlen : init.length = K + L + 4 := by rw [length_seed, ha]
  have p : Pattern K L M lam mu init.toArray := by
    rw [hML, ← show a.length = L from ha]
    exact pattern_seed K a lam mu
  have hν : (-2 : ℤ) ≤ [-2, -2, 2, 1, 0, -1, -2].getD γ 0 := by
    interval_cases γ <;> decide
  have hseedEnd : (init.length : ℤ) ≤ 2 * K + [-2, -2, 2, 1, 0, -1, -2].getD γ 0 := by
    dsimp [L] at hlen
    omega
  have hb (q : ℤ) (s : ℕ) (hs : s < 7)
      (he : (M : ℤ) + 7 * q + s ≤ 2 * K + [-2, -2, 2, 1, 0, -1, -2].getD γ 0) :=
    bounds hγ hs (K := (K : ℤ)) (M := (M : ℤ)) (by dsimp [M]; omega) hlam hmu he
  obtain ⟨ys, hext, hsize, pat⟩ := extend (K := (K : ℤ)) (by omega) (by omega) hML hb
    (n - init.length) p (by rw [List.size_toArray]; omega) (by rw [List.size_toArray]; omega)
  simp only [threeTermHofstadterTerm, threeTermHofstadterPrefix, hext, Option.bind_some, hn]
  exact pat.cycle k r hr hlo (by simp at hsize; omega)

namespace threeTermHofstadter_sevenCycle

-- For offset d > 0, entry d - 1 gives the coefficients of the term at N + d.
-- This uses Fox's Tables 1 and 2, with offsets 49–54 computed from the recurrence
-- instead of repeating offsets 43–48 as in the printed Table 2.
private def startupCoeff (d : ℕ) : ℤ × ℤ :=
  [ (0, 6), (1, 1), (1, 2), (1, 3), (0, 9), (1, 4), (1, 5), (1, 6), (0, 12),
    (1, 7), (1, 8), (1, 9), (0, 15), (1, 10), (1, 11), (0, 17), (1, 13), (0, 18),
    (1, 13), (1, 15), (1, 16), (0, 22), (0, 21), (2, 11),
    (2, 5), (0, 9), (0, 18), (2, 20), (2, 23), (1, 9), (0, 22), (1, 30), (1, 35),
    (1, 13), (0, 27), (0, 36), (1, 37), (2, 10), (1, 4), (0, 39), (1, 38), (1, 44),
    (1, 8), (0, 42), (1, 40), (1, 47), (0, 16), (1, 39), (1, 47), (1, 27), (0, 40),
    (1, 39), (0, 55), (2, 24), (1, 16), (0, 46), (1, 49), (1, 60), (0, 25), (0, 38),
    (0, 58), (4, 51), (2, 14), (1, 4), (0, 61), (0, 71), (2, 63), (2, 2), (1, -2)
  ].getD (d - 1) (0, 0)

private def atN (N : ℤ) (p : ℤ × ℤ) : ℤ := p.1 * N + p.2

-- Affine inequalities valid at N = 72 remain valid if the slopes are ordered.
private theorem atN_le {N : ℤ} (hN : 72 ≤ N) {p q : ℤ × ℤ}
    (hs : p.1 ≤ q.1) (hb : atN 72 p ≤ atN 72 q) : atN N p ≤ atN N q := by
  unfold atN at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hN)]

-- Look up an affine index: it must lie in the padding, in the linear initial conditions,
-- or at a fixed positive offset that has already been computed.
private def startupRead (d : ℕ) (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if p.1 ≤ 0 ∧ atN 72 p ≤ 0 then some (0, 0)
  else if 0 ≤ p.1 ∧ 1 ≤ atN 72 p ∧ p.1 ≤ 1 ∧ atN 72 p ≤ 72 then some p
  else if p.1 = 1 ∧ 0 < p.2 ∧ p.2 ≤ d then some (startupCoeff p.2.toNat)
  else none

private def startupNext (d : ℕ) : Option (ℤ × ℤ) :=
  (startupRead d (1, d)).bind fun b₁ =>
  (startupRead d (1, (d : ℤ) - 1)).bind fun b₂ =>
  (startupRead d (1, (d : ℤ) - 2)).bind fun b₃ =>
  let n : ℤ := d + 1
  (startupRead d (1 - b₁.1, n - b₁.2)).bind fun v₁ =>
  (startupRead d (1 - b₂.1, n - b₂.2)).bind fun v₂ =>
  (startupRead d (1 - b₃.1, n - b₃.2)).map fun v₃ =>
    (v₁.1 + v₂.1 + v₃.1, v₁.2 + v₂.2 + v₃.2)

private theorem startupNext_eq {d : ℕ} (hd : d < 69) :
    startupNext d = some (startupCoeff (d + 1)) := by
  -- Each check uses only the coefficients and the lower bound, not the recurrence at a sample N.
  interval_cases d <;> decide

private structure Startup (N : ℕ) (xs : Array ℤ) : Prop where
  size : N ≤ xs.size
  linear (j : ℤ) : 1 ≤ j → j ≤ N → threeTermHofstadterLookup true xs j = some j
  offset (d : ℕ) : 0 < d → d ≤ 69 → N + d ≤ xs.size →
    threeTermHofstadterLookup true xs ((N : ℤ) + d) = some (atN N (startupCoeff d))

private theorem startup_seed (N : ℕ) :
    Startup N ((List.range N).map fun i : ℕ => (i : ℤ) + 1).toArray := by
  have hs : (((List.range N).map fun i : ℕ => (i : ℤ) + 1).toArray).size = N := by simp
  refine ⟨hs.ge, ?_, fun d hd _ h => by omega⟩
  intro j hj hN
  rw [threeTermHofstadterLookup_of_pos _ _ (by omega), getElem?_pos _ _ (by omega)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Option.some.injEq]
  omega

private theorem startupRead_sound {N d : ℕ} {xs : Array ℤ} (hN : 72 ≤ N) (p : Startup N xs)
    (hs : xs.size = N + d) (hd : d ≤ 69) {j v : ℤ × ℤ} (h : startupRead d j = some v) :
    threeTermHofstadterLookup true xs (atN N j) = some (atN N v) := by
  unfold startupRead at h
  split at h
  · rename_i hj
    cases h
    have hz : atN (N : ℤ) (0, 0) = 0 := by simp [atN]
    rw [hz]
    exact threeTermHofstadterLookup_true_of_nonpos xs
      (hz ▸ atN_le (N := N) (q := (0, 0)) (by omega) hj.1 hj.2)
  · split at h
    · rename_i hj
      cases h
      apply p.linear
      · simpa [atN] using atN_le (N := N) (p := (0, 1)) (by omega) hj.1 hj.2.1
      · simpa [atN] using atN_le (N := N) (q := (1, 0)) (by omega) hj.2.2.1 hj.2.2.2
    · split at h
      · rename_i hj
        cases h
        rw [show atN N j = (N : ℤ) + j.2.toNat by simp [atN, hj.1]; omega]
        exact p.offset _ (by omega) (by omega) (by omega)
      · cases h

private theorem next_of_startup {N : ℕ} {xs : Array ℤ} (hN : 72 ≤ N) (p : Startup N xs)
    (hd : xs.size < N + 69) :
    threeTermHofstadterNext true xs = some (atN N (startupCoeff (xs.size - N + 1))) := by
  let d := xs.size - N
  have hs : xs.size = N + d := by have := p.size; dsimp [d]; omega
  have h := startupNext_eq (d := d) (by omega)
  simp only [startupNext, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, v₁, hv₁, v₂, hv₂, v₃, hv₃, hv⟩ := h
  have read {j v : ℤ × ℤ} (h : startupRead d j = some v) :=
    startupRead_sound hN p hs (by omega) h
  have h₁ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 1) = some (atN N b₁) := by
    convert read hb₁ using 2
    simp [atN, hs]
  have h₂ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 2) = some (atN N b₂) := by
    convert read hb₂ using 2
    simp [atN, hs]
    omega
  have h₃ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 3) = some (atN N b₃) := by
    convert read hb₃ using 2
    simp [atN, hs]
    omega
  have hread (b v : ℤ × ℤ)
      (h : startupRead d (1 - b.1, (d : ℤ) + 1 - b.2) = some v) :
      threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - atN N b) = some (atN N v) := by
    have he : (xs.size : ℤ) + 1 - atN N b = atN N (1 - b.1, (d : ℤ) + 1 - b.2) := by
      simp only [hs, Nat.cast_add, atN]
      ring
    rw [he, read h]
  rw [threeTermHofstadterNext_eq _ _ h₁ h₂ h₃, hread _ _ hv₁, Option.bind_some,
    hread _ _ hv₂, Option.bind_some, hread _ _ hv₃, Option.map_some, ← hv]
  congr 1
  simp only [atN]
  ring

private theorem startup_push {N : ℕ} {xs : Array ℤ} (p : Startup N xs) :
    Startup N (xs.push (atN N (startupCoeff (xs.size - N + 1)))) := by
  have hs := p.size
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro j hj hj'
    simpa only [threeTermHofstadterLookup_push, show j ≠ (xs.size : ℤ) + 1 by omega,
      ite_false] using p.linear j hj hj'
  · intro d hd hd' h
    rw [threeTermHofstadterLookup_push]
    split
    · rw [show xs.size - N + 1 = d by omega]
    · exact p.offset d hd hd' (by simp at h; omega)

private theorem startup_cycle {N : ℕ} {xs : Array ℤ} (p : Startup N xs)
    (hsize : xs.size ≤ N + 69) (hsix : N + 1 ≤ xs.size) :
    Pattern N 65 ((N : ℤ) + 70) 65 3 xs := by
  refine ⟨p.linear, ?_, ?_⟩
  · simpa [atN, startupCoeff, List.getD_cons_zero] using p.offset 1 (by decide) (by decide) hsix
  · intro k r hr hlo hhi
    have hk : k = -1 := by omega
    subst k
    have hr' : 4 ≤ r := by omega
    rw [show (N : ℤ) + 70 + 7 * (-1) + r = (N : ℤ) + ((63 + r : ℕ) : ℤ) by omega,
      p.offset (63 + r) (by omega) (by omega) (by omega)]
    interval_cases r <;>
      dsimp [value, atN, startupCoeff, List.getD, List.getElem?_cons_zero, Option.getD_some] <;>
      congr 1 <;> omega

end threeTermHofstadter_sevenCycle

/-- **Period-seven pattern of the padded sequence from $1, \dots, N$.** Let $N \ge 72$ be a
natural number, and let $B$ be the sequence with $B(n) = 0$ for $n \le 0$ and $B(i) = i$ for
$1 \le i \le N$, continued by the recurrence $B(n) = B(n - B(n-1)) + B(n - B(n-2)) + B(n - B(n-3))$.
Let $\nu = -1, -2, -2, -2, 2, 1, 0$ according as $N \equiv 0, 1, 2, 3, 4, 5, 6 \pmod 7$. Then
for all natural numbers $k \ge 1$ and $r < 7$ with $N + 67 \le N + 7k + r \le 2N + \nu$, the
term $B(N + 7k + r)$ can be computed, and it equals $7k + 2$, $N + 7k + 2$, $N + 7k + 4$, $7$,
$2N + 2k + 45$, $2N + k - 7$ or $N - 2$ according as $r = 0, 1, 2, 3, 4, 5$ or $6$.

Source: Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4, Theorem 2
(`jis-2024-24.7.4-thm-2`). -/
public theorem threeTermHofstadter_padded_linear_period_seven {N : ℕ} (hN : 72 ≤ N)
    (k r : ℕ) (hk : 1 ≤ k) (hr : r < 7) (hlo : N + 67 ≤ N + 7 * k + r)
    (hhi : ((N + 7 * k + r : ℕ) : ℤ) ≤ 2 * N + [-1, -2, -2, -2, 2, 1, 0].getD (N % 7) 0) :
    threeTermHofstadterTerm true ((List.range N).map fun i : ℕ => (i : ℤ) + 1) (N + 7 * k + r) =
      some ([7 * k + 2, N + 7 * k + 2, N + 7 * k + 4, 7, 2 * N + 2 * k + 45, 2 * N + k - 7,
        N - 2].getD r 0 : ℤ) := by
  let q : ℤ := (k : ℤ) - 10
  let γ := (N - 65) % 7
  let c := (N - 65) / 7
  let last : ℤ := 2 * N + [-2, -2, 2, 1, 0, -1, -2].getD γ 0
  let t := N + 7 * k + r
  have hML : (N : ℤ) + 70 = N + 65 + 5 := by omega
  have hM : (N : ℤ) + 70 = 2 * N - 7 * (c : ℤ) - γ + 5 := by
    dsimp [c, γ]
    omega
  have hlast : (t : ℤ) ≤ last := by
    have hmod : N % 7 < 7 := Nat.mod_lt _ (by decide)
    have hγ : γ < 7 := Nat.mod_lt _ (by decide)
    have he : ([-1, -2, -2, -2, 2, 1, 0] : List ℤ).getD (N % 7) 0 =
        [-2, -2, 2, 1, 0, -1, -2].getD γ 0 := by
      have hg : γ = (N % 7 + 5) % 7 := by dsimp [γ]; omega
      rw [hg]
      interval_cases (N % 7) <;> decide
    simpa only [he] using hhi
  have hb (s : ℤ) (i : ℕ) (hi : i < 7) (he : (N : ℤ) + 70 + 7 * s + i ≤ last) :
      Bounds N 65 3 ((N : ℤ) + 70 + 7 * s + i) s i := by
    have hγ : γ ≤ 6 := by dsimp [γ]; omega
    apply bounds hγ hi hM _ _ he
    · interval_cases γ <;> dsimp [List.getD, List.getElem?_cons_zero, Option.getD_some] <;> omega
    · interval_cases γ <;> dsimp [List.getD, List.getElem?_cons_zero, Option.getD_some] <;> omega
  have hk0 : 0 ≤ (k : ℤ) := by exact_mod_cast (Nat.zero_le 1 |>.trans hk)
  have hidx : (t : ℤ) = (N : ℤ) + 70 + 7 * q + r := by dsimp [t, q]; omega
  have hv : value N 65 ((N : ℤ) + 70) 65 3 q r =
      ([7 * k + 2, N + 7 * k + 2, N + 7 * k + 4, 7, 2 * N + 2 * k + 45, 2 * N + k - 7,
        N - 2].getD r 0 : ℤ) := by
    interval_cases r <;>
      dsimp [value, q, List.getD, List.getElem?_cons_zero, Option.getD_some] <;> omega
  let P (xs : Array ℤ) : Prop := (Startup N xs ∧ xs.size < N + 69) ∨
    (N + 69 ≤ xs.size ∧ Pattern N 65 ((N : ℤ) + 70) 65 3 xs)
  apply threeTermHofstadterTerm_of_invariant (P := P)
  · exact Or.inl ⟨startup_seed N, by simp⟩
  · intro xs hp hxt
    rcases hp with ⟨p, hsmall⟩ | ⟨hbig, p⟩
    · refine ⟨_, next_of_startup hN p hsmall, ?_⟩
      have pp := startup_push p
      by_cases hs : xs.size + 1 < N + 69
      · exact Or.inl ⟨pp, by simpa using hs⟩
      · exact Or.inr ⟨by simp; omega, startup_cycle pp (by simp; omega) (by simp; omega)⟩
    · let d := (xs.size : ℤ) + 1 - ((N : ℤ) + 70)
      let s := d / 7
      let i := (d % 7).toNat
      have hi : i < 7 := by dsimp [i]; omega
      have hs : 0 ≤ s := by dsimp [s, d]; omega
      have hn : (xs.size : ℤ) + 1 = (N : ℤ) + 70 + 7 * s + i := by dsimp [i, s, d]; omega
      refine ⟨_, next p (by omega) (by decide) hML hs hi hn (hb s i hi (by omega)), ?_⟩
      exact Or.inr ⟨by simp; omega, pattern_push p (by omega) hi hn⟩
  · intro xs hp htx
    have p : Pattern N 65 ((N : ℤ) + 70) 65 3 xs := by
      rcases hp with ⟨p, hsmall⟩ | ⟨_, p⟩
      · exact startup_cycle p (by omega) (by omega)
      · exact p
    rw [hidx, ← hv]
    exact p.cycle q r hr (by omega) (by omega)

end MetaMathlibExt
