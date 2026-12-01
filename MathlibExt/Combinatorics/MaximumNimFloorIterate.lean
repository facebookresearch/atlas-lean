/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import MathlibExt.Combinatorics.MaximumNimJosephus
import MathlibExt.Combinatorics.MaximumNimFloorNonmultiple
import MathlibExt.Combinatorics.MaximumNimFloorReduction

/-!
# Iterating the floor reduction in Maximum Nim

Let $G$ be the Grundy number for the rule $x \mapsto \lfloor x/k \rfloor$ and let
$F(x) = \lfloor (k-1)x/k \rfloor$. If $k=nt+h$ with $t\ge 1$, $1\le h\le n$ and
$1\le i\le n$, then $G(nk-i)=G(F^t(nk-i))=G(n(k-t)-i)$.

For $s<t$, the pile $n(k-s)-i=nk-(ns+i)$ lies strictly between $(n-1)k$ and $nk$.
Thus $F$ subtracts exactly $n$ stones and preserves the Grundy number at each of these steps.
After $t$ steps the pile is $(n-1)k+h-i$. At $i=h$ it is a multiple of $k$, so the
nonmultiple argument cannot take another step there. If $1\le i\le h-1$, the pile is still
strictly between $(n-1)k$ and $nk$. One more step subtracts $n$ stones and preserves the Grundy
number, giving $G(nk-i)=G(F^{t+1}(nk-i))=G((n-1)k-(n-h+i))$.

## References

* Shoei Takahashi, Hikaru Manabe and Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
  INTEGERS 24 (2024), Article G5, Lemma 5(ii.2) and (ii.3), pp. 5–7, equations (4)–(11)
  (<https://math.colgate.edu/~integers/yg5/yg5.pdf>).
-/

namespace MetaMathlibExt

-- Before the endpoint, `r = n*s+i` lies in `(0,k)`, so `(n*k-r)/k = n-1`.
private theorem floorStep (k n s i : ℕ) (hk : 2 ≤ k) (hn : 0 < n) (hi : 0 < i)
    (hr : n * s + i < k) (hnd : ¬k ∣ n * (k - s) - i) :
    (k - 1) * (n * (k - s) - i) / k = n * (k - (s + 1)) - i := by
  have hq : (n * k - (n * s + i)) / k = n - 1 := by
    obtain ⟨d, hd⟩ : ∃ d, n * s + i = d + 1 := ⟨n * s + i - 1, by omega⟩
    have hkn := Nat.le_mul_of_pos_right k hn
    rw [hd, Nat.mul_comm n k, Nat.mul_sub_div d k n (by omega), Nat.div_eq_of_lt (by omega)]
  rw [← maximumNim_sub_div_sub_one_eq _ _ hk hnd, Nat.mul_sub n k s, Nat.sub_sub (n * k), hq,
    Nat.mul_sub, Nat.mul_succ]
  omega

-- Keep the pile after the t-th step as well as its Grundy value, so the next step can reuse it.
private theorem floorOrbit (k n t h i : ℕ)
    (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hdecomp : k = n * t + h) (hhn : h ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    let F := fun x => (k - 1) * x / k
    Nat.iterate F t (n * k - i) = n * (k - t) - i ∧
      maximumNimGrundy (· / k) (n * k - i) =
        maximumNimGrundy (· / k) (Nat.iterate F t (n * k - i)) := by
  intro F
  let G := maximumNimGrundy (· / k)
  have hn : 0 < n := hi.trans hin
  have hk : 2 ≤ k := by
    have := Nat.le_mul_of_pos_right n ht
    omega
  have nonmultiple (s : ℕ) (hs : s < t) :=
    maximumNim_not_dvd_mul_sub_of_lt k n t h s i hh hdecomp hhn hs hi hin
  have step (s : ℕ) (hs : s < t) : F (n * (k - s) - i) = n * (k - (s + 1)) - i := by
    refine floorStep k n s i hk hn hi ?_ (nonmultiple s hs)
    have bound := Nat.mul_le_mul_left n hs
    rw [Nat.mul_succ] at bound
    omega
  have orbit (s : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
      Nat.iterate F s (n * k - i) = n * (k - s) - i ∧
        G (n * k - i) = G (Nat.iterate F s (n * k - i)) := by
    induction s, hs using Nat.le_induction with
    | base =>
      rw [Function.iterate_one]
      exact ⟨by simpa only [Nat.sub_zero, Nat.zero_add] using step 0 ht,
        (maximumNimGrundy_mul_sub_eq_F_eq_pred k n t h i ht hh hdecomp hhn hi hin).1⟩
    | succ s _ ih =>
      obtain ⟨hpile, hG⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', hpile]
      rw [hpile] at hG
      exact ⟨step s hst, hG.trans (maximumNimGrundy_eq_F_of_not_dvd k _ hk (nonmultiple s hst))⟩
  exact orbit t ht le_rfl

/-- **Floor-rule Maximum Nim: t-step Grundy reduction when k = nt + h.** Let $n$, $t$, $h$ be
natural numbers with $t \ge 1$ and $1 \le h \le n$, and let $k = nt + h$. Write $G(x)$ for the
Grundy number of a pile of $x$ stones in Maximum Nim with rule function
$f(y) = \lfloor y/k \rfloor$, let $F(x) = \lfloor (k-1)x/k \rfloor$, and let $F^t$ be the $t$-fold
iterate of $F$. Then for every natural number $i$ with $1 \le i \le n$,
$$G(nk - i) = G(F^t(nk - i)) = G(n(k - t) - i).$$

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 5(ii.2) (`integers-2024-G5-lem-5`). -/
public theorem maximumNimGrundy_mul_sub_eq_iterate_F (k n t h i : ℕ)
    (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hdecomp : k = n * t + h) (hhn : h ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    let F := fun x => (k - 1) * x / k
    maximumNimGrundy (· / k) (n * k - i) =
        maximumNimGrundy (· / k) (Nat.iterate F t (n * k - i)) ∧
      maximumNimGrundy (· / k) (Nat.iterate F t (n * k - i)) =
        maximumNimGrundy (· / k) (n * (k - t) - i) := by
  intro F
  obtain ⟨hpile, hG⟩ := floorOrbit k n t h i ht hh hdecomp hhn hi hin
  exact ⟨hG, congrArg (maximumNimGrundy (· / k)) hpile⟩

/-- **Floor-rule Maximum Nim: (t+1)-step Grundy reduction when k = nt + h.** Let $n$, $t$, $h$ be
natural numbers with $t \ge 1$ and $1 \le h \le n$, and let $k = nt + h$. Write $G(x)$ for the
Grundy number of a pile of $x$ stones in Maximum Nim with rule function
$f(y) = \lfloor y/k \rfloor$, let $F(x) = \lfloor (k-1)x/k \rfloor$, and let $F^{t+1}$ be the
$(t+1)$-fold iterate of $F$. Then for every natural number $i$ with $1 \le i \le h - 1$,
$$G(nk - i) = G(F^{t+1}(nk - i)) = G((n - 1)k - (n - h + i)).$$

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 5(ii.3) (`integers-2024-G5-lem-5`). -/
public theorem maximumNimGrundy_mul_sub_eq_succ_iterate_F (k n t h i : ℕ)
    (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hdecomp : k = n * t + h) (hhn : h ≤ n) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    let F := fun x => (k - 1) * x / k
    maximumNimGrundy (· / k) (n * k - i) =
        maximumNimGrundy (· / k) (Nat.iterate F (t + 1) (n * k - i)) ∧
      maximumNimGrundy (· / k) (Nat.iterate F (t + 1) (n * k - i)) =
        maximumNimGrundy (· / k) ((n - 1) * k - (n - h + i)) := by
  intro F
  let G := maximumNimGrundy (· / k)
  have hin : i ≤ n := by omega
  have hk : 2 ≤ k := by
    have := Nat.le_mul_of_pos_right n ht
    omega
  obtain ⟨hpile, hG⟩ := floorOrbit k n t h i ht hh hdecomp hhn hi hin
  change (Nat.iterate F t (n * k - i) = n * (k - t) - i) at hpile
  change G (n * k - i) = G (Nat.iterate F t (n * k - i)) at hG
  rw [hpile] at hG
  have hnd := maximumNim_not_dvd_mul_sub_of_ne k n t h i ht hh hdecomp hhn hi hin (by omega)
  have hnext : F (n * (k - t) - i) = (n - 1) * k - (n - h + i) := by
    change (k - 1) * (n * (k - t) - i) / k = _
    rw [floorStep k n t i hk (hi.trans hin) hi (by omega) hnd,
      Nat.mul_sub n k (t + 1), Nat.mul_succ n t, Nat.sub_mul n 1 k, one_mul]
    omega
  rw [Function.iterate_succ_apply', hpile]
  exact ⟨hG.trans (maximumNimGrundy_eq_F_of_not_dvd k _ hk hnd), congrArg G hnext⟩

end MetaMathlibExt
