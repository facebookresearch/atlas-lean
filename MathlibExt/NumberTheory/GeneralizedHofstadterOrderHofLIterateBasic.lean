/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import Mathlib.Order.Iterate
import Mathlib.Tactic.Ring

/-!
# Basic properties of the iterates of the Hofstadter image length

This module proves the substitution-length identity, successor formula, initial values,
recurrence, and strict growth properties of the iterates of `hofL`. For $k ≥ 1$ it also
compares $L_{k+1}^{j+1}(1)$ with $L_k^j(1)$ for every $j ≥ 0$.

## References

* Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
  Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
  pp. 1–26, Proposition 2.3 (p. 8) and Lemma 7.6 (pp. 21–22).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

private theorem prefix_one (k : ℕ) : hofPrefix k 1 = [k] := by
  simp [hofPrefix_eq_map, hofWord, hofGrow, hofGrowAux]

private theorem iterate_length (k j n : ℕ) :
    (hofL k)^[j] n = ((hofTauList k)^[j] (hofPrefix k n)).length := by
  induction j with
  | zero => simp [hofPrefix_eq_map]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    change (hofTauList k (hofPrefix k _)).length = _
    exact congrArg (fun w => (hofTauList k w).length)
      (hofCount_one_succ_le.iterate_prefix (k := k) (j := j) (n := n)).symm

private theorem iterate_zero (k j : ℕ) : (hofL k)^[j] 0 = 0 := by
  rw [iterate_length]
  exact hofCount_one_succ_le.image_zero k j

private theorem iterate_succ (k j n : ℕ) :
    (hofL k)^[j] (n + 1) =
      (hofL k)^[j] n + ((hofTauList k)^[j] [hofWord k n]).length := by
  rw [iterate_length, iterate_length]
  exact hofCount_one_succ_le.image_succ k j n

private theorem hofL_strictMono (k : ℕ) : StrictMono (hofL k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : hofL k (n + 1) = hofL k n + (hofTau k (hofWord k n)).length := by
    simpa [hofTauList] using iterate_succ k 1 n
  have hpos := one_le_length_hofTau k (hofWord k n)
  omega

private theorem lt_hofL (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : n < hofL k n := by
  have h := (hofL_strictMono k).add_le_nat (n - 1) 1
  have h₁ : hofL k 1 = 2 := by simp [hofL, prefix_one, hofTauList, hofTau]
  rw [h₁, Nat.sub_add_cancel hn] at h
  omega

/-- **Basic properties of the iterates of $L_k$.** Let $k \ge 1$, let $x_k$ be the fixed point of
the substitution $\tau_k$, with letters $x_k[0], x_k[1], \dots$ and prefixes
$x_k[0:n) = x_k[0] \cdots x_k[n-1]$, let $L_k(n) = |\tau_k(x_k[0:n))|$, and write $f^j$ for the
$j$-fold iterate of a map $f$ (so $f^0$ is the identity). Then for every $j \ge 0$:
(1) $L_k^j(n) = |\tau_k^j(x_k[0:n))|$ for every $n$;
(2) $L_k^j(0) = 0$, and $L_k^j(n+1) = L_k^j(n) + |\tau_k^j(x_k[n])|$ for every $n$;
(3) $L_k^j(1) = j + 1$ if $j \le k$, and $L_k^j(1) = L_k^{j-1}(1) + L_k^{j-k}(1)$ if $j \ge k$;
(4) $n \mapsto L_k^j(n)$ is strictly increasing;
(5) $L_k^j(n) \ge n$ for every $n$, with equality if and only if $j = 0$ or $n = 0$;
(6) for every $n \ge 1$, the sequence $i \mapsto L_k^i(n)$ is strictly increasing.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 2.3 (`jis-2026-26.3.3-prop-4`). -/
public theorem hofL_iterate_basic {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (∀ n, (hofL k)^[j] n = ((hofTauList k)^[j] (hofPrefix k n)).length) ∧
      (hofL k)^[j] 0 = 0 ∧
      (∀ n, (hofL k)^[j] (n + 1) =
        (hofL k)^[j] n + ((hofTauList k)^[j] [hofWord k n]).length) ∧
      (j ≤ k → (hofL k)^[j] 1 = j + 1) ∧
      (k ≤ j → (hofL k)^[j] 1 = (hofL k)^[j - 1] 1 + (hofL k)^[j - k] 1) ∧
      StrictMono (hofL k)^[j] ∧
      (∀ n, n ≤ (hofL k)^[j] n ∧ ((hofL k)^[j] n = n ↔ j = 0 ∨ n = 0)) ∧
      (∀ n, 1 ≤ n → StrictMono fun i => (hofL k)^[i] n)
    := by
  refine ⟨iterate_length k j, iterate_zero k j, iterate_succ k j, ?_, ?_,
    (hofL_strictMono k).iterate j, ?_,
    fun n hn => StrictMono.strictMono_iterate_of_lt_map (hofL_strictMono k) (lt_hofL k hn)⟩
  · intro hj
    rw [iterate_length, prefix_one, (hofTauList_iterate_self hk j).1 hj, List.length_cons,
      List.length_range']
  · intro hj
    rw [iterate_length, prefix_one, (hofTauList_iterate_self hk j).2 hj, List.length_append,
      iterate_length, iterate_length, prefix_one]
  · intro n
    refine ⟨(by
      simpa only [iterate_zero, Nat.add_zero] using
        ((hofL_strictMono k).iterate j).add_le_nat n 0), ?_⟩
    constructor
    · intro he
      by_contra! h
      have hlt : n < (hofL k)^[j] n :=
        StrictMono.strictMono_iterate_of_lt_map (hofL_strictMono k) (lt_hofL k (by omega))
          (by omega : 0 < j)
      exact (Nat.ne_of_lt hlt) he.symm
    · rintro (rfl | rfl)
      · rfl
      · exact iterate_zero k j

/-- **Comparing $L_{k+1}^{j+1}(1)$ with $L_k^j(1)$.** Let $x_k[0]\,x_k[1] \cdots$ be the fixed
point, beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every
other letter $i$ to $i + 1$, let $L_k(n)$ be the length of the word
$\tau_k(x_k[0] \cdots x_k[n-1])$, and write $L_k^j$ for the $j$-fold iterate of $L_k$. Let
$k \ge 1$, and take differences in $\mathbb{Z}$. Then $L_{k+1}^{j+1}(1) - L_k^j(1) = 1$ for
every $j \le 2k$; $2\bigl(L_{k+1}^{j+1}(1) - L_k^j(1)\bigr) = -(j - 2k - 1)(j - 2k + 2)$ for
every $j$ with $2k \le j \le 3k$; $L_{k+1}^{2k+2}(1) = L_k^{2k+1}(1)$; and
$L_{k+1}^{j+1}(1) < L_k^j(1)$ for every $j \ge 2k + 2$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Lemma 7.6 (p. 21) (`jis-2026-26.3.3-lem-24`). -/
public theorem hofL_iterate_one_succ_sub {k : ℕ} (hk : 1 ≤ k) :
    (∀ j, j ≤ 2 * k → ((hofL (k + 1))^[j + 1] 1 : ℤ) - (hofL k)^[j] 1 = 1) ∧
      (∀ j, 2 * k ≤ j → j ≤ 3 * k →
        2 * (((hofL (k + 1))^[j + 1] 1 : ℤ) - (hofL k)^[j] 1) =
          -(((j : ℤ) - 2 * k - 1) * ((j : ℤ) - 2 * k + 2))) ∧
      (hofL (k + 1))^[2 * k + 2] 1 = (hofL k)^[2 * k + 1] 1 ∧
      (∀ j, 2 * k + 2 ≤ j → (hofL (k + 1))^[j + 1] 1 < (hofL k)^[j] 1)
    := by
  let L (m j : ℕ) : ℤ := (hofL m)^[j] 1
  let D (j : ℕ) : ℤ := L (k + 1) (j + 1) - L k j
  have initial (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) : L m j = (j : ℤ) + 1 := by
    dsimp [L]
    exact_mod_cast (hofL_iterate_basic hm j).2.2.2.1 hj
  have recurrence (m j : ℕ) (hm : 1 ≤ m) (hj : m ≤ j) :
      L m j = L m (j - 1) + L m (j - m) := by
    dsimp [L]
    exact_mod_cast (hofL_iterate_basic hm j).2.2.2.2.1 hj
  have step (j : ℕ) (hj : k ≤ j) :
      D (j + 1) = D j + (L (k + 1) (j + 1 - k) - L k (j + 1 - k)) := by
    dsimp only [D]
    rw [recurrence (k + 1) (j + 1 + 1) (by omega) (by omega),
      recurrence k (j + 1) hk (by omega),
      show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
      show j + 1 + 1 - (k + 1) = j + 1 - k by omega]
    omega
  have plateau (j : ℕ) (hj : j ≤ 2 * k) : D j = 1 := by
    induction j with
    | zero =>
      simp only [D, initial (k + 1) 1 (by omega) (by omega), initial k 0 hk (by omega)]
      decide
    | succ j ih =>
      by_cases h : j + 1 ≤ k
      · dsimp only [D]
        rw [initial (k + 1) (j + 1 + 1) (by omega) (by omega), initial k (j + 1) hk h]
        omega
      · rw [step j (by omega), ih (by omega),
          initial (k + 1) (j + 1 - k) (by omega) (by omega),
          initial k (j + 1 - k) hk (by omega)]
        omega
  have step₂ (j : ℕ) (hj : 2 * k ≤ j) :
      D (j + 1) = D j + D (j - k) - L k (j + 1 - 2 * k) := by
    have shift : D (j - k) = L (k + 1) (j + 1 - k) - L k (j - k) := by
      dsimp only [D]
      rw [show j - k + 1 = j + 1 - k by omega]
    rw [step j (by omega), recurrence k (j + 1 - k) hk (by omega),
      show j + 1 - k - 1 = j - k by omega, show j + 1 - k - k = j + 1 - 2 * k by omega,
      shift]
    omega
  have quadratic (j : ℕ) (hj : 2 * k ≤ j) (hj' : j ≤ 3 * k) :
      2 * D j = -(((j : ℤ) - 2 * k - 1) * ((j : ℤ) - 2 * k + 2)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j + 1 = 2 * k
      · rw [h, plateau _ le_rfl]
        push_cast
        ring
      · have hj₂ : 2 * k ≤ j := by omega
        have hc : ((j + 1 - 2 * k : ℕ) : ℤ) = (j : ℤ) + 1 - 2 * k := by omega
        rw [step₂ j hj₂, plateau (j - k) (by omega), initial k _ hk (by omega), hc]
        calc
          _ = 2 * D j - 2 * ((j : ℤ) + 1 - 2 * k) := by ring
          _ = _ := by rw [ih hj₂ (by omega)]; push_cast; ring
  have cross : D (2 * k + 1) = 0 := by
    have h := quadratic (2 * k + 1) (by omega) (by omega)
    have hc : (((2 * k + 1 : ℕ) : ℤ) - 2 * k - 1) = 0 := by omega
    rw [hc, zero_mul, neg_zero] at h
    omega
  have strict_step (j : ℕ) (hj : 2 * k ≤ j) (hD : D (j - k) ≤ 1) : D (j + 1) < D j := by
    have hmono := (hofL_iterate_basic hk 1).2.2.2.2.2.2.2 1 le_rfl
    have hL : L k 1 ≤ L k (j + 1 - 2 * k) := by
      dsimp [L]
      exact_mod_cast hmono.monotone (show 1 ≤ j + 1 - 2 * k by omega)
    rw [initial k 1 hk hk] at hL
    rw [step₂ j hj]
    omega
  have bound (j : ℕ) : D j ≤ 1 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j ≤ 2 * k
      · rw [plateau j hj]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        apply le_trans (le_of_lt (strict_step i (by omega) (ih (i - k) (by omega))))
        exact ih i (by omega)
  refine ⟨plateau, quadratic, ?_, ?_⟩
  · have heq : L (k + 1) (2 * k + 1 + 1) = L k (2 * k + 1) := sub_eq_zero.mp cross
    dsimp [L] at heq
    exact_mod_cast heq
  · intro j hj
    have tail (n : ℕ) : D (2 * k + 1 + n) ≤ 0 := by
      induction n with
      | zero => simpa using cross.le
      | succ n ih =>
        exact (strict_step (2 * k + 1 + n) (by omega) (bound _)).le.trans ih
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hi : 2 * k + 1 + (i - (2 * k + 1)) = i := by omega
    have hle := tail (i - (2 * k + 1))
    rw [hi] at hle
    have hlt : L (k + 1) (i + 1 + 1) < L k (i + 1) :=
      sub_neg.mp ((strict_step i (by omega) (bound _)).trans_le hle)
    dsimp [L] at hlt
    exact_mod_cast hlt

/-- **Points where $L_k^j$ exceeds $L_{k+1}^{j+1}$.** Let $x_k[0]\,x_k[1] \cdots$ be the fixed
point, beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every
other letter $i$ to $i + 1$, let $L_k(n)$ be the length of the word
$\tau_k(x_k[0] \cdots x_k[n-1])$, and write $L_k^j$ for the $j$-fold iterate of $L_k$. Let
$k \ge 1$. Then $L_{k+1}^{j+1}(2k + 3 - j) < L_k^j(2k + 3 - j)$ for every $j$ with
$k + 2 \le j \le 2k + 2$, and $L_{k+1}^{j+1}(1) < L_k^j(1)$ for every $j \ge 2k + 2$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Lemma 7.7 (p. 22; legacy ATLAS source identifier `jis-2026-26.3.3-lem-25`). -/
public theorem hofL_iterate_witness_gt {k : ℕ} (hk : 1 ≤ k) :
    (∀ j, k + 2 ≤ j → j ≤ 2 * k + 2 →
      (hofL (k + 1))^[j + 1] (2 * k + 3 - j) < (hofL k)^[j] (2 * k + 3 - j)) ∧
      (∀ j, 2 * k + 2 ≤ j → (hofL (k + 1))^[j + 1] 1 < (hofL k)^[j] 1) := by
  have hlate := (hofL_iterate_one_succ_sub hk).2.2.2
  refine ⟨?_, hlate⟩
  intro j hjlo hjhi
  let n := 2 * k + 3 - j
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hp : n - 1 ≤ k := by dsimp [n]; omega
  -- For either order, the witness is the value of the (n - 1)st iterate at one.
  have shift (m r : ℕ) (hm : 1 ≤ m) (hpm : n - 1 ≤ m) :
      (hofL m)^[r] n = (hofL m)^[r + (n - 1)] 1 := by
    rw [Function.iterate_add_apply, (hofL_iterate_basic hm (n - 1)).2.2.2.1 hpm,
      Nat.sub_add_cancel hn]
  have hj : j + (n - 1) = 2 * k + 2 := by dsimp [n]; omega
  have hj' : (j + 1) + (n - 1) = 2 * k + 2 + 1 := by omega
  change (hofL (k + 1))^[j + 1] n < (hofL k)^[j] n
  rw [shift (k + 1) (j + 1) (by omega) (by omega), shift k j hk hp, hj', hj]
  exact hlate (2 * k + 2) le_rfl

end

end MetaMathlibExt
