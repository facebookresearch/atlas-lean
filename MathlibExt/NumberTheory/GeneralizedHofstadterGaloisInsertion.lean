/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
import Mathlib.Data.Nat.Find

/-!
# Galois insertion between iterated Hofstadter functions

For `k ≥ 1` and every natural number `j`, the `j`th iterates of `hofstadterF k` and
`hofL k` form a Galois connection, with `hofstadterF k` iterated `j` times as the left
adjoint. Composing the left adjoint with the right adjoint gives the identity.

For each `k ≥ 1` and `j ≤ k`, the Galois connection also gives the shifted
comparison $F_{k+1}^{j+1}(n) \le F_k^j(n)$ for every natural number $n$.

For one iterate, we identify `hofL k m` as the predecessor of the first index at which
`hofstadterF k` exceeds `m`. This uses the recurrence for `hofstadterF` and the formula
for `hofL` in terms of its iterates, rather than first proving the general fibre theorem.

For `k ≥ 1` and every natural number `j`, the Galois connection gives the fibre of
`(hofstadterF k)^[j]` over `n ≥ 1` as `Set.Ioc ((hofL k)^[j] (n - 1)) ((hofL k)^[j] n)`
(`hofstadterF_iterate_preimage_eq_Ioc`); in particular, each `m ≥ 1` lies in this interval
for `n = (hofstadterF k)^[j] m`.

For $k,k' ≥ 1$ and natural numbers $j,j'$, the insertions for the two parameter pairs
turn pointwise comparison of the $j$-fold and $j'$-fold iterates of $L_k$ and $L_{k'}$
into reverse comparison of the corresponding iterates of $F_k$ and $F_{k'}$. They also
relate weak and strict comparisons at each natural number $n$ to comparisons evaluated
at the images of $n$ under these iterates. In clause (d), as in the contrapositive of
clause (c), the evaluation is at $F_k^j(n)$, not at $F_{k'}^{j'}(n)$.

## References

* The shifted comparison is Theorem 7.5 (p. 20) of the article below. It uses
  Proposition 7.1 (p. 18) and Theorem 7.2, equation (7.3) (p. 19), via
  `hofL_iterate_le_iff_hofstadterF_iterate_le` and `hofstadter_image_length_succ_comparison`.
  The paper's Rocq development records the result as `Thm_7_5` in `Article1.v`.

* Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized Hofstadter
  Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
  pp. 1–26, Theorem 3.1(a)–(b) (pp. 8–9), Corollary 3.2 (p. 11), Proposition 4.2 (p. 12),
  and Proposition 7.1 (p. 18).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf
* Pierre Letouzey, *Coq/Rocq proofs about Hofstadter's function G*, `Article1.v`,
  `Cor_3_2` and `Fkj_Lkj`, https://github.com/letouzey/hofstadter_g/blob/main/Article1.v.
* The same Rocq formalization, `Prop_7_1` and `Prop_7_1_a` through `Prop_7_1_d`,
  <https://github.com/letouzey/hofstadter_g/blob/de2bc29a0b3a7dc1f57baf1131353856ee74ddf7/Article1.v>.
* In Letouzey, Li, and Steiner, *Pointwise Order of Generalized Hofstadter Functions G, H,
  and Beyond*, Theorem 7.4 (p. 20) follows by applying Proposition 7.1 (p. 18) to the
  comparison of the iterates of $L_k$ in Corollary 7.3 (p. 20).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Galois insertion between iterated Hofstadter functions.** Let $k \ge 1$ and $j \ge 0$. Let
$F_k$ be the generalized Hofstadter function, let $x_k[0]\,x_k[1] \cdots$ be the fixed point,
beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every other letter
$i$ to $i + 1$, let $L_k(m)$ be the length of the word $\tau_k(x_k[0] \cdots x_k[m-1])$, and
write $f^j$ for the $j$-fold iterate of a function $f$. Then for all $n, m \ge 0$,
$F_k^j(n) \le m$ if and only if $n \le L_k^j(m)$, so $F_k^j$ and $L_k^j$ form a Galois
connection; and $F_k^j(L_k^j(m)) = m$ for every $m \ge 0$, so it is a Galois insertion.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 7 (`jis-2026-26.3.3-cor-7`). -/
theorem hofstadterF_hofL_galoisInsertion {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    GaloisConnection (hofstadterF k)^[j] (hofL k)^[j] ∧
      ∀ m, (hofstadterF k)^[j] ((hofL k)^[j] m) = m := by
  have hbasic := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hbasic
  obtain ⟨_, _, _, _, _, hstep, hmono, hsurj, _⟩ := hbasic
  have hfibre (m : ℕ) : hofstadterF k (hofL k m) = m ∧
      hofstadterF k (hofL k m + 1) = m + 1 := by
    have hex : ∃ b, m < hofstadterF k b := by
      obtain ⟨b, hb⟩ := hsurj (m + 1)
      exact ⟨b, by rw [hb]; exact Nat.lt_succ_self m⟩
    have hlt := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro hzero
      rw [hzero, hofstadterF_zero] at hlt
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [ha] at hlt
    change m < hofstadterF k (a + 1) at hlt
    have hle : hofstadterF k a ≤ m := le_of_not_gt <|
      Nat.find_min hex (by rw [ha]; exact Nat.lt_succ_self a)
    obtain hflat | hinc := hstep a
    · omega
    have hprev : hofstadterF k a = m := by omega
    have hnext : hofstadterF k (a + 1) = m + 1 := by omega
    have hiter : (hofstadterF k)^[k] a = (hofstadterF k)^[k - 1] m := calc
      _ = (hofstadterF k)^[(k - 1) + 1] a := by rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [Function.iterate_succ_apply, hprev]
    have hrec := hofstadterF_eq k (n := a + 1) (Nat.succ_pos a)
    rw [Nat.add_sub_cancel, hiter, hnext] at hrec
    have hend : hofL k m = a := by
      rw [(hofL_eq_add_hofCount hk m).2]
      omega
    rw [hend]
    exact ⟨hprev, hnext⟩
  have hgc : GaloisConnection (hofstadterF k) (hofL k) := by
    intro n m
    obtain ⟨hm, hnext⟩ := hfibre m
    constructor
    · intro hn
      by_contra! h
      have hle := hmono (show hofL k m + 1 ≤ n from Nat.succ_le_of_lt h)
      rw [hnext] at hle
      omega
    · intro hn
      exact (hmono hn).trans_eq hm
  have hinv : Function.LeftInverse (hofstadterF k) (hofL k) := fun m => (hfibre m).1
  refine ⟨?_, hinv.iterate j⟩
  induction j with
  | zero => exact GaloisConnection.id
  | succ j ih =>
    rw [Function.iterate_succ (hofstadterF k), Function.iterate_succ' (hofL k)]
    exact hgc.compose ih

/-- **Fibres of the iterated Hofstadter functions.** Let $k \ge 1$ and $j \ge 0$. Let $F_k$ be the
generalized Hofstadter function, let $x_k[0]\,x_k[1] \cdots$ be the fixed point, beginning with
$k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every other letter $i$ to $i + 1$,
let $L_k(m)$ be the length of the word $\tau_k(x_k[0] \cdots x_k[m-1])$, and write $f^j$ for the
$j$-fold iterate of a function $f$. Then for every $n \ge 1$, the set of $m$ with $F_k^j(m) = n$
is the interval $L_k^j(n-1) < m \le L_k^j(n)$; and for every $m \ge 1$,
$L_k^j(F_k^j(m) - 1) < m \le L_k^j(F_k^j(m))$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 3.1 (pp. 8–9) (`jis-2026-26.3.3-thm-6`). -/
theorem hofstadterF_iterate_preimage_eq_Ioc {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (∀ n, 1 ≤ n →
      (hofstadterF k)^[j] ⁻¹' {n} = Set.Ioc ((hofL k)^[j] (n - 1)) ((hofL k)^[j] n)) ∧
      (∀ m, 1 ≤ m →
        (hofL k)^[j] ((hofstadterF k)^[j] m - 1) < m ∧
          m ≤ (hofL k)^[j] ((hofstadterF k)^[j] m)) := by
  have hgc := (hofstadterF_hofL_galoisInsertion hk j).1
  have hfibre (n : ℕ) (hn : 1 ≤ n) :
      (hofstadterF k)^[j] ⁻¹' {n} = Set.Ioc ((hofL k)^[j] (n - 1)) ((hofL k)^[j] n) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
    rw [← not_le, ← hgc m (n - 1), ← hgc m n]
    omega
  refine ⟨hfibre, fun m hm => ?_⟩
  have hpos : 1 ≤ (hofstadterF k)^[j] m := by
    cases j with
    | zero => simpa only [Function.iterate_zero_apply] using hm
    | succ j => exact (hofstadterF_iterate_basic (Nat.succ_pos j) hk).2.2.1 m hm
  have hmem : m ∈ (hofstadterF k)^[j] ⁻¹' {(hofstadterF k)^[j] m} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [hfibre _ hpos] at hmem
  exact Set.mem_Ioc.mp hmem

/-- **Order of iterates of $L_k$ against order of iterates of $F_k$.** Let $F_k$ be the
generalized Hofstadter function, let $x_k[0]\,x_k[1] \cdots$ be the fixed point, beginning with
$k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every other letter $i$ to
$i + 1$, let $L_k(n)$ be the length of the word $\tau_k(x_k[0] \cdots x_k[n-1])$, and write
$f^j$ for the $j$-fold iterate of a function $f$. Let $k, k' \ge 1$ and $j, j' \ge 0$. Then
$L_k^j(n) \le L_{k'}^{j'}(n)$ for every $n$ if and only if $F_{k'}^{j'}(n) \le F_k^j(n)$ for
every $n$. Moreover, for every natural number $n$:
(a) $L_k^j(n) \le L_{k'}^{j'}(n)$ if and only if $F_{k'}^{j'}(m) \le F_k^j(m)$ for
$m = L_k^j(n)$;
(b) $L_k^j(n) < L_{k'}^{j'}(n)$ if and only if $F_{k'}^{j'}(m) < F_k^j(m)$ for
$m = L_{k'}^{j'}(n)$;
(c) if $L_k^j(m) \le L_{k'}^{j'}(m)$ for $m = F_k^j(n)$, then $F_{k'}^{j'}(n) \le F_k^j(n)$;
(d) if $F_k^j(n) < F_{k'}^{j'}(n)$, then $L_{k'}^{j'}(m) < L_k^j(m)$ for $m = F_k^j(n)$.

In (d) the paper prints $m = F_{k'}^{j'}(n)$; its proof derives (d) as the contrapositive of
(c), which gives $m = F_k^j(n)$. The printed form fails for $k = 1$, $j = 1$, $k' = 4$,
$j' = 2$ and $n = 8$: $F_1(8) = 4 < F_4^2(8) = 5$, but $L_4^2(5) = L_1(5) = 10$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 7.1, p. 18. -/
theorem hofL_iterate_le_iff_hofstadterF_iterate_le {k k' : ℕ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (j j' : ℕ) :
    ((hofL k)^[j] ≤ (hofL k')^[j'] ↔ (hofstadterF k')^[j'] ≤ (hofstadterF k)^[j]) ∧
      ∀ n,
        ((hofL k)^[j] n ≤ (hofL k')^[j'] n ↔
          (hofstadterF k')^[j'] ((hofL k)^[j] n) ≤ (hofstadterF k)^[j] ((hofL k)^[j] n)) ∧
        ((hofL k)^[j] n < (hofL k')^[j'] n ↔
          (hofstadterF k')^[j'] ((hofL k')^[j'] n) < (hofstadterF k)^[j] ((hofL k')^[j'] n)) ∧
        ((hofL k)^[j] ((hofstadterF k)^[j] n) ≤ (hofL k')^[j'] ((hofstadterF k)^[j] n) →
          (hofstadterF k')^[j'] n ≤ (hofstadterF k)^[j] n) ∧
        ((hofstadterF k)^[j] n < (hofstadterF k')^[j'] n →
          (hofL k')^[j'] ((hofstadterF k)^[j] n) < (hofL k)^[j] ((hofstadterF k)^[j] n)) := by
  obtain ⟨hgc, hinv⟩ := hofstadterF_hofL_galoisInsertion hk j
  obtain ⟨hgc', hinv'⟩ := hofstadterF_hofL_galoisInsertion hk' j'
  have hle (n : ℕ) : (hofL k)^[j] n ≤ (hofL k')^[j'] n ↔
      (hofstadterF k')^[j'] ((hofL k)^[j] n) ≤ (hofstadterF k)^[j] ((hofL k)^[j] n) := by
    rw [hinv n]
    exact (hgc' _ _).symm
  have hlt (n : ℕ) : (hofL k)^[j] n < (hofL k')^[j'] n ↔
      (hofstadterF k')^[j'] ((hofL k')^[j'] n) < (hofstadterF k)^[j] ((hofL k')^[j'] n) := by
    simpa only [hinv' n, not_le] using not_congr (hgc ((hofL k')^[j'] n) n).symm
  have hcomp (n : ℕ) : (hofL k)^[j] ((hofstadterF k)^[j] n) ≤
      (hofL k')^[j'] ((hofstadterF k)^[j] n) → (hofstadterF k')^[j'] n ≤ (hofstadterF k)^[j] n :=
    fun h => (hgc' _ _).2 ((hgc.le_u_l n).trans h)
  refine ⟨⟨fun h n => hcomp n (h _), fun h n => (hle n).2 (h _)⟩,
    fun n => ⟨hle n, hlt n, hcomp n, ?_⟩⟩
  exact fun h => lt_of_not_ge (fun h' => (not_le_of_gt h) (hcomp n h'))

/-- **Iterates of consecutive Hofstadter functions are ordered.** For every $k \ge 1$, $j \ge 0$
and $n \ge 0$, $F_k^j(n) \le F_{k+1}^j(n)$, where $F_k$ is the generalized Hofstadter function and
$F_k^j$ is its $j$-fold iterate.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 7.4 (p. 20) (`jis-2026-26.3.3-thm-22`). -/
theorem hofstadterF_iterate_le_succ {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (hofstadterF k)^[j] ≤ (hofstadterF (k + 1))^[j] :=
  (hofL_iterate_le_iff_hofstadterF_iterate_le (hk.trans (Nat.le_succ k)) hk j j).1.mp
    (hofL_iterate_succ_le hk j)

end

/-- **Shifted order of iterates of consecutive Hofstadter functions.** Let $F_k$ denote the
generalized Hofstadter functions and write $f^j$ for the $j$-fold iterate of a function $f$. For
every $k \ge 1$, every $j$ with $0 \le j \le k$ and every natural number $n$,
$F_{k+1}^{j+1}(n) \le F_k^j(n)$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 7.5 (p. 20) (`jis-2026-26.3.3-thm-23`). -/
public theorem hofstadterF_iterate_succ_le_iterate {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    (hofstadterF (k + 1))^[j + 1] ≤ (hofstadterF k)^[j] := by
  have hk' := hk.trans (Nat.le_succ k)
  apply (hofL_iterate_le_iff_hofstadterF_iterate_le hk hk' j (j + 1)).1.mp
  intro n
  rcases eq_or_lt_of_le hk with rfl | hk₂
  · have hL₂ (m : ℕ) : hofL 2 m = m + hofstadterF 2 m := by
      simpa only [show (2 : ℕ) - 1 = 1 by decide, Function.iterate_one] using
        (hofL_eq_add_hofCount (by decide : 1 ≤ 2) m).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [Function.iterate_zero_apply, Function.iterate_one, hL₂]
      exact Nat.le_add_right _ _
    · simp only [Function.iterate_one] at *
      have hL₁ : hofL 1 n = n + n := (hofL_eq_add_hofCount le_rfl n).2
      have hinv : hofstadterF 2 (hofL 2 n) = n := by
        simpa only [Function.iterate_one] using (hofstadterF_hofL_galoisInsertion hk' 1).2 n
      rw [Function.iterate_succ_apply, Function.iterate_one, hL₁, hL₂ (hofL 2 n), hinv, hL₂ n]
      omega
  · rcases n with _ | n
    · rw [(hofL_iterate_basic hk j).2.1, (hofL_iterate_basic hk' (j + 1)).2.1]
    · exact ((hofstadter_image_length_succ_comparison hk₂ (n + 1)).2 j hj (Nat.succ_pos n)).le

end MetaMathlibExt
