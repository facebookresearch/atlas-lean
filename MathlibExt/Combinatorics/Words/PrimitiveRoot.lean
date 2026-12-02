/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PrimitiveWord

import Mathlib.Data.List.Infix
import Mathlib.Data.List.PeriodicityLemma

/-!
# Unique primitive root of a word

Every nonempty finite word is a power of a primitive word, and this primitive word, the primitive
root of the word, is unique: if $R^i = S^j$ with $R$ and $S$ primitive and $i, j \ge 1$, then
$R = S$ and $i = j$. Powers are those of `MetaMathlibExt.IsPrimitiveWord`: the $n$-th power $v^n$
of a word $v$ is `(List.replicate n v).flatten`, the concatenation of $n$ copies of $v$.

Existence is proved by strong induction on the length: a nonempty word that is not primitive is a
power, with exponent at least $2$, of a shorter word. For uniqueness, when $i = 1$ or $j = 1$,
primitivity alone gives the claim. Otherwise $i, j \ge 2$, and the word
$R^i = S^j$ has the periods $|R|$ and $|S|$ and is long enough for the periodicity lemma of Fine
and Wilf, `List.HasPeriod.gcd`, to give it the period $d = \gcd(|R|, |S|)$; so $R$ and $S$ are
powers of its prefix of length $d$, and primitivity forces $|R| = d = |S|$.

## Main statements

* `MetaMathlibExt.exists_isPrimitiveWord_and_unique`: every nonempty word is $R^k$ for a primitive
  word $R$ and some $k \ge 1$, and $R^i = S^j$ with $R$, $S$ primitive and $i, j \ge 1$ implies
  $R = S$ and $i = j$.

## References

* Aleksi Saarela, *Systems of word equations, polynomials and linear algebra: A new approach*,
  European Journal of Combinatorics 47 (2015), 1–14 (arXiv:1401.7498v1), Theorem 2.3, proved
  there by a polynomial argument with Lemma 2.2.
* Aleksi Saarela, *Hardness Results for Constant-Free Pattern Languages and Word Equations*,
  ICALP 2020, LIPIcs 168, Article 140, Theorem 1, item 2.
* N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, Proceedings of the
  American Mathematical Society 16 (1965), 109–114.
-/

public section

namespace MetaMathlibExt

open List

variable {α : Type*}

private theorem length_flatten_replicate (n : ℕ) (v : List α) :
    (replicate n v).flatten.length = n * v.length := by
  simp [length_flatten]

private theorem flatten_replicate_succ' (n : ℕ) (v : List α) :
    (replicate (n + 1) v).flatten = (replicate n v).flatten ++ v := by
  rw [replicate_succ', flatten_append, flatten_singleton]

private theorem flatten_replicate_flatten_replicate (m n : ℕ) (v : List α) :
    (replicate n (replicate m v).flatten).flatten = (replicate (m * n) v).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, flatten_cons, ih, Nat.mul_add_one, Nat.add_comm, replicate_add,
      flatten_append]

/-- The power $v^n$ has the period $|v|$. -/
private theorem hasPeriod_flatten_replicate (n : ℕ) (v : List α) :
    (replicate n v).flatten.HasPeriod v.length := by
  cases n with
  | zero => simp
  | succ n =>
    rw [HasPeriod, replicate_succ, flatten_cons, take_left, prefix_append_right_inj,
      ← flatten_cons, ← replicate_succ, flatten_replicate_succ']
    exact prefix_append _ _

/-- The prefix of length $|v|$ of a power $v^n$ with $n \ge 1$ is $v$. -/
private theorem take_length_flatten_replicate {n : ℕ} (hn : 1 ≤ n) (v : List α) :
    (replicate n v).flatten.take v.length = v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [replicate_succ, flatten_cons, take_left]

/-- If $w$ has the period $d$, then dropping $cd$ letters of $w$ leaves a prefix of $w$. -/
private theorem drop_mul_prefix_of_hasPeriod {w : List α} {d : ℕ} (hw : w.HasPeriod d) (c : ℕ) :
    w.drop (c * d) <+: w := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.add_one_mul, ← drop_drop]
    exact (ih.drop d).trans hw.drop_prefix

/-- If $w$ has the period $d$ and $cd \le |w|$, then the prefix of $w$ of length $cd$ is the power
$t^c$ of the prefix $t$ of $w$ of length $d$. -/
private theorem take_mul_eq_flatten_replicate_of_hasPeriod {w : List α} {d : ℕ}
    (hw : w.HasPeriod d) {c : ℕ} (hc : c * d ≤ w.length) :
    w.take (c * d) = (replicate c (w.take d)).flatten := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hc' : c * d ≤ w.length := (Nat.mul_le_mul_right d (Nat.le_add_right c 1)).trans hc
    rw [Nat.add_one_mul, take_add, ih hc', flatten_replicate_succ']
    congr 1
    have hpre := (drop_mul_prefix_of_hasPeriod hw c).take d
    refine hpre.eq_of_length ?_
    simp only [length_take, length_drop]
    rw [Nat.add_one_mul] at hc
    omega

/-- Every nonempty word is a power $R^k$, with $k \ge 1$, of a primitive word $R$. -/
private theorem exists_isPrimitiveWord_flatten_replicate_eq (W : List α) (hW : W ≠ []) :
    ∃ (R : List α) (k : ℕ), IsPrimitiveWord R ∧ 1 ≤ k ∧ (replicate k R).flatten = W := by
  induction hn : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hp : IsPrimitiveWord W
    · exact ⟨W, 1, hp, le_rfl, by simp⟩
    · have hpower : ∃ (v : List α) (m : ℕ), (replicate m v).flatten = W ∧ m ≠ 1 := by
        by_contra hcon
        refine hp ⟨hW, fun v m hvm => ?_⟩
        by_contra hm
        exact hcon ⟨v, m, hvm, hm⟩
      obtain ⟨v, m, hvm, hm⟩ := hpower
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hW (by simpa using hvm.symm)
      have hv : v ≠ [] := by
        rintro rfl
        exact hW (by simpa using hvm.symm)
      have hlen : W.length = m * v.length := by
        rw [← hvm, length_flatten_replicate]
      have hvpos : 0 < v.length := length_pos_iff.mpr hv
      have hlt : v.length < n := by
        have h2 : 2 * v.length ≤ m * v.length := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨R, k, hR, hk, hRk⟩ := ih v.length hlt v hv rfl
      refine ⟨R, k * m, hR, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hm0), ?_⟩
      rw [← flatten_replicate_flatten_replicate, hRk, hvm]

/-- **Unique primitive root of a word.** Let $\alpha$ be an alphabet. For a word $v$ over $\alpha$
and a natural number $n$, let $v^n$ be the concatenation `(List.replicate n v).flatten` of $n$
copies of $v$, the power used by `MetaMathlibExt.IsPrimitiveWord`.

1. Every nonempty word $W$ over $\alpha$ is $R^k$ for some primitive word $R$ and some $k \ge 1$.
2. If $R^i = S^j$ with $R$ and $S$ primitive words over $\alpha$ and $i, j \ge 1$, then $R = S$
   and $i = j$.

So the primitive word $R$ of item 1 is unique, and so is the exponent $k$: $R$ is the primitive
root of $W$. That every nonempty word has a unique primitive root is Theorem 2.3 of Aleksi Saarela,
*Systems of word equations, polynomials and linear algebra: A new approach*, European Journal of
Combinatorics 47 (2015) (arXiv:1401.7498v1), and Theorem 1, item 2, of Aleksi Saarela, *Hardness
Results for Constant-Free Pattern Languages and Word Equations*, ICALP 2020. -/
theorem exists_isPrimitiveWord_and_unique :
    (∀ W : List α, W ≠ [] →
      ∃ (R : List α) (k : ℕ), IsPrimitiveWord R ∧ 1 ≤ k ∧ (replicate k R).flatten = W) ∧
    ∀ (R S : List α) (i j : ℕ), IsPrimitiveWord R → IsPrimitiveWord S → 1 ≤ i → 1 ≤ j →
      (replicate i R).flatten = (replicate j S).flatten → R = S ∧ i = j := by
  refine ⟨exists_isPrimitiveWord_flatten_replicate_eq, ?_⟩
  intro R S i j hR hS hi hj h
  -- If one exponent is `1`, the primitivity of that word forces the other exponent to be `1`.
  by_cases hj1 : j = 1
  · subst hj1
    have hRS : (replicate i R).flatten = S := by simpa using h
    have hi1 : i = 1 := hS.2 R i hRS
    subst hi1
    exact ⟨by simpa using hRS, rfl⟩
  by_cases hi1 : i = 1
  · subst hi1
    have hSR : (replicate j S).flatten = R := by simpa using h.symm
    exact absurd (hR.2 S j hSR) hj1
  -- Otherwise `i, j ≥ 2`, and the word `w = R^i = S^j` has the periods `|R|` and `|S|`.
  set w := (replicate i R).flatten
  have hRpos : 0 < R.length := length_pos_iff.mpr hR.1
  have hSpos : 0 < S.length := length_pos_iff.mpr hS.1
  have hlenR : w.length = i * R.length := length_flatten_replicate i R
  have hlenS : w.length = j * S.length := by rw [h]; exact length_flatten_replicate j S
  have hperR : w.HasPeriod R.length := hasPeriod_flatten_replicate i R
  have hperS : w.HasPeriod S.length := by rw [h]; exact hasPeriod_flatten_replicate j S
  have htakeR : w.take R.length = R := take_length_flatten_replicate hi R
  have htakeS : w.take S.length = S := by rw [h]; exact take_length_flatten_replicate hj S
  have h2R : 2 * R.length ≤ w.length := hlenR ▸ Nat.mul_le_mul_right _ (by omega)
  have h2S : 2 * S.length ≤ w.length := hlenS ▸ Nat.mul_le_mul_right _ (by omega)
  -- By the periodicity lemma of Fine and Wilf, `w` has the period `d = gcd(|R|, |S|)`.
  have hper : w.HasPeriod (R.length.gcd S.length) := List.HasPeriod.gcd hperR hperS (by omega)
  -- A primitive prefix of `w` whose length is a multiple of `d` has length `d`.
  have hlen_eq : ∀ U : List α, IsPrimitiveWord U → U.length ≤ w.length → w.take U.length = U →
      R.length.gcd S.length ∣ U.length → U.length = R.length.gcd S.length := by
    intro U hU hUw hUtake hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hpow : (replicate c (w.take (R.length.gcd S.length))).flatten = U := by
      rw [← take_mul_eq_flatten_replicate_of_hasPeriod hper (by rw [Nat.mul_comm, ← hc]; exact hUw),
        Nat.mul_comm, ← hc, hUtake]
    rw [hc, hU.2 _ c hpow, Nat.mul_one]
  have hRd := hlen_eq R hR (by omega) htakeR (Nat.gcd_dvd_left _ _)
  have hSd := hlen_eq S hS (by omega) htakeS (Nat.gcd_dvd_right _ _)
  -- So `R` and `S` are both the prefix of `w` of length `d`, and the exponents agree.
  have hRS : R = S :=
    calc R = w.take R.length := htakeR.symm
      _ = w.take S.length := by rw [hRd.trans hSd.symm]
      _ = S := htakeS
  subst hRS
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hRpos (hlenR.symm.trans hlenS)⟩

end MetaMathlibExt
