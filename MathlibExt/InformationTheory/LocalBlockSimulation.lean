/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Simulating an adaptive outer decoder with randomized local block reads

The physical oracle supplies individual bits indexed by a block and a position. A repeated
request for a block uses the same private inner seed, so even an arbitrarily corrupted block
always gives a consistent symbol. For the proof only, fix all the bad blocks' replies first.
The ideal outer path then depends on none of the good blocks' random seeds.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, §17.6.3, Figure 17.6 and the simulation on pp. 339–340,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The inner guarantee is for a whole symbol
after any amplification. The query budget and error loss below are explicit; no fixed success
constant is inferred from the source's inconsistent numerical union-bound example.
-/

public section

namespace CodingTheory.LocalBlockSimulation

open Finset
open scoped BigOperators

/-- **Adaptive oracle program with a fixed number of probes.**
A leaf returns an output without a probe. A query chooses an index and proceeds to a continuation
selected by its answer. The natural index is the number of reads on each path; early stopping can
be represented by padding with ignored reads when a query is available.

Source: Arora and Barak, 8 January 2007 draft, §17.6.3, pp. 339–340,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These trees represent fixed-coin runs of
the local decoders in the source; no time for pure computation is charged. -/
inductive Plan (I A O : Type*) : ℕ → Type _ where
  /-- **Return a decoded value without a query.**
  A leaf outputs its stored value and consumes zero oracle probes.

  Source: Arora and Barak, 8 January 2007 draft, §17.6.3, pp. 339–340,
  <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the local representation of
  termination for a fixed-coin decoder. -/
  | done (v : O) : Plan I A O 0
  /-- **Ask one query and branch on its answer.**
  A node probes the specified index; each possible answer chooses a continuation with $t$ more
  probes. All branches of this fixed-length plan therefore cost $t+1$ probes.

  Source: Arora and Barak, 8 January 2007 draft, §17.6.3, pp. 339–340,
  <https://theory.cs.princeton.edu/complexity/book.pdf>. This makes adaptive access explicit in
  the model used here for the source's local decoding procedure. -/
  | ask {t : ℕ} (i : I) (next : A → Plan I A O t) : Plan I A O (t + 1)

/-- **Read an oracle along one adaptive query path.**
Supply the answer at each queried index to the continuation until the tree returns its output.
The same oracle is used when an index is queried again.

Source: Arora and Barak, 8 January 2007 draft, §17.6.3, pp. 339–340,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the path semantics of the
source's outer and inner queries. -/
@[expose] def run {I A O : Type*} (v : I → A) {t : ℕ} : Plan I A O t → O
  | .done b => b
  | .ask i next => run v (next (v i))

private def plug {I J A O : Type*} (i : I) {t s : ℕ} (inner : Plan J Bool A s)
    (next : A → Plan (I × J) Bool O t) : Plan (I × J) Bool O (t + s) :=
  match inner with
  | .done a => next a
  | .ask j cont => .ask (i, j) (fun b ↦ plug i (cont b) next)

private theorem run_plug {I J A O : Type*} (y : I × J → Bool) (i : I) {t s : ℕ}
    (inner : Plan J Bool A s) (next : A → Plan (I × J) Bool O t) :
    run y (plug i inner next) = run y (next (run (fun j ↦ y (i, j)) inner)) := by
  induction inner with
  | done => rfl
  | ask j cont ih => exact ih (y (i, j))

/-- **Replace each outer symbol query by a local bit-query program.**
An outer tree with $t$ probes and a block decoder with $s$ bit probes per reply give an adaptive
tree with exactly $ts$ bit probes. For each fixed seed bank, only positions asked for by the
inner tree are read; there is no scan over all the bits of a block.

Source: Arora and Barak, 8 January 2007 draft, §17.6.3, Figure 17.6, pp. 339–340,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Here $s$ already includes the source's
whole-symbol reconstruction and amplification; a per-bit amplification cost is not assumed. -/
def simulate {I J A O : Type*} {s t : ℕ} (block : I → Plan J Bool A s)
    (outer : Plan I A O t) : Plan (I × J) Bool O (s * t) :=
  match outer with
  | .done a => .done a
  | .ask i next => (Nat.mul_succ s _).symm ▸ plug i (block i) (fun b ↦ simulate block (next b))

private theorem run_sim {I J A O : Type*} {s t : ℕ} (y : I × J → Bool)
    (block : I → Plan J Bool A s) (outer : Plan I A O t) : run y (simulate block outer) =
      run (fun i ↦ run (fun j ↦ y (i, j)) (block i)) outer := by
  induction outer with
  | done => rfl
  | ask i next ih => simpa [simulate, run_plug, run] using ih (run (fun j ↦ y (i, j)) (block i))

private def loss {A : Type*} [DecidableEq A] (a b : A) : ℚ := if a = b then 0 else 1

private theorem loss_tri {A : Type*} [DecidableEq A] (a b c : A) :
    loss a c ≤ loss a b + loss b c := by grind [loss]

private theorem perturb {I A O R : Type*} [DecidableEq A] [DecidableEq O] [Fintype R]
    (v : I → A) (ans : R → I → A) (η : ℚ) (ok : ∀ i, (𝔼 z, loss (ans z i) (v i)) ≤ η)
    {t : ℕ} (P : Plan I A O t) : (𝔼 z, loss (run (ans z) P) (run v P)) ≤ t * η := by
  induction P with
  | done a => simp [run, loss]
  | @ask t i cont ih =>
    let tail := cont (v i)
    have step (z : R) : loss (run (ans z) (.ask i cont)) (run v (.ask i cont)) ≤
        loss (ans z i) (v i) + loss (run (ans z) tail) (run v tail) := by
      by_cases h : ans z i = v i
      · simp [run, h, tail, loss]
      · unfold loss; simp [h]; split_ifs <;> norm_num
    calc
      _ ≤ _ := expect_le_expect (fun z _ ↦ step z)
      _ = _ := expect_add_distrib ..
      _ ≤ η + t * η := add_le_add (ok _) (ih _)
      _ = _ := by push_cast; ring

private def splice {I R : Type*} [DecidableEq I] (B : Finset I) (a b : I → R) (i : I) :=
  if i ∈ B then a i else b i

private theorem mix_mean {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (B : Finset I) (f : (I → R) → ℚ) : (𝔼 a, 𝔼 b, f (splice B a b)) = 𝔼 c, f c := by
  let flip (p : (I → R) × (I → R)) := (splice B p.1 p.2, splice B p.2 p.1)
  have inv : Function.Involutive flip := by
    intro p; ext i <;> by_cases h : i ∈ B <;> simp [flip, splice, h]
  have eqv := Fintype.expect_bijective flip inv.bijective (fun p ↦ f (flip p).1)
    (fun p ↦ f p.1) (fun _ ↦ rfl)
  rw [← univ_product_univ, expect_product, expect_product] at eqv
  simpa [flip, Fintype.expect_const] using eqv

private theorem one_seed {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (i : I) (f : R → ℚ) : (𝔼 a : I → R, f (a i)) = 𝔼 s, f s := by
  let E := Equiv.funSplitAt i R
  have h := Fintype.expect_equiv E (fun a ↦ f (a i)) (fun p ↦ f p.1) (fun _ ↦ rfl)
  rw [← univ_product_univ, expect_product] at h
  simpa only [Fintype.expect_const] using h

/-- **Product corruption budget and additive failure loss for two local decoders.**
Compare received bits to the inner encoding of each correct outer symbol. If fewer than
$e(b + 1)$ bits are wrong, at most $b$ blocks have at least $e$ errors. Suppose the outer decoder
recovers the requested bit with error at most $\alpha$ on every word differing in at most $b$
symbols, and each less-corrupted block returns its whole correct symbol with error at most
$\eta$. The compiled $ts$-probe decoder has error at most $\alpha+t\eta$ with independent uniform
outer coins and one independent uniform seed per block, reused on repeated queries. Bad blocks
need no correctness guarantee. Here $\eta$ is nonnegative. The hypotheses concern one transmitted
word and one requested bit.

Source: Arora and Barak, 8 January 2007 draft, §17.6.3, pp. 339–340,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the displayed local composition
with integer radii and an explicit union-bound loss; to reach a specified constant error one must
choose the constituent and amplified errors so their displayed sum is small enough. -/
theorem simulated_error {I J A R S : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq A] [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] {s t : ℕ}
    (word : I → A) (encode : A → J → Bool) (y : I × J → Bool) (target : Bool)
    (inner : R → Plan J Bool A s) (outer : S → Plan I A Bool t) (b e : ℕ) (α η : ℚ)
    (η0 : 0 ≤ η)
    (budget : (∑ i, (univ.filter (fun j ↦ y (i, j) ≠ encode (word i) j)).card) < e * (b + 1))
    (hi : ∀ i, (univ.filter (fun j ↦ y (i, j) ≠ encode (word i) j)).card < e →
      (𝔼 z, if run (fun j ↦ y (i, j)) (inner z) = word i then (0 : ℚ) else 1) ≤ η)
    (ho : ∀ v : I → A, (univ.filter (fun i ↦ v i ≠ word i)).card ≤ b →
      (𝔼 z, if run v (outer z) = target then (0 : ℚ) else 1) ≤ α) :
    (𝔼 z, 𝔼 a : I → R, if run y (simulate (fun i ↦ inner (a i)) (outer z)) = target
      then (0 : ℚ) else 1) ≤ α + t * η := by
  classical
  let err (i : I) := (univ.filter (fun j ↦ y (i, j) ≠ encode (word i) j)).card
  let B := univ.filter (fun i ↦ e ≤ err i)
  have hB : B.card ≤ b := by
    have hle : B.card * e ≤ ∑ i, err i := calc
      _ = ∑ _i ∈ B, e := by simp
      _ ≤ ∑ i ∈ B, err i := sum_le_sum fun i h ↦ (mem_filter.mp h).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    change (∑ i, err i) < e * (b + 1) at budget
    by_contra! h; nlinarith [Nat.mul_le_mul_right e h]
  let val (z : R) (i : I) := run (fun j ↦ y (i, j)) (inner z)
  let ideal (a : I → R) (i : I) := if i ∈ B then val (a i) i else word i
  have near (a) : (univ.filter (fun i ↦ ideal a i ≠ word i)).card ≤ b := by
    apply le_trans (card_le_card (t := B) ?_) hB
    intro i hm; by_contra hn
    have hne : ideal a i ≠ word i := (mem_filter.mp hm).2
    exact hne (by simp only [ideal, ite_eq_right hn])
  let test (z : S) (a : I → R) := loss (run (fun i ↦ val (a i) i) (outer z)) target
  suffices main : (𝔼 z : S, 𝔼 a : I → R, test z a) ≤ α + t * η by
    simpa only [run_sim, test, val, loss] using main
  have bound (z : S) (a : I → R) : (𝔼 g : I → R, test z (splice B a g)) ≤
      t * η + loss (run (ideal a) (outer z)) target := by
    let ans (g : I → R) (i : I) := val (splice B a g i) i
    have agree (i : I) : (𝔼 g : I → R, loss (ans g i) (ideal a i)) ≤ η := by
      by_cases h : i ∈ B
      · simpa [ans, splice, ideal, h, loss] using η0
      · have he : err i < e := by simpa [B] using h
        simp only [ans, splice, ideal, ite_eq_right h]
        rw [one_seed i (fun r ↦ loss (val r i) (word i))]; exact hi i he
    have compare := perturb (ideal a) ans η agree (outer z)
    let v := run (ideal a) (outer z)
    let w (g : I → R) := run (ans g) (outer z)
    change (𝔼 g : I → R, loss (w g) target) ≤ t * η + loss v target
    calc
      _ ≤ 𝔼 g : I → R, (loss (w g) v + loss v target) :=
        expect_le_expect fun g _ ↦ loss_tri (w g) v target
      _ ≤ _ := by rw [expect_add_distrib, Fintype.expect_const]; exact add_le_add_left compare _
  calc
    _ = 𝔼 z : S, 𝔼 a : I → R, 𝔼 g : I → R, test z (splice B a g) := by simp_rw [mix_mean]
    _ ≤ 𝔼 z : S, 𝔼 a : I → R, (t * η + loss (run (ideal a) (outer z)) target) := by
      exact expect_le_expect fun z _ ↦ expect_le_expect fun a _ ↦ bound z a
    _ = t * η + 𝔼 a : I → R, 𝔼 z : S, loss (run (ideal a) (outer z)) target := by
      simp_rw [expect_add_distrib, Fintype.expect_const]; rw [expect_comm]
    _ ≤ _ := by
      have h := expect_le univ_nonempty (fun a _ ↦ ho (ideal a) (near a))
      change (𝔼 a : I → R, 𝔼 z : S, loss (run (ideal a) (outer z)) target) ≤ α at h
      linarith

end CodingTheory.LocalBlockSimulation
