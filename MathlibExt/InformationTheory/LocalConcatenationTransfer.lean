/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Local decoding after full-block inner decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Lemma 7.39 and Theorem 7.51, pp. 243, 250–251. The source gives explicit code families and
running-time results. The finite transfer here assumes the component codes and their decoding
guarantees and proves pathwise probe counts, not an end-to-end runtime or construction of those
families.
-/

public section

namespace MathlibExt.InformationTheory.LocalConcatenationTransfer

open Finset
variable {I J A B O R X : Type*}

/-- **Adaptive oracle queries on a fixed random tape.** A leaf returns an output; a question
reads one address and selects a continuation using the answer. Randomization will choose a
tree via an independent uniform tape, not by resampling after each inner decoding operation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.35, p. 241; this query-tree cost model is used here. -/
inductive Tree (I A O : Type*) where
  | ret (o : O)
  | ask (i : I) (next : A → Tree I A O)

namespace Tree

/-- **Result and number of oracle reads.** For a deterministic received word, follow only the
branches actually selected on the fixed tape. Count every query, including repeated addresses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, p. 251, gives a time bound for its family; here the counter measures oracle
reads only. -/
def run (g : I → A) : Tree I A O → O × ℕ
  | .ret v => (v,0)
  | .ask i k => let p := run g (k (g i)); (p.1, p.2 + 1)

private def chain (p : Tree I A B) (k : B → Tree I A O) : Tree I A O :=
  match p with
  | .ret b => k b
  | .ask i c => .ask i fun a ↦ chain (c a) k

private theorem chain_run (p : Tree I A B) (g : I → A) (k : B → Tree I A O) :
    (chain p k).run g = ((k (p.run g).1 |>.run g).1, (p.run g).2 + ((k (p.run g).1).run g).2) := by
  induction p with
  | ret => simp [chain, run]
  | ask i c ih => simp [chain, run, ih, Nat.add_right_comm]

-- Read an entire finite array and keep every answer in its original slot.
private def gather : (m : ℕ) → (Fin m → I) → Tree I A (Fin m → A)
  | 0, _ => .ret Fin.elim0
  | m+1, addr => .ask (addr 0) fun a ↦ chain (gather m (fun j ↦ addr j.succ))
      (fun tail ↦ .ret (@Fin.cons m (fun _ ↦ A) a tail))

private theorem gather_run (g : I → A) (m : ℕ) (addr : Fin m → I) :
    (gather m addr).run g = (fun j ↦ g (addr j), m) := by
  induction m with
  | zero => exact Prod.ext (funext fun i : Fin 0 ↦ i.elim0) rfl
  | succ m ih =>
    simp only [gather, run, chain_run, ih, add_zero, Prod.mk.injEq, and_true]
    funext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

private noncomputable def block [Fintype J] (decode : (J → B) → A) (i : I) : Tree (I × J) B A :=
  let e := Fintype.equivFin J
  chain (gather (Fintype.card J) fun j ↦ (i,e.symm j)) (fun v ↦ .ret (decode (v ∘ e)))

private theorem block_run [Fintype J] (decode : (J → B) → A) (i : I) (y : I × J → B) :
    (block decode i).run y = (decode (fun j ↦ y (i,j)), Fintype.card J) := by
  simp [block, chain_run, gather_run, run, Function.comp_def]

/-- **Simulate a symbol-query tree by reading inner blocks.** Given a deterministic block
decoding rule, each requested outer symbol is supplied by reading its whole inner block. The
continuation is the original tree for precisely that decoded symbol, even for adaptive queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, p. 251, uses brute-force Hadamard decoding; here the simulation accepts any
deterministic inner decision rule. -/
noncomputable def simulate [Fintype J] (decode : (J → B) → A) : Tree I A O → Tree (I × J) B O
  | .ret v => .ret v
  | .ask i k => chain (block decode i) fun a ↦ simulate decode (k a)

/-- **Exact pathwise simulation.** Fix the received array, the decoder tree, and a deterministic
inner decision rule. The simulated output equals the original output on the block-decoded word.
The number of reads is the actual outer query count on that word times the inner length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, p. 251, states polylogarithmic time for its family; here the counted resource
is oracle reads for a general full-block simulation. -/
theorem simulate_run [Fintype J] (decode : (J → B) → A) (p : Tree I A O) (y : I × J → B) :
    let r := p.run (fun i ↦ decode (fun j ↦ y (i,j)))
    (simulate decode p).run y = (r.1, r.2 * Fintype.card J) := by
  dsimp only; induction p with
  | ret => simp [simulate, run]
  | ask i k ih => simp [simulate, chain_run, block_run, ih, run, Nat.add_mul, Nat.add_comm]

end Tree

/-- **Relative distance on a finite address set.** For actual words of the same length count
the addresses with different symbols and divide by the length. Distance transfers below use
nonempty address sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.35, p. 241, uses strict relative corruption; here distances are ratios of
finite Hamming counts. -/
noncomputable def rel [Fintype I] [DecidableEq A] (x y : I → A) : ℝ :=
  hammingDist x y / (Fintype.card I : ℝ)

/-- **Nearest-symbol decision.** In a finite nonempty inner alphabet choose a symbol whose
encoded block minimizes Hamming distance to the received block. Ties have a fixed choice;
there is no assertion of correct recovery at half the minimum distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, p. 251, uses brute-force inner decoding; here this choice implements a
nearest-symbol rule for any supplied inner code. -/
noncomputable def nearest [Fintype A] [Nonempty A] [Fintype J] [DecidableEq B]
    (inner : A → J → B) (v : J → B) : A :=
  (exists_min_image univ (fun a ↦ hammingDist v (inner a)) univ_nonempty).choose

/-- **Concatenated evaluation word.** A pair of addresses selects an outer symbol and then one
coordinate of its inner encoding. In particular the output alphabet is binary for a binary inner.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, p. 251, concatenates with Hadamard; here the pair-indexed construction is
independent of the two codes. -/
def concat (inner : A → J → B) (w : I → A) (u : I × J) := inner (w u.1) u.2

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype A] [Nonempty A]
  [DecidableEq A] [DecidableEq B]

/-- **Charge each incorrectly decoded block to actual corruptions.**
Suppose distinct inner symbols have relative distance at least $\Delta$. For any outer word and
any received array, $\Delta/2$ times the fraction of bad decoded outer symbols is at most the
total corrupted fraction. This inequality still holds for tied blocks, without assigning ties to
the sender. Outer addresses, inner coordinates and outer symbols range over finite nonempty sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, pp. 250–251, uses the Hadamard quarter radius; here the block count is proved
for arbitrary inner distance and adversarial corruption. -/
theorem block_charge (inner : A → J → B) {Δ : ℝ}
    (hd : ∀ a b, a ≠ b → Δ ≤ rel (inner a) (inner b)) (w : I → A) (y : I × J → B) :
    (Δ / 2) * rel w (fun i ↦ nearest inner (fun j ↦ y (i,j))) ≤ rel (concat inner w) y := by
  let m := Fintype.card J
  let N := Fintype.card I
  let v (i : I) (j : J) := y (i,j)
  let a i := nearest inner (v i)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hrow (i : I) : (if w i ≠ a i then Δ * m else 0) ≤
      2 * (hammingDist (inner (w i)) (v i) : ℝ) := by
    split_ifs with h
    · have hmin := (exists_min_image univ (fun z ↦ hammingDist (v i) (inner z))
          (univ_nonempty (α := A))).choose_spec.2 (w i) (mem_univ _)
      change hammingDist (v i) (inner (a i)) ≤ hammingDist (v i) (inner (w i)) at hmin
      have tri := hammingDist_triangle (inner (w i)) (v i) (inner (a i))
      rw [hammingDist_comm (v i) (inner (w i))] at hmin
      have hlo := (le_div_iff₀ hm).mp (hd _ _ h)
      exact hlo.trans (by exact_mod_cast (show hammingDist (inner (w i)) (inner (a i)) ≤
        2 * hammingDist (inner (w i)) (v i) by omega))
    · positivity
  have hs := sum_le_sum (s := univ) fun i _ ↦ hrow i
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum] at hs
  have flat : hammingDist (concat inner w) y = ∑ i, hammingDist (inner (w i)) (v i) := by
    unfold hammingDist; rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter, v, concat]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; congr 2
  unfold rel; rw [Fintype.card_prod, Nat.cast_mul, flat]
  change Δ / 2 * ((hammingDist w a : ℝ) / N) ≤ _ / ((N : ℝ) * m)
  apply (le_div_iff₀ (mul_pos hn hm)).mpr
  have he : Δ / 2 * ((hammingDist w a : ℝ) / N) * ((N : ℝ) * m) =
      ((hammingDist w a : ℝ) * (Δ * m)) / 2 := by field_simp
  rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  change (hammingDist w a : ℝ) * (Δ * m) ≤ _ at hs; linarith only [hs]

variable [Fintype R] [DecidableEq O]

/-- **Pointwise success and an execution budget.**
For a code with message positions $X$, `Local` requires success probability at least $2/3$ at
every requested position whenever the received word has relative error strictly below the stated
radius. The bound $q$ on queries holds on every tape and every oracle, including outside the
guaranteed radius, and the tape set is nonempty. The address set and the tape set are finite,
the tape is uniform, and the code and message alphabets need only decidable equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.35, p. 241, requires pointwise success; here the certificate also bounds every
execution's query count. -/
def Local (C : (X → O) → I → A) (D : X → R → Tree I A O) (ρ : ℝ) (q : ℕ) :=
  (∀ f g, rel (C f) g < ρ → ∀ x, (2 / 3 : ℝ) ≤
    (univ.filter fun r ↦ ((D x r).run g).1 = f x).card / (Fintype.card R : ℝ)) ∧
  (∀ x r g, ((D x r).run g).2 ≤ q) ∧ Nonempty R

/-- **Local concatenation transfer.**
Assume an outer decoder works at strict relative radius $\rho$ with at most $q$ symbol queries on
every path. For an inner code of relative distance at least $\Delta>0$, the simulated tree
decodes at strict radius $\rho\Delta/2$ with the same pointwise success. Each of its at most
$q|J|$ probes reads one inner coordinate; neither independence of errors nor nonadaptive outer
queries are required. The outer address, inner coordinate and outer symbol sets are finite and
nonempty, the tape set is finite, and the inner and message alphabets need only decidable
equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Theorem 7.51, pp. 250–251, gives an explicit binary family; here only the general transfer
and query cost are proved, not explicitness or bit complexity. -/
theorem transfer (C : (X → O) → I → A) (D : X → R → Tree I A O) {ρ Δ : ℝ} {q : ℕ}
    (outer : Local C D ρ q) (inner : A → J → B) (hΔ : 0 < Δ)
    (hd : ∀ a b, a ≠ b → Δ ≤ rel (inner a) (inner b)) :
    Local (fun f ↦ concat inner (C f)) (fun x r ↦ (D x r).simulate (nearest inner))
      (ρ * (Δ / 2)) (q * Fintype.card J) := by
  constructor
  · intro f y h x
    have hc := block_charge inner hd (C f) y
    have hg : rel (C f) (fun i ↦ nearest inner (fun j ↦ y (i,j))) < ρ := by
      exact (mul_lt_mul_iff_right₀ (half_pos hΔ)).mp (by linarith only [hc, h])
    simpa only [Tree.simulate_run] using outer.1 f _ hg x
  · refine ⟨?_, outer.2.2⟩; intro x r g; rw [Tree.simulate_run]
    exact Nat.mul_le_mul_right _ (outer.2.1 x r _)

/-- **The $1/48$ binary radius.**
Given a local $1/12$ outer decoder and a binary inner code of relative distance at least $1/2$, a
full-block nearest decoder yields a local $1/48$ decoder with at most $q|J|$ bit reads. The outer
code, its decoder, and inner distance are hypotheses; this arithmetic specialization is not a
construction of Vadhan's outer family. The outer address, inner coordinate and outer symbol sets
are finite and nonempty, the tape set is finite, and the message alphabet needs only decidable
equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.49, p. 250 and Theorem 7.51, p. 251; the source gives explicit families and a
polylogarithmic time bound, not just a query bound. -/
theorem binary_transfer (C : (X → O) → I → A) (D : X → R → Tree I A O) {q : ℕ}
    (outer : Local C D (1 / 12) q) (inner : A → J → Bool)
    (hd : ∀ a b, a ≠ b → (1 / 2 : ℝ) ≤ rel (inner a) (inner b)) :
    Local (fun f ↦ concat inner (C f)) (fun x r ↦ (D x r).simulate (nearest inner)) (1/48)
      (q * Fintype.card J) := by
  convert transfer C D outer inner (by norm_num : (0 : ℝ) < 1/2) hd using 1; norm_num

omit [Nonempty I] [Fintype A] [Nonempty A] in
/-- **Systematic positions turn correction into decoding.**
Let $i(x)$ be an outer coordinate storing the original message symbol at $x$. A corrector
recovering each codeword symbol with probability at least $2/3$ at strict radius $\rho$ becomes a
message decoder by calling it at $i(x)$, with the same pathwise query budget. The computation of
$i$ is not charged here. The tape set is finite and nonempty, and the outer address set is
finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Lemma 7.39, p. 243, states time $t+\mathrm{poly}(\log L)$; here reindexing preserves the
query bound for a supplied systematic map. -/
theorem systematic [Nonempty R] (C : (X → A) → I → A) (i : X → I) (hi : ∀ f x, C f (i x) = f x)
    (D : I → R → Tree I A A) {ρ : ℝ} {q : ℕ}
    (hc : ∀ f g, rel (C f) g < ρ → ∀ j, (2 / 3 : ℝ) ≤
      (univ.filter fun r ↦ ((D j r).run g).1 = C f j).card / (Fintype.card R : ℝ))
    (hb : ∀ j r g, ((D j r).run g).2 ≤ q) : Local C (fun x ↦ D (i x)) ρ q := by
  exact ⟨fun f g h x ↦ by simpa only [hi] using hc f g h (i x), fun x r g ↦ hb _ r g,
    inferInstance⟩

omit [Nonempty I] [Fintype A] [Nonempty A] in
/-- **Systematic readout with different message and code alphabets.**
Suppose reading the systematic coordinate $i(x)$ and applying a symbol map returns message symbol
$f(x)$. If a local corrector recovers each outer coordinate with probability at least $2/3$ from
strict corruption below $\rho$, there is a local message decoder with that same guarantee. It
uses exactly the same reads as the corrector on $i(x)$ on every path. In particular, bits may be
embedded as distinguished symbols of a larger outer alphabet, with any readout off their image.
The tape set is finite and nonempty, and the outer address set is finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.38 and Lemma 7.39, p. 243, allow embedded bits; here the index and symbol maps
are supplied and only query cost is tracked. -/
theorem systematic_readout [Nonempty R] (C : (X → O) → I → A) (i : X → I) (read : A → O)
    (hi : ∀ f x, read (C f (i x)) = f x) (D : I → R → Tree I A A) {ρ : ℝ} {q : ℕ}
    (hc : ∀ f g, rel (C f) g < ρ → ∀ j, (2 / 3 : ℝ) ≤
      (univ.filter fun r ↦ ((D j r).run g).1 = C f j).card / (Fintype.card R : ℝ))
    (hb : ∀ j r g, ((D j r).run g).2 ≤ q) :
    ∃ D' : X → R → Tree I A O, Local C D' ρ q ∧ ∀ x r g,
      (D' x r |>.run g) = (read ((D (i x) r |>.run g).1), (D (i x) r |>.run g).2) := by
  let D' (x : X) (r : R) := Tree.chain (D (i x) r) (fun a ↦ .ret (read a))
  have eq (x r g) : (D' x r |>.run g) =
      (read ((D (i x) r |>.run g).1), (D (i x) r |>.run g).2) := by
    simp [D', Tree.chain_run, Tree.run]
  refine ⟨D', ⟨?_, fun x r g ↦ by simpa only [eq] using hb (i x) r g, inferInstance⟩, eq⟩
  intro f g h x
  apply (hc f g h (i x)).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (Nat.cast_nonneg _))
  intro r hr; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [eq]; exact (congrArg read (mem_filter.mp hr).2).trans (hi f x)

end MathlibExt.InformationTheory.LocalConcatenationTransfer
