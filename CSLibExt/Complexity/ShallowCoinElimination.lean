/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Shallow amplification and nonuniform average-case coin fixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), pp. 271–272. The exercise asks for an AC-zero algorithm with small error
over uniform inputs and warns about amplification. The finite circuit construction, resource
bounds and nonuniform tape choice here do not supply a uniform machine to find the tapes.
-/

@[expose] public section
open Finset

namespace ShallowCoinElimination

/-- **Finite shared-wire circuits.** A `wire` selects input wires or constants. An `andGate` or
`orGate` has any finite fan-in (including zero), and `neg` is a single NOT. Series composition
reuses an entire output bus; a parallel bank produces one output per member. In particular an
outer gate can read a wire arbitrarily often without copying the circuit that produced it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26, p. 236, uses unbounded fan-in and signed input literals. The bus model
here uses free wires and constants and explicitly counts NOT gates. -/
inductive Net : Type → Type → Type 1
  | wire {I O : Type} [Finite O] (src : O → Bool ⊕ I) : Net I O
  | andGate (I : Type) [Fintype I] : Net I Unit
  | orGate (I : Type) [Fintype I] : Net I Unit
  | neg : Net Unit Unit
  | series {I J O} (a : Net I J) (b : Net J O) : Net I O
  | bank {I} (J : Type) [Fintype J] (v : J → Net I Unit) : Net I J

namespace Net

/-- **Wire values.** Evaluate the unbounded gates, using conjunction and disjunction over the
whole finite input bus. A bank evaluates its members on the same input and keeps their bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26, p. 236. These are the concrete circuit semantics used for the finite
result here. -/
def run : {I O : Type} → Net I O → (I → Bool) → O → Bool
  | _, _, @Net.wire _ _ _ s, x, j => (s j).elim id x
  | _, _, @Net.andGate _ _, x, _ => decide (∀ i, x i = true)
  | _, _, @Net.orGate _ _, x, _ => decide (∃ i, x i = true)
  | _, _, .neg, x, _ => !x ()
  | _, _, .series a b, x, j => b.run (a.run x) j
  | _, _, @Net.bank _ _ _ v, x, i => (v i).run x ()

/-- **Shared gate count.** Count AND, OR and NOT once each; series adds gate counts and a bank
sums its member sizes. Wiring, fan-out and hardwired constants cost zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 236. The exact size statements here use this convention. -/
def size : {I O : Type} → Net I O → ℕ
  | _, _, @Net.wire _ _ _ _ => 0
  | _, _, @Net.andGate _ _ | _, _, @Net.orGate _ _ | _, _, .neg => 1
  | _, _, .series a b => a.size + b.size
  | _, _, @Net.bank _ _ _ v => ∑ i, (v i).size

/-- **Layer depth.** Wiring is depth zero; AND, OR and NOT take one layer. Series schedules the
second circuit after the first and parallel members run together. This layer depth bounds every
gate path, even if some outputs could be computed earlier.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 236, defines path depth. Here this compositional schedule is counted explicitly, with
NOTs charged. -/
def depth : {I O : Type} → Net I O → ℕ
  | _, _, @Net.wire _ _ _ _ => 0
  | _, _, @Net.andGate _ _ | _, _, @Net.orGate _ _ | _, _, .neg => 1
  | _, _, .series a b => a.depth + b.depth
  | _, _, @Net.bank _ _ _ v => univ.sup fun i => (v i).depth

end Net

/-- **Strict majority as a monotone DNF.** For `r` input bits, put one AND on each subset of
size `r/2+1`, then OR those AND outputs. This uses no negated vote wires, even when votes are
the outputs of deep subcircuits. With no such subsets the OR is false, and ties return false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272, cautions about error reduction. This exact majority is used only on
a logarithmic number of bits, not on polynomial fan-in. -/
def majority (r : ℕ) : Net (Fin r) Unit :=
  let J := {s : Finset (Fin r) // s.card = r / 2 + 1}
  .series (.bank J fun s => .series (.wire fun i : s.val => .inr i.val) (.andGate s.val))
    (.orGate J)

/-- **Semantics, size and depth of the majority network.** Strictly more than half the inputs
are true exactly when one of the conjunctions accepts. There are at most $2^r+1$ AND/OR gates
and at most two layers, with no threshold gate primitive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272. These finite bounds for the explicit DNF are proved here and do not
give polynomial-size exact majority for polynomially many bits. -/
theorem majority_spec (r : ℕ) (v : Fin r → Bool) :
    (majority r).run v () = decide (r / 2 < #{i | v i = true}) ∧
    (majority r).size ≤ 2 ^ r + 1 ∧ (majority r).depth ≤ 2 := by
  let J := {s : Finset (Fin r) // s.card = r / 2 + 1}
  constructor
  · change decide (∃ s : J, decide (∀ i : s.val, v i.val = true) = true) = _
    rw [decide_eq_decide]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨s, hs⟩, hv⟩
      have sub : s ⊆ univ.filter fun i => v i = true := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, hv ⟨i, hi⟩⟩
      have := card_le_card sub; omega
    · intro h
      obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (show r / 2 + 1 ≤ #{i | v i = true} from h)
      refine ⟨⟨s, hcard⟩, ?_⟩
      exact fun i => (mem_filter.mp (hs i.prop)).2
  constructor
  · have h := Fintype.card_le_of_injective (fun s : J => s.val) Subtype.val_injective
    simpa [J, majority, Net.size] using Nat.add_le_add_right h 1
  · simp [majority, Net.depth, Finset.sup_le_iff]

/-- **Hardwired repeated circuit.** For a circuit `A` with free and random input wires, fix `r`
strings of random bits. All copies see the same free input, each uses its own fixed string,
and the majority stage reads their outputs without replicating any copy for fan-out.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272, asks about shallow derandomization. This circuit is nonuniform once
the strings are chosen. -/
def fixed {I R : Type} [Finite I] [Finite R] {r : ℕ} (A : Net (I ⊕ R) Unit)
    (tapes : Fin r → R → Bool) : Net I Unit :=
  .series (.bank (Fin r) fun j => .series (.wire (Sum.elim Sum.inr (fun i => .inl (tapes j i)))) A)
    (majority r)

/-- **Replication costs and verdict.** With `r` fixed tapes the constructed circuit costs at
most `r*A.size+2^r+1` gates, has layer depth at most `A.depth+2`, and computes the strict
majority of the `r` deterministic restrictions at each input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272. These are gate and layer bounds for the explicit construction here,
not a uniform algorithm for finding its constants. -/
theorem fixed_spec {I R : Type} [Finite I] [Finite R] {r : ℕ} (A : Net (I ⊕ R) Unit)
    (tapes : Fin r → R → Bool) (x : I → Bool) :
    (fixed A tapes).size ≤ r * A.size + 2 ^ r + 1 ∧
    (fixed A tapes).depth ≤ A.depth + 2 ∧ (fixed A tapes).run x () =
      decide (r / 2 < #{i | A.run (Sum.elim x (tapes i)) () = true}) := by
  have := majority_spec r (fun i => A.run (Sum.elim x (tapes i)) ())
  have eqv (i : Fin r) : (fun j => (Sum.elim Sum.inr (fun k => .inl (tapes i k)) j).elim id x) =
      Sum.elim x (tapes i) := by funext j; cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [fixed, Net.size, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change r * A.size + (majority r).size ≤ _
    omega
  · simp only [fixed, Net.depth, zero_add]
    exact Nat.add_le_add (Finset.sup_le fun _ _ => le_rfl) this.2.2
  · simpa only [fixed, Net.run, eqv] using this.1

private theorem bad_count {s : ℕ} (v : Fin (2 * s) → Bool) (b : Bool)
    (h : decide ((2 * s) / 2 < #{i | v i = true}) ≠ b) : s ≤ #{i | v i ≠ b} := by
  have H := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * s))))
    (fun i => v i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at H
  cases b <;> simp at h ⊢ <;> omega

/-- **Finite pointwise amplification on independent tapes.** For one target bit `b`, suppose
at least two thirds of a finite tape set produce `b` under `v`. For nonempty tape sets, among tuples
of `2s` independent uniform tapes the strict-majority failure fraction is at most $(25/27)^s$.
The integer inequality also covers an empty tape set and `s=0`; input independence is not needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272, warns about amplification. The explicit independent-roster tail
bound here is proved by a product-weight count. -/
theorem pointwise {R : Type} [Fintype R] (v : R → Bool) (b : Bool) (s : ℕ)
    (h : 2 * Fintype.card R ≤ 3 * #{r | v r = b}) :
    let bad (w : Fin (2 * s) → R) := decide ((2 * s) / 2 < #{i | v (w i) = true}) ≠ b
    #{w | bad w} * 27 ^ s ≤ Fintype.card (Fin (2 * s) → R) * 25 ^ s := by
  classical
  let Z (r : R) : ℕ := if v r = b then 3 else 9
  have avg : ∑ r, Z r ≤ 5 * Fintype.card R := by
    have hh := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun r => v r = b)
    simp only [Z, sum_ite, sum_const, smul_eq_mul, card_univ] at *; omega
  let weight (w : Fin (2 * s) → R) := ∏ i, Z (w i)
  have total : ∑ w, weight w ≤ (5 * Fintype.card R) ^ (2 * s) := by
    simp only [weight, ← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left avg _
  intro bad
  have high (w) (hw : bad w) : 27 ^ s ≤ weight w := by
    have e (i : Fin (2 * s)) : Z (w i) = 3 * (if v (w i) ≠ b then 3 else 1) := by simp [Z]
    rw [show (27 : ℕ) = 3 ^ 2 * 3 by decide, mul_pow, ← pow_mul]
    simp only [weight, e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite,
      one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (bad_count _ _ hw))
  let B := univ.filter bad
  have hb := calc ∑ _w ∈ B, 27 ^ s ≤ ∑ w ∈ B, weight w :=
                   sum_le_sum fun w hw => high w (mem_filter.mp hw).2
                 _ ≤ ∑ w, weight w := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                 _ ≤ _ := total
  rw [mul_pow, pow_mul (5 : ℕ), show (5 : ℕ) ^ 2 = 25 by decide, mul_comm (25 ^ s)] at hb
  simpa [B] using hb

private theorem fix_average {X W : Type} [Fintype X] [Fintype W] [Nonempty W]
    (bad : X → W → Bool) (n : ℕ) (h : ∀ x, #{w | bad x w = true} * n ≤ Fintype.card W) :
    ∃ w, #{x | bad x w = true} * n ≤ Fintype.card X := by
  by_contra! hn
  have lower := sum_lt_sum_of_nonempty (s := (univ : Finset W)) univ_nonempty (fun w _ => hn w)
  have upper := sum_le_sum (s := (univ : Finset X)) (fun x _ => h x)
  simp only [← sum_mul, sum_const, card_univ, smul_eq_mul] at lower upper
  have transpose : (∑ w, #{x | bad x w = true}) = ∑ x, #{w | bad x w = true} := by
    simp only [card_filter]; rw [sum_comm]
  rw [transpose] at lower
  nlinarith

private theorem scale (n : ℕ) : n * 25 ^ (10 * (n.log2 + 1)) ≤ 27 ^ (10 * (n.log2 + 1)) := by
  let k := n.log2 + 1
  calc
    _ ≤ 2 ^ k * 25 ^ (10 * k) := Nat.mul_le_mul_right _ Nat.lt_log2_self.le
    _ = (2 * 25 ^ 10) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ (27 ^ 10) ^ k := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul ..).symm

/-- **One roster for uniform-average derandomization.** On each `n>0` bit input, a randomized
circuit `A` is correct for at least two thirds of its `c`-bit tapes. With `r=20*(log₂ n+1)`
(where the logarithm is floored), on each fixed input at most a `1/n` fraction of uniform
independent rosters fail. There exists a *single* roster, independent of the input, whose
hardwired shallow circuit is wrong on at most a `1/n` fraction of all `n`-bit inputs. Its
size is at most `r*A.size + 2^20*n^20 + 1` and its layer depth at most `A.depth+2`.
The bounds on fractions are stated after multiplication, without rounding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(4), p. 272, asks for an AC⁰ algorithm with inverse-length average error. These
finite gate bounds use nonuniform hardwiring, not an efficient uniform procedure to construct the
circuits. -/
theorem derandomize (n c : ℕ) (hn : 0 < n) (A : Net (Fin n ⊕ Fin c) Unit)
    (f : (Fin n → Bool) → Bool)
    (h : ∀ x, 2 * Fintype.card (Fin c → Bool) ≤ 3 * #{t | A.run (Sum.elim x t) () = f x}) :
    let r := 20 * (n.log2 + 1)
    let Ω := Fin r → Fin c → Bool
    (∀ x, #{w : Ω | (fixed A w).run x () ≠ f x} * n ≤ Fintype.card Ω) ∧
      ∃ w : Ω, #{x | (fixed A w).run x () ≠ f x} * n ≤ 2 ^ n ∧
        (fixed A w).depth ≤ A.depth + 2 ∧
        (fixed A w).size ≤ r * A.size + 2 ^ 20 * n ^ 20 + 1 := by
  let k := n.log2 + 1
  let s := 10 * k
  let Ω := Fin (2 * s) → Fin c → Bool
  have rep : 20 * (n.log2 + 1) = 2 * s := by dsimp [s, k]; omega
  dsimp only; rw [rep]
  have hp (x : Fin n → Bool) : #{w : Ω | (fixed A w).run x () ≠ f x} * n ≤ Fintype.card Ω := by
    let bad (w : Ω) := (fixed A w).run x () ≠ f x
    have he : #{w | bad w} * 27 ^ s ≤ Fintype.card Ω * 25 ^ s := by
      simpa only [bad, (fixed_spec A _ x).2.2] using
        pointwise (fun t => A.run (Sum.elim x t) ()) (f x) s (h x)
    apply Nat.le_of_mul_le_mul_right (c := 25 ^ s) _ (by positivity)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (scale n)).trans he
  refine ⟨hp, ?_⟩
  obtain ⟨w, hw⟩ := fix_average (fun x (v : Ω) => decide ((fixed A v).run x () ≠ f x)) n
    (fun x => by simpa only [decide_eq_true_eq] using hp x)
  obtain ⟨hs, hd, _⟩ := fixed_spec A w (fun _ => false)
  have two : 2 ^ k ≤ 2 * n := by
    change 2 ^ (n.log2 + 1) ≤ 2 * n
    rw [pow_succ]; have := Nat.log2_self_le hn.ne'; omega
  have powBound : 2 ^ (2 * s) ≤ 2 ^ 20 * n ^ 20 := calc
    _ = (2 ^ k) ^ 20 := by rw [← pow_mul]; exact congrArg (2 ^ ·) (by dsimp [s]; omega)
    _ ≤ (2 * n) ^ 20 := Nat.pow_le_pow_left two _
    _ = _ := mul_pow ..
  exact ⟨w, by simpa using hw, hd, by omega⟩

end ShallowCoinElimination
