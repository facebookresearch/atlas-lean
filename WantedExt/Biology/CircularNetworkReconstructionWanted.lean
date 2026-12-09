/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.Machines.BlumShubSmale
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Interval.Finset.Fin

/-! # Robust reconstruction of circular split networks from distorted metrics -/

@[expose] public section

namespace WantedExt.Biology.CircularNetworkReconstructionWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A split is stored by its side excluding taxon zero, so complementary sides are not
counted twice. Positive weights and separation of distinct taxa follow the source's setting. -/
def IsNetwork {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : Prop :=
  S.Nonempty ∧
    (∀ A ∈ S, A.Nonempty ∧ (0 : Fin (n + 1)) ∉ A ∧ 0 < w A) ∧
    ∀ x y : Fin (n + 1), x ≠ y → ∃ A ∈ S, ¬ (x ∈ A ↔ y ∈ A)

/-- One ordering, starting at taxon zero, makes every canonical split side an interval. -/
def IsCircular {n : ℕ} (S : Finset (Finset (Fin (n + 1)))) : Prop :=
  ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧
    ∀ A ∈ S, ∃ p q : Fin (n + 1), 0 < p ∧ p ≤ q ∧ A = (Finset.Icc p q).image e

/-- For taxa `x`, `y` and a predicate `P` on splits, the sum of the weights `w(A)` of the splits `A`
of `S` that satisfy `P` and separate `x` from `y`; with `P` always true this is the network's
distance `d(x, y)` (Roch–Wang, Definition 4 and (4)). Roch and Wang define this, as (4), for a
weighted split network `S` with weights `w(A) > 0` (Definition 1). -/
noncomputable def restrictedDistance {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) (P : Finset (Fin (n + 1)) → Prop)
    (x y : Fin (n + 1)) : ℝ := by
  classical
  exact ∑ A ∈ S, if P A ∧ ¬ (x ∈ A ↔ y ∈ A) then w A else 0

/-- The minimum split weight. For `IsNetwork`, the set is finite and nonempty. -/
noncomputable def minimumWeight {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  sInf (w '' (S : Set (Finset (Fin (n + 1)))))

/-- Maximum over splits of the minimum compatible distance of a separating pair.
For `IsNetwork`, every minimum and maximum is over a finite nonempty set. -/
noncomputable def chordDepth {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  sSup {r | ∃ A ∈ S, r = sInf {d | ∃ x y : Fin (n + 1),
    ¬ (x ∈ A ↔ y ∈ A) ∧ d = restrictedDistance S w (Compatible A) x y}}

/-- Maximum total weight of splits incompatible with one network split. -/
noncomputable def maximumIncompatibility {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ := by
  classical
  exact sSup {r | ∃ A ∈ S, r = ∑ B ∈ S, if ¬ Compatible A B then w B else 0}

/-- For `τ, R > 0`, a dissimilarity `d̂` (symmetric, zero on the diagonal, values in `[0, ∞]`) is
`(τ, R)`-distorted when `d(x, y) < R + τ` or `d̂(x, y) < R + τ` implies that `d̂(x, y)` is finite
and `|d(x, y) - d̂(x, y)| < τ`, where `d` is the network's distance (Roch–Wang, Definition 6). -/
def IsDistorted {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) (τ R : ℝ)
    (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal) : Prop :=
  0 < τ ∧ 0 < R ∧ (∀ x y, dhat x y = dhat y x) ∧ (∀ x, dhat x x = 0) ∧
    ∀ x y, restrictedDistance S w (fun _ => True) x y < R + τ ∨
      dhat x y < ENNReal.ofReal (R + τ) →
      dhat x y ≠ ⊤ ∧ |restrictedDistance S w (fun _ => True) x y - (dhat x y).toReal| < τ

/-- The value this stack model assigns to an operation of `BSS.Arithmetic` on reals `x` and `y`:
`x + y`, `x - y`, `x * y` and `x / y`, with `x / 0 = 0` (the Blum–Shub–Smale machine instead gets
stuck on division by zero). -/
noncomputable def arithmeticValue : BSS.Arithmetic → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

/-- A finite-stack arithmetic program has rational constants, stack access, scalar arithmetic,
comparison with zero, jumps and halt. Each instruction is one unit-cost operation. -/
inductive Instruction (m : ℕ)
  | push : Fin m → ℚ → Instruction m
  | copy : Fin m → Fin m → Instruction m
  | drop : Fin m → Instruction m
  | arithmetic : Fin m → BSS.Arithmetic → Instruction m
  | branch : Fin m → ℕ → ℕ → Instruction m
  | jump : ℕ → Instruction m
  | halt : Instruction m

/-- Program counter and the finitely many real-valued stacks. -/
structure Configuration (m : ℕ) where
  pc : ℕ
  stack : Fin m → List ℝ

/-- One step of a program on a configuration. The instruction at the program counter acts on stack
`s`, whose head is its top, and every instruction except `branch`, `jump` and `halt` then moves to
the next instruction. `push s q` pushes the rational `q`; `copy s t` pushes the top of `s` onto `t`;
`drop s` pops `s`; `arithmetic s op` replaces the top `y` of `s` and the entry `x` below it by
`op(x, y)`; `branch s yes no` goes to `yes` when the top of `s` is at most `0`, and to `no`
otherwise, without popping; `jump target` goes to `target`. An empty stack reads as `0`. `halt` and
a program counter past the end of the program leave the configuration unchanged; invalid program
counters do not count as successful halts. -/
noncomputable def step {m : ℕ} (code : List (Instruction m))
    (c : Configuration m) : Configuration m := by
  classical
  exact match code[c.pc]? with
    | some (.push s q) => ⟨c.pc + 1, Function.update c.stack s ((q : ℝ) :: c.stack s)⟩
    | some (.copy s t) =>
        ⟨c.pc + 1, Function.update c.stack t ((c.stack s).headD 0 :: c.stack t)⟩
    | some (.drop s) => ⟨c.pc + 1, Function.update c.stack s (c.stack s).tail⟩
    | some (.arithmetic s op) => ⟨c.pc + 1, Function.update c.stack s
        (arithmeticValue op ((c.stack s).tail.headD 0) ((c.stack s).headD 0) :: (c.stack s).drop 2)⟩
    | some (.branch s yes no) => ⟨if (c.stack s).headD 0 ≤ 0 then yes else no, c.stack⟩
    | some (.jump target) => ⟨target, c.stack⟩
    | _ => c

/-- Encode an extended nonnegative estimate by an infinity flag and its finite value. -/
noncomputable def encodeEstimate (d : ENNReal) : List ℝ := by
  classical
  exact [if d = ⊤ then 1 else 0, d.toReal]

/-- Input contains only the taxon count, tolerance, supplied depth and incompatibility bounds,
and the dissimilarity matrix in row order; it contains no splits or weights. -/
noncomputable def encodeInput {n : ℕ} (τ Δ Ω : ℝ)
    (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal) : List ℝ :=
  [((n + 1 : ℕ) : ℝ), τ, Δ, Ω] ++
    (List.ofFn fun x : Fin (n + 1) =>
      (List.ofFn fun y : Fin (n + 1) => encodeEstimate (dhat x y)).flatten).flatten

/-- Output is a list of rows, each consisting of a weight and one membership bit per taxon. -/
noncomputable def encodeOutput {n : ℕ} (rows : List (Finset (Fin (n + 1)) × ℝ)) : List ℝ :=
  (rows.map fun row => row.2 ::
    List.ofFn (fun x : Fin (n + 1) => if x ∈ row.1 then 1 else 0)).flatten

/-- A finite arithmetic-and-comparison program reconstructs every circular split network from
a distorted metric when `τ < ε / 4` and `R > 3Δ + 7Ω + (5/2)ε`. Its number of primitive steps
is bounded by one polynomial in the number of taxa, uniformly over networks and inputs.
The reconstructed splits are exact, distinct and canonically oriented; all weight estimates
are positive and differ from the true weights by strictly less than `2τ`.

As in the source, taxa are finite, distinct taxa are separated, the split family is nonempty,
and tolerance and radius are positive. Dissimilarities are symmetric with zero diagonal and
may take the value infinity. The supplied `Δ` and `Ω` are upper bounds: choosing `chordDepth S w`
and `maximumIncompatibility S w` gives the displayed theorem. Section 2 explicitly supplies
these parameters to the algorithm. Polynomial time uses exact scalar arithmetic and
comparisons, with each stack instruction charged; it is not a claim about real-number bit
encodings. The source's `O(n^8)` algorithm gives polynomial time in this stack model as well
by polynomial overhead for sequential data access.

Source: Sebastien Roch and Kun-Chieh Wang, "Circular Networks from Distorted Metrics" (2017),
Sections 1.1–1.2, Theorem 1, Algorithm 2, and Section 3 (correctness, exhaustivity and weight
estimates), https://doi.org/10.48550/arXiv.1707.05722.
Published in Lecture Notes in Computer Science (2018), 167–176,
https://doi.org/10.1007/978-3-319-89929-9_11. -/
public theorem_wanted circularNetwork_reconstruction :
  ∃ (m : ℕ) (input output : Fin m) (code : List (Instruction m)) (C k : ℕ),
    ∀ (n : ℕ) (S : Finset (Finset (Fin (n + 1)))) (w : Finset (Fin (n + 1)) → ℝ)
      (τ R Δ Ω : ℝ) (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal)
      (hN : IsNetwork S w) (hCircular : IsCircular S) (hDistorted : IsDistorted S w τ R dhat)
      (hDepth : chordDepth S w ≤ Δ) (hIncompatibility : maximumIncompatibility S w ≤ Ω)
      (hTolerance : τ < minimumWeight S w / 4)
      (hRadius : R > 3 * Δ + 7 * Ω + (5 / 2 : ℝ) * minimumWeight S w),
      ∃ (t : ℕ) (rows : List (Finset (Fin (n + 1)) × ℝ)),
        t ≤ C * (n + 2) ^ k ∧
        let final := (step code)^[t]
          ⟨0, Function.update (fun _ => []) input (encodeInput τ Δ Ω dhat)⟩
        code[final.pc]? = some .halt ∧ final.stack output = encodeOutput rows ∧
        (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).toFinset = S ∧
        ∀ row ∈ rows, 0 < row.2 ∧ |row.2 - w row.1| < 2 * τ

end WantedExt.Biology.CircularNetworkReconstructionWanted
