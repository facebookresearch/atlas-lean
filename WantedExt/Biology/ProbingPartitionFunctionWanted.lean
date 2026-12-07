/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace WantedExt.Biology.ProbingPartitionFunctionWanted

open Cslib.Bioinformatics.RNA.PartitionFunction

universe u v

/-- Local factors of the loop model; `paired i j` includes both endpoint penalties. -/
inductive Atom where
  | unpaired (i : ℕ)
  | paired (i j : ℕ)
  | hairpin (i j : ℕ)
  | interior (i j k l : ℕ)
  | multiInit
  | multiBranch
  | multiUnpaired

/-- Positions used by a local factor. -/
def Atom.positions : Atom → List ℕ
  | .unpaired i => [i]
  | .paired i j | .hairpin i j => [i, j]
  | .interior i j k l => [i, j, k, l]
  | _ => []

/-- A memoized sum/product instruction; operands index earlier instructions. -/
inductive Gate where
  | input (a : Atom)
  | zero
  | one
  | add (a b : ℕ)
  | mul (a b : ℕ)

/-- A nonempty acyclic program with all local factors inside the sequence. -/
def WellFormed (n : ℕ) (code : List Gate) : Prop :=
  code ≠ [] ∧ ∀ (k : ℕ) (g : Gate), code[k]? = some g →
    match g with
    | .input a => ∀ i ∈ a.positions, i < n
    | .add a b | .mul a b => a < k ∧ b < k
    | _ => True

/-- Forward values, stored once per instruction. -/
def insideValues {K : Type v} [CommSemiring K] (code : List Gate)
    (input : Atom → K) : Array K :=
  code.foldl (fun (values : Array K) (g : Gate) => values.push (match g with
    | .input a => input a
    | .zero => 0
    | .one => 1
    | .add a b => values.getD a 0 + values.getD b 0
    | .mul a b => values.getD a 0 * values.getD b 0)) #[]

/-- The last instruction is the full-sequence inside value. -/
def inside {K : Type v} [CommSemiring K] (code : List Gate) (input : Atom → K) : K :=
  (insideValues code input).getD (code.length - 1) 0

/-- Accumulate a contribution at a table entry. -/
def addAt {K : Type v} [CommSemiring K] (table : Array K) (i : ℕ) (x : K) : Array K :=
  table.set! i (table.getD i 0 + x)

/-- One reverse pass computes all pair masses. An input's adjoint is multiplied by its
pair factor, so the table contains restricted masses before normalization. -/
def outside (n : ℕ) (code : List Gate) (input : Atom → ℝ) : Array ℝ :=
  let values := insideValues code input
  let gates := code.toArray
  let initial := ((Array.replicate code.length (0 : ℝ)).set! (code.length - 1) 1,
    Array.replicate (n * n) (0 : ℝ))
  ((List.range code.length).reverse.foldl (fun state k =>
    let adj := state.1
    let masses := state.2
    let a := adj.getD k 0
    match gates.getD k .zero with
    | .add i j => (addAt (addAt adj i a) j a, masses)
    | .mul i j =>
        (addAt (addAt adj i (a * values.getD j 0)) j (a * values.getD i 0), masses)
    | .input (.paired i j) => (adj, addAt masses (i * n + j) (input (.paired i j) * a))
    | _ => (adj, masses)) initial).2

/-- Work bound in the unit-cost arithmetic/random-access model: forward and reverse
traversals, their tables, and initialization of the table of all pair masses. -/
def work (n : ℕ) (code : List Gate) : ℕ := 32 * code.length + n * n

/-- An unpaired run, optionally inside an affine multiloop. -/
def runFactor {K : Type v} [CommSemiring K] (input : Atom → K)
    (i len : ℕ) (multi : Bool) : K :=
  ∏ k : Fin len, input (.unpaired (i + k.val)) * if multi then input .multiUnpaired else 1

/-- Closed-pair, one-branch and two-branch multiloop, and exterior inside states. -/
structure InsideState (K : Type v) where
  closed : K
  multiOne : K
  multiTwo : K
  exterior : K

/-- McCaskill's loop recurrence on half-open intervals. The two multiloop states require
at least one and at least two branches respectively; arbitrary interior-loop sizes are
allowed. Direct recursive evaluation is a specification, with memoization supplied by the
wanted finite program. -/
noncomputable def mccaskillInside {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m : ℕ) (s : List B) {K : Type v} [CommSemiring K] (input : Atom → K)
    (len : ℕ) : ℕ → InsideState K :=
  Nat.strongRecOn len fun len rec => fun i =>
    match len with
    | 0 => ⟨0, 0, 0, 1⟩
    | n + 1 =>
      let j := i + n
      let v := if 0 < n ∧ i + m < j ∧ CanPair pair s i j then
        input (.paired i j) *
          (input (.hairpin i j) * runFactor input (i + 1) (n - 1) false +
            (∑ k : Fin (n - 1), ∑ l : Fin (n - 1), if h : k.val < l.val then
              input (.interior i j (i + 1 + k.val) (i + 1 + l.val)) *
                runFactor input (i + 1) k.val false *
                runFactor input (i + 2 + l.val) (n - 1 - (l.val + 1)) false *
                (rec (l.val - k.val + 1) (by omega) (i + 1 + k.val)).closed
              else 0) +
            input .multiInit * (rec (n - 1) (by omega) (i + 1)).multiTwo)
        else 0
      let next := rec n (by omega) (i + 1)
      let closed := fun k : Fin (n + 1) => if h : k.val = n then v
        else (rec (k.val + 1) (by omega) i).closed
      let rest := fun k : Fin (n + 1) => rec (n - k.val) (by omega) (i + k.val + 1)
      ⟨v,
        input (.unpaired i) * input .multiUnpaired * next.multiOne +
          ∑ k : Fin (n + 1), closed k * input .multiBranch *
            (runFactor input (i + k.val + 1) (n - k.val) true + (rest k).multiOne),
        input (.unpaired i) * input .multiUnpaired * next.multiTwo +
          ∑ k : Fin (n + 1), closed k * input .multiBranch * (rest k).multiOne,
        input (.unpaired i) * next.exterior +
          ∑ k : Fin (n + 1), closed k * (rest k).exterior⟩

/-- The directly enclosed pairs, which are the branches of the loop closed by `p`. -/
def children (P : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  P.filter fun q => p.1 < q.1 ∧ q.2 < p.2 ∧
    ∀ r ∈ P, p.1 < r.1 → r.2 < p.2 → ¬ (r.1 < q.1 ∧ q.2 < r.2)

/-- Both endpoints are paired positions. -/
abbrev IsPaired (P : Finset (ℕ × ℕ)) (i : ℕ) : Prop :=
  ∃ p ∈ P, p.1 = i ∨ p.2 = i

/-- Hairpin, interior, or affine multiloop factor. The exterior-loop factor is one. -/
noncomputable def loopFactor {K : Type v} [CommSemiring K] (input : Atom → K)
    (P : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : K :=
  let br := children P p
  if br.card = 0 then input (.hairpin p.1 p.2)
  else if h : br.card = 1 then
    let q := (Finset.card_eq_one.mp h).choose
    input (.interior p.1 p.2 q.1 q.2)
  else
    input .multiInit * input .multiBranch ^ br.card *
      input .multiUnpaired ^ (p.2 - p.1 - 1 - ∑ q ∈ br, (q.2 - q.1 + 1))

/-- Every unpaired position contributes once, including exterior positions; every pair
contributes its endpoint factor and its closing-loop factor. Contiguous unpaired runs
therefore contribute the product of their position factors. -/
noncomputable def structureWeight {K : Type v} [CommSemiring K] (n : ℕ)
    (input : Atom → K) (P : Finset (ℕ × ℕ)) : K :=
  (∏ i ∈ Finset.range n, if IsPaired P i then 1 else input (.unpaired i)) *
    ∏ p ∈ P, input (.paired p.1 p.2) * loopFactor input P p

/-- Nearest-neighbour loop energy, with affine multiloops and zero exterior energy.
The values of `E` on `paired` and `unpaired` atoms are unused. -/
noncomputable def freeEnergy (E : Atom → ℝ) (P : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ P,
    let br := children P p
    if br.card = 0 then E (.hairpin p.1 p.2)
    else if h : br.card = 1 then
      let q := (Finset.card_eq_one.mp h).choose
      E (.interior p.1 p.2 q.1 q.2)
    else
      E .multiInit + E .multiBranch * br.card +
        E .multiUnpaired * ((p.2 - p.1 - 1 - ∑ q ∈ br, (q.2 - q.1 + 1) : ℕ) : ℝ)

/-- Local discrepancy; `true` means unpaired. Values outside the sequence are unused. -/
noncomputable def discrepancy {n : ℕ} (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (i : ℕ) (status : Bool) : ℝ :=
  if h : i < n then δ ⟨i, h⟩ (q ⟨i, h⟩) status else 0

/-- Total probing discrepancy over every nucleotide. -/
noncomputable def probingDistance {n : ℕ} (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (P : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i : Fin n, discrepancy q δ i (decide (¬ IsPaired P i))

/-- Dimensionless probing scaling: `β` multiplies discrepancy without division by `RT`. -/
noncomputable def probingWeight {n : ℕ} (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (β : ℝ) (P : Finset (ℕ × ℕ)) : ℝ :=
  ∏ i : Fin n, Real.exp (-β * discrepancy q δ i (decide (¬ IsPaired P i)))

/-- The product of local probing weights equals the exponential of their total penalty. -/
theorem probingWeight_eq_exp {n : ℕ} (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (β : ℝ) (P : Finset (ℕ × ℕ)) :
    probingWeight q δ β P = Real.exp (-β * probingDistance q δ P) := by
  simp only [probingWeight, ← Real.exp_sum, probingDistance, Finset.mul_sum]

/-- Per-position and both-endpoint weights, alongside the loop Boltzmann factors. -/
noncomputable def boltzmannInputs {n : ℕ} (E : Atom → ℝ) (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (β R T : ℝ) : Atom → ℝ
  | .unpaired i => Real.exp (-β * discrepancy q δ i true)
  | .paired i j =>
      Real.exp (-β * discrepancy q δ i false) * Real.exp (-β * discrepancy q δ j false)
  | a => Real.exp (-E a / (R * T))

/-- The same inputs in the min-plus semiring. Dimensionless `β` gives pseudo-energy
`RT * β * δ`, so the minimized physical energy is `E(S) + RT * β * d(S,q)`. -/
noncomputable def energyInputs {n : ℕ} (E : Atom → ℝ) (q : Fin n → ℝ)
    (δ : Fin n → ℝ → Bool → ℝ) (β R T : ℝ) : Atom → MinTropical (WithTop ℝ)
  | .unpaired i => MinTropical.trop (((R * T) * β * discrepancy q δ i true : ℝ) : WithTop ℝ)
  | .paired i j => MinTropical.trop
      (((R * T) * β * (discrepancy q δ i false + discrepancy q δ j false) : ℝ) : WithTop ℝ)
  | a => MinTropical.trop ((E a : ℝ) : WithTop ℝ)

/-- The probing-weighted partition over the prerequisite's full finite ensemble. -/
noncomputable def partitionFunction {B : Type u} (pair : B → B → Prop) (m : ℕ)
    (s : List B) (E : Atom → ℝ) (q : Fin s.length → ℝ)
    (δ : Fin s.length → ℝ → Bool → ℝ) (β R T : ℝ) : ℝ :=
  ∑ P ∈ structures pair m s, Real.exp (-freeEnergy E P / (R * T)) * probingWeight q δ β P

/-- Restricted pair mass divided by the full weighted partition. -/
noncomputable def pairProb {B : Type u} (pair : B → B → Prop) (m : ℕ)
    (s : List B) (E : Atom → ℝ) (q : Fin s.length → ℝ)
    (δ : Fin s.length → ℝ → Bool → ℝ) (β R T : ℝ) (i j : ℕ) : ℝ :=
  (∑ P ∈ structures pair m s with (i, j) ∈ P,
    Real.exp (-freeEnergy E P / (R * T)) * probingWeight q δ β P) /
      partitionFunction pair m s E q δ β R T

/-- Probing-weighted McCaskill folding in the nearest-neighbour loop model admits a
memoized acyclic sum/product program, uniformly over all local factors. Its inside value
is the full partition, and one reverse outside traversal gives all normalized pair
marginals. The same program over the min-plus semiring minimizes the loop energy plus
the probing pseudo-energy. All nucleotide weights, including exterior unpaired positions
and both pair endpoints, are included. Zero probing strength recovers the unweighted
loop-energy ensemble.

The cost model counts arithmetic operations and random-access table operations at unit
cost, with constant-cost local factors. Unbounded interior-loop size gives `O(n^4)` work;
the schedule and its work bound are independent of probing data and strength, including
the unweighted instance. Affine multiloops and zero exterior energy are used; dangling
ends, terminal mismatches, and coaxial stacking are excluded. The input `q` is already
normalized; the standard absolute discrepancy is the instance
`δ i x status = |(if status then 1 else 0) - x|`.

Source: K. Zarringhalam, M. M. Meyer, I. Dotu, J. H. Chuang and P. Clote,
"Integrating Chemical Footprinting Data into RNA Secondary Structure Prediction",
PLoS ONE 7(10) (2012), e45160, Methods, Definition 1 and Eqs. (2)–(8),
https://doi.org/10.1371/journal.pone.0045160. -/
public theorem_wanted exists_probingFoldingProgram {B : Type u}
    (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    ∃ C : ℕ, ∀ s : List B, ∃ code : List Gate,
      WellFormed s.length code ∧
      work s.length code ≤ C * (s.length + 1) ^ 4 ∧
      (∀ (K : Type v) [CommSemiring K] (input : Atom → K),
        inside code input = (mccaskillInside pair m s input s.length 0).exterior ∧
        (mccaskillInside pair m s input s.length 0).exterior =
          ∑ P ∈ structures pair m s, structureWeight s.length input P) ∧
      (∀ (E : Atom → ℝ) (q : Fin s.length → ℝ)
          (δ : Fin s.length → ℝ → Bool → ℝ) (β R T : ℝ)
          (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
          (hδ : ∀ i status, 0 ≤ δ i (q i) status)
          (hβ : 0 ≤ β) (hR : 0 < R) (hT : 0 < T),
        (∀ P ∈ structures pair m s,
          structureWeight s.length (boltzmannInputs E q δ β R T) P =
            Real.exp (-freeEnergy E P / (R * T)) * probingWeight q δ β P) ∧
        0 < partitionFunction pair m s E q δ β R T ∧
        partitionFunction pair m s E q δ 0 R T =
          ∑ P ∈ structures pair m s, Real.exp (-freeEnergy E P / (R * T)) ∧
        inside code (boltzmannInputs E q δ β R T) =
          partitionFunction pair m s E q δ β R T ∧
        (∀ i j : Fin s.length,
          (outside s.length code (boltzmannInputs E q δ β R T)).getD
              (i.val * s.length + j.val) 0 / inside code (boltzmannInputs E q δ β R T) =
            pairProb pair m s E q δ β R T i j) ∧
        MinTropical.untrop (inside code (energyInputs E q δ β R T)) =
          (structures pair m s).inf (fun P =>
            ((freeEnergy E P + (R * T) * β * probingDistance q δ P : ℝ) : WithTop ℝ)))

end WantedExt.Biology.ProbingPartitionFunctionWanted
