/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Order.Dilworth
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-! # Minimum-price chain partitions and towers of antichains -/

@[expose] public section

namespace WantedExt.Biology.MinimumPriceChainPartitionWanted

open scoped BigOperators

/-- The partial order induced by directed reachability, including length-zero paths. -/
@[instance_reducible] def reachabilityOrder {n : ℕ} (D : Digraph (Fin n)) (hD : D.IsAcyclic) :
    PartialOrder (Fin n) where
  le := Relation.ReflTransGen D.Adj
  lt a b := Relation.ReflTransGen D.Adj a b ∧ ¬ Relation.ReflTransGen D.Adj b a
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b hab hba := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with h | h
    · exact h.symm
    · exact False.elim (hD a (Relation.TransGen.trans_left h hba))

/-- Width is the largest antichain cardinality in the reachability order. -/
noncomputable def width {n : ℕ} (D : Digraph (Fin n)) (hD : D.IsAcyclic) : ℕ :=
  letI := reachabilityOrder D hD
  MathlibExt.Combinatorics.Order.DilworthWanted.maxAntichainSize (Fin n)

/-- A partition into nonempty chains; distinct members are comparable by positive-length paths. -/
structure ChainPartition {n : ℕ} (D : Digraph (Fin n)) where
  partition : Finpartition (Finset.univ : Finset (Fin n))
  chains : ∀ C ∈ partition.parts, IsChain (Relation.TransGen D.Adj) (C : Set (Fin n))

/-- Chain prices use the maximum weight, and partition price is their sum. -/
def partitionPrice {n : ℕ} {D : Digraph (Fin n)} (π : Fin n → ℕ)
    (P : ChainPartition D) : ℕ :=
  ∑ C ∈ P.partition.parts, C.sup π

/-- Layer `i` has size `i + 1`; the layers need not be nested. -/
structure Tower {n : ℕ} (D : Digraph (Fin n)) (hD : D.IsAcyclic) where
  layers : Fin (width D hD) → Finset (Fin n)
  antichains : ∀ i, IsAntichain (Relation.TransGen D.Adj) (layers i : Set (Fin n))
  card_layers : ∀ i, (layers i).card = i.val + 1

/-- Every tower layer is nonempty, including when some weights are zero. -/
theorem Tower.layerNonempty {n : ℕ} {D : Digraph (Fin n)} {hD : D.IsAcyclic}
    (T : Tower D hD) (i : Fin (width D hD)) : (T.layers i).Nonempty :=
  Finset.card_pos.mp (by rw [T.card_layers]; exact Nat.succ_pos _)

/-- The sum of the minimum vertex weight in each layer; the empty tower has value zero. -/
noncomputable def towerValue {n : ℕ} {D : Digraph (Fin n)} {hD : D.IsAcyclic}
    (π : Fin n → ℕ) (T : Tower D hD) : ℕ :=
  ∑ i, (T.layers i).inf' (T.layerNonempty i) π

/-- Weights are nondecreasing along arcs, rather than only along a selected chain. -/
def MonotoneWeights {n : ℕ} (D : Digraph (Fin n)) (π : Fin n → ℕ) : Prop :=
  ∀ u v, D.Adj u v → π u ≤ π v

/-- An attaining min–max pair whose partition also has minimum cardinality. -/
def OptimalPair {n : ℕ} {D : Digraph (Fin n)} {hD : D.IsAcyclic}
    (π : Fin n → ℕ) (P : ChainPartition D) (T : Tower D hD) : Prop :=
  partitionPrice π P = towerValue π T ∧
    IsLeast (Set.range (partitionPrice (D := D) π)) (partitionPrice π P) ∧
    IsGreatest (Set.range (towerValue (D := D) (hD := hD) π)) (towerValue π T) ∧
    P.partition.parts.card = width D hD ∧
    ∀ Q : ChainPartition D, P.partition.parts.card ≤ Q.partition.parts.card

/-- Integer word-RAM instructions, each costing one step. Weight comparison uses two
vertex indices held in registers and exposes only their comparison result. -/
inductive Instruction where
  | constant (dst : ℕ) (value : ℤ)
  | add (dst left right : ℕ)
  | subtract (dst left right : ℕ)
  | multiply (dst left right : ℕ)
  | divide (dst left right : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)
  | branch (left right yes no : ℕ)
  | compareWeight (left right yes no : ℕ)
  | halt

/-- A RAM configuration; arbitrary-size weights are held separately, never in these cells. -/
structure Configuration where
  pc : ℕ
  registers : ℕ → ℤ
  memory : ℕ → ℤ

/-- With fixed `k`, words and addresses require only `O(log(n + 2))` bits. -/
def wordBound (n k : ℕ) : ℕ := (n + 2) ^ k

/-- Only nonnegative word-sized integers can name memory cells or vertices. -/
def addressOf (bound : ℕ) (z : ℤ) : Option ℕ :=
  if 0 ≤ z ∧ z.toNat ≤ bound then some z.toNat else none

/-- One instruction is executed. Numeric writes exceeding the word bound, division by
zero, and invalid addresses or vertex indices have no successor. Multiplication and
division operate only on word-sized integers; weights permit comparison alone. -/
def step {n : ℕ} (k : ℕ) (π : Fin n → ℕ) (program : List Instruction)
    (state : Option Configuration) : Option Configuration := state.bind fun s =>
  let bound := wordBound n k
  let write := fun dst (value : ℤ) =>
    if value.natAbs ≤ bound ∧ dst ≤ bound then
      some { s with pc := s.pc + 1, registers := Function.update s.registers dst value }
    else none
  match program[s.pc]? with
  | none | some .halt => none
  | some (.constant dst value) => write dst value
  | some (.add dst left right) => write dst (s.registers left + s.registers right)
  | some (.subtract dst left right) => write dst (s.registers left - s.registers right)
  | some (.multiply dst left right) => write dst (s.registers left * s.registers right)
  | some (.divide dst left right) =>
    if s.registers right = 0 then none else write dst (s.registers left / s.registers right)
  | some (.load dst address) =>
    (addressOf bound (s.registers address)).bind fun a => write dst (s.memory a)
  | some (.store address src) =>
    (addressOf bound (s.registers address)).bind fun a =>
      if (s.registers src).natAbs ≤ bound then
        some { s with pc := s.pc + 1, memory := Function.update s.memory a (s.registers src) }
      else none
  | some (.branch left right yes no) =>
    some { s with pc := if s.registers left ≤ s.registers right then yes else no }
  | some (.compareWeight left right yes no) =>
    (addressOf bound (s.registers left)).bind fun u =>
      (addressOf bound (s.registers right)).bind fun v =>
        if hu : u < n then
          if hv : v < n then
            some { s with pc := if π ⟨u, hu⟩ ≤ π ⟨v, hv⟩ then yes else no }
          else none
        else none

/-- Execution time counts the steps of the bounded-word semantics. -/
def run {n : ℕ} (k : ℕ) (π : Fin n → ℕ) (program : List Instruction)
    (memory : ℕ → ℤ) : ℕ → Option Configuration
  | 0 => some ⟨0, fun _ => 0, memory⟩
  | t + 1 => step k π program (run k π program memory t)

open Classical in
/-- Input layout: the vertex count followed by its Boolean adjacency matrix. Weights
are a separate read-only comparison input, so their bit lengths are unrestricted. -/
def EncodesInput {n : ℕ} (D : Digraph (Fin n)) (memory : ℕ → ℤ) : Prop :=
  memory 0 = (n : ℤ) ∧
    (∀ u v : Fin n, memory (1 + u.val * n + v.val) = if D.Adj u v then 1 else 0) ∧
    ∀ a : ℕ, 1 + n * n ≤ a → memory a = 0

open Classical in
/-- Chain labels and a width-by-vertex Boolean matrix record the partition and tower. -/
def EncodesOutput {n : ℕ} {D : Digraph (Fin n)} {hD : D.IsAcyclic}
    (P : ChainPartition D) (T : Tower D hD) (memory : ℕ → ℤ) : Prop :=
  let base := 1 + n * n
  P.partition.parts = (Finset.univ : Finset (Fin n)).image
      (fun v => Finset.univ.filter fun u => memory (base + u.val) = memory (base + v.val)) ∧
    ∀ i v, memory (base + n + i.val * n + v.val) = if v ∈ T.layers i then 1 else 0

/-- Soft-`O(n^exponent)` permits a fixed power of `log(n + 2)` in an ordinary big-O bound. -/
def SoftPolynomialBound (time : ℕ → ℕ) (exponent : ℝ) : Prop :=
  ∃ k : ℕ, Asymptotics.IsBigO Filter.atTop (fun n => (time n : ℝ))
    (fun n => Real.rpow (n : ℝ) exponent * Real.log ((n : ℝ) + 2) ^ k)

/-- Two integer matrices follow the dimension; all remaining cells initially contain zero. -/
def EncodesMatrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (memory : ℕ → ℤ) : Prop :=
  memory 0 = (n : ℤ) ∧
    (∀ i j, memory (1 + i.val * n + j.val) = A i j) ∧
    (∀ i j, memory (1 + n * n + i.val * n + j.val) = B i j) ∧
    ∀ a : ℕ, 1 + 2 * n * n ≤ a → memory a = 0

/-- An exponent achieved by uniform matrix multiplication on polynomially bounded
integer entries in the same word RAM. For each fixed input word exponent there is a
program, a fixed working word exponent, and an ordinary `O(n^τ)` step bound. No weight
information is available to this program. This is an achievable exponent, not an infimum. -/
def AchievableMatrixExponent (τ : ℝ) : Prop :=
  ∀ inputExponent : ℕ, ∃ (k : ℕ) (program : List Instruction) (time : ℕ → ℕ),
    inputExponent ≤ k ∧
    Asymptotics.IsBigO Filter.atTop (fun n => (time n : ℝ))
      (fun n => Real.rpow (n : ℝ) τ) ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, (A i j).natAbs ≤ wordBound n inputExponent ∧
        (B i j).natAbs ≤ wordBound n inputExponent) →
      ∀ memory : ℕ → ℤ, EncodesMatrices A B memory →
        ∃ (t : ℕ) (s : Configuration), t + 1 ≤ time n ∧
          run k (fun _ : Fin n => 0) program memory t = some s ∧
          program[s.pc]? = some .halt ∧
          ∀ i j : Fin n, s.memory (1 + 2 * n * n + i.val * n + j.val) = (A * B) i j

/-- For every finite DAG and nonnegative integer weights, every chain partition price
bounds every tower value. For arc-monotone weights the minimum price equals the maximum
value, attained by a pair whose partition has exactly the width many chains and hence
minimum cardinality. For every achievable matrix multiplication exponent `τ`, a uniform
word-RAM program computes such a pair in `Õ(n^(τ + 1))` steps. The program and its fixed
word exponent may depend on `τ`. Numeric cells and addresses are polynomially bounded
in `n`; arbitrary-size weights are accessed only through unit-cost comparisons. The
bound counts word operations and weight comparisons, not the bit cost of comparing
weights. No attainment of the infimum of matrix multiplication exponents is assumed.
The finiteness assumption is that of the source; empty DAGs and zero weights are allowed.

Source: Hujdurović, Husić, Milanič, Rizzi, and Tomescu,
"Perfect phylogenies via branchings in acyclic digraphs and a generalization of Dilworth's
theorem", Sections 3.1–3.2, arXiv:1701.05492 (2017),
https://doi.org/10.48550/arXiv.1701.05492; ACM Transactions on Algorithms 14 (2018),
https://doi.org/10.1145/3182178. -/
public theorem_wanted minimumPriceChainPartition :
  (∀ (n : ℕ) (D : Digraph (Fin n)) (hD : D.IsAcyclic) (π : Fin n → ℕ)
      (P : ChainPartition D) (T : Tower D hD), towerValue π T ≤ partitionPrice π P) ∧
  (∀ (n : ℕ) (D : Digraph (Fin n)) (hD : D.IsAcyclic) (π : Fin n → ℕ),
    MonotoneWeights D π → ∃ (P : ChainPartition D) (T : Tower D hD), OptimalPair π P T) ∧
  ∀ τ : ℝ, AchievableMatrixExponent τ →
    ∃ (k : ℕ) (program : List Instruction) (time : ℕ → ℕ),
      SoftPolynomialBound time (τ + 1) ∧
      ∀ (n : ℕ) (D : Digraph (Fin n)) (hD : D.IsAcyclic) (π : Fin n → ℕ),
        MonotoneWeights D π → ∀ memory : ℕ → ℤ, EncodesInput D memory →
          ∃ (t : ℕ) (s : Configuration) (P : ChainPartition D) (T : Tower D hD),
            t + 1 ≤ time n ∧ run k π program memory t = some s ∧
              program[s.pc]? = some .halt ∧ EncodesOutput P T s.memory ∧ OptimalPair π P T

end WantedExt.Biology.MinimumPriceChainPartitionWanted
