/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree

/-!
# Arithmetic cost of ranked-tree probability evaluation

The input consists of the two labeled merger orders and the species divergence ages, not
precomputed rates, LCAs, transition weights or rankings. A finite program independent of
input size has random access to an initially zero work memory. One instruction costs one
step, including exact real arithmetic, exponential, comparison and indexed memory access.
This is an arithmetic-operation model: no assertion about bit lengths, numerical stability,
accuracy or the bit complexity of evaluating exponential functions is implicit.

Source: T. Stadler and J. H. Degnan, Algorithms for Molecular Biology 7, 7 (2012),
Corollaries 4–5 and “An algorithm”. <https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.RankedGeneTree.Cost

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- Instructions of a unit-cost arithmetic RAM. Operand fields are register addresses;
indirect reads and writes copy one word or reject a nonintegral or negative address. There
is no floor instruction returning a rounded real. Branch destinations are
instruction offsets. `literal` loads a natural number, never a real oracle or function. -/
inductive Instruction where
  | literal (dst k : ℕ)
  | read (dst addr : ℕ)
  | write (addr src : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | mul (dst a b : ℕ)
  | div (dst a b : ℕ)
  | exp (dst a : ℕ)
  | branchLE (a b yes no : ℕ)
  | halt

/-- Execute at most `fuel` instructions. A missing instruction or an exhausted budget is
not a successful halt. The result includes the complete final memory, so intermediate
quantities as well as the answer can be required as outputs. -/
noncomputable def run (code : List Instruction) : ℕ → ℕ → (ℕ → ℝ) → Option (ℕ → ℝ)
  | 0, _, _ => none
  | fuel + 1, pc, mem =>
    let next := fun m => run code fuel (pc + 1) m
    match code[pc]? with
    | none => none
    | some .halt => some mem
    | some (.literal d k) => next (Function.update mem d k)
    | some (.read d a) => if mem a = (⌊mem a⌋₊ : ℕ) then
        next (Function.update mem d (mem ⌊mem a⌋₊)) else none
    | some (.write a b) => if mem a = (⌊mem a⌋₊ : ℕ) then
        next (Function.update mem ⌊mem a⌋₊ (mem b)) else none
    | some (.add d a b) => next (Function.update mem d (mem a + mem b))
    | some (.sub d a b) => next (Function.update mem d (mem a - mem b))
    | some (.mul d a b) => next (Function.update mem d (mem a * mem b))
    | some (.div d a b) => next (Function.update mem d (mem a / mem b))
    | some (.exp d a) => next (Function.update mem d (Real.exp (mem a)))
    | some (.branchLE a b yes no) => run code fuel (if mem a ≤ mem b then yes else no) mem

/-- Input layout: word zero holds `n`; each successive block of five words contains the
smaller/larger indices of the next pair in each of the species and gene histories, then the
divergence age. Other words start at zero. A single ordering of a tree also presents its
unranked topology; the unranked algorithm is not given the list of its rankings. -/
noncomputable def input {n : ℕ} (S : DatedTree n) (G : RankedHistory n) : ℕ → ℝ
  | 0 => n
  | a + 1 => if h : a / 5 < n - 1 then
      let i : Fin (n - 1) := ⟨a / 5, h⟩
      let s := (S.history i).1.map Fin.valEmbedding
      let g := (G i).1.map Fin.valEmbedding
      match a % 5 with
      | 0 => s.min.getD 0
      | 1 => s.max.getD 0
      | 2 => g.min.getD 0
      | 3 => g.max.getD 0
      | _ => S.age i
    else 0

/-- Row-major output-table address (digits bounded by `n`). Tags separate tables from one
another and from word zero, which holds the final probability. -/
def slot (n tag i j k : ℕ) : ℕ := 1 + ((tag * (n + 1) + i) * (n + 1) + j) * (n + 1) + k

/-- The RAM has output the ranked probability, LCA bounds, counts per population, total
rates, finite transition weights and DP rows. Within an epoch the state depends only on the
total prefix length `q`, not on how many of those events fell in earlier epochs. -/
def Outputs {n : ℕ} (S : DatedTree n) (G : RankedHistory n) (mem : ℕ → ℝ) : Prop :=
  mem 0 = rankedProbability S G ∧
  (∀ r < n - 1, mem (slot n 0 r 0 0) = minimumLineages S G r) ∧
  (∀ (e : Fin (n - 2)) (q : ℕ), q < n → fits (epoch S e).1 G q →
    (∀ z < (epoch S e).1.length,
      mem (slot n 1 e q z) = occupancy G q (((epoch S e).1).getD z ∅)) ∧
    mem (slot n 2 e q 0) = totalRate (epoch S e).1 G q ∧
    (∀ m, q + m < n → mem (slot n 3 e q m) = intervalMass (epoch S e).1 G q m (epoch S e).2)) ∧
  ∀ r < n - 1, ∀ ℓ ∈ Finset.Icc 1 n, mem (slot n 4 r ℓ 0) = boundaryMass S G r ℓ

/-- If the number of rankings is at most `A (n+1)^d`, multiplying a per-ranking
quintic budget by that count gives a bound polynomial of degree `d+5`. This arithmetic
implication does not establish the existence or correctness of the evaluator. -/
theorem polynomial_ranking_budget {n R A C d : ℕ} (h : R ≤ A * (n + 1) ^ d) :
    C * R * n ^ 5 ≤ C * A * (n + 1) ^ (d + 5) := by
  calc
    _ ≤ (C * (A * (n + 1) ^ d)) * (n + 1) ^ 5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C h) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [pow_add]; ring

end Domains.Biology.RankedGeneTree.Cost
