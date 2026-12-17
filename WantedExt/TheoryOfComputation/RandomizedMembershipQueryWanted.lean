/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace Cslib.RandomizedMembershipQueryWanted

open MeasureTheory StatMech.OSSS
open Cslib.MachineLearning.PACLearning
open scoped ENNReal NNReal

abbrev Input (n : ℕ) := Fin n → Bool

/-- Hypothesis labels at the leaves of an existing Boolean decision tree. Its Boolean leaf
values are replaced by these labels; each internal node still queries a truth-table entry. -/
def LeafLabels (n : ℕ) : DecisionTree (Input n) → Type
  | .leaf _ => Input n → Bool
  | .node _ t u => LeafLabels n t × LeafLabels n u

structure QueryTree (n : ℕ) where
  tree : DecisionTree (Input n)
  labels : LeafLabels n tree

def run {n : ℕ} : (t : DecisionTree (Input n)) → LeafLabels n t →
    (Input n → Bool) → Input n → Bool
  | .leaf _, h, _ => h
  | .node x t u, h, f => if f x then run t h.1 f else run u h.2 f

def QueryTree.eval {n : ℕ} (t : QueryTree n) (f : Input n → Bool) : Input n → Bool :=
  run t.tree t.labels f

def predictionTree {n : ℕ} : (t : DecisionTree (Input n)) → LeafLabels n t →
    Input n → DecisionTree (Input n)
  | .leaf _, h, x => .leaf (h x)
  | .node y t u, h, x => .node y (predictionTree t h.1 x) (predictionTree u h.2 x)

/-- The queries of a decision tree on a concept $f$: the input labels of the internal nodes on the
path that, at a node labelled $x$, continues to the first subtree if $f(x)$ is true and to the
second otherwise, in order and with repetitions (the empty list at a leaf). -/
def queries {n : ℕ} : DecisionTree (Input n) → (Input n → Bool) → List (Input n)
  | .leaf _, _ => []
  | .node x t u, f => x :: (if f x then queries t f else queries u f)

/-- The path queries of a decision tree for an answer stream $a : \mathbb{N} \to \{true, false\}$:
the input labels of the internal nodes on the path that, at the $k$-th internal node met ($k = 0, 1,
\dots$), continues to the first subtree exactly when $a(k)$ is true, in order (the empty list at a
leaf). -/
def pathQueries {n : ℕ} : DecisionTree (Input n) → (ℕ → Bool) → List (Input n)
  | .leaf _, _ => []
  | .node x t u, a => x :: (if a 0 then pathQueries t (fun i => a (i + 1))
      else pathQueries u (fun i => a (i + 1)))

def QueryBound {n : ℕ} {Ω : Type*} (T : Ω → QueryTree n) (q : ℕ) : Prop :=
  ∀ ω, (T ω).tree.depth ≤ q

def Nonadaptive {n : ℕ} {Ω : Type*} (T : Ω → QueryTree n) : Prop :=
  ∀ ω f g, queries (T ω).tree f = queries (T ω).tree g

noncomputable def cubeLaw (n : ℕ) : Measure (Input n) :=
  Measure.uniformOfFinset Finset.univ

noncomputable def sampleLaw (n m : ℕ) : Measure (Fin m → Input n) :=
  Measure.pi (fun _ : Fin m => cubeLaw n)

/-- A family $T$ of query trees indexed by seeds learns the concept class $C$ with error
$\varepsilon$ and failure probability $\delta$ under the measure $\mu$ on seeds when $\mu$ is a
probability measure and, for every $f \in C$, the map $\omega \mapsto T_\omega(f)$ sending a seed to
the hypothesis output on $f$ is measurable and $\mu\{\omega : \mathrm{err}(f, T_\omega(f)) >
\varepsilon\} \le \delta$, where $\mathrm{err}(f, h)$ is the probability, for $x$ uniform on
$\{true, false\}^n$, that $h(x) \ne f(x)$. -/
def LearnsQueries {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → QueryTree n) (C : ConceptClass (Input n) Bool) (ε δ : ℝ≥0) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ f ∈ C, Measurable (fun ω => (T ω).eval f)) ∧
    ∀ f ∈ C, μ {ω | (ε : ℝ≥0∞) < trueError (cubeLaw n) f ((T ω).eval f)} ≤ (δ : ℝ≥0∞)

/-- **Randomized membership-query learners as families of decision trees.** Fixing the seed
leaves a tree querying `f x` and returning a hypothesis. Evaluation agrees pointwise with the
existing Boolean decision-tree evaluator after projecting each leaf hypothesis at `x`.
A depth bound is equivalent to bounding every structural path and controls every execution's
number of queries, including repetitions. Structural paths need not be realizable when an
input is queried repeatedly. Learning uses the strict
failure event for uniform prediction error, and nonadaptivity is equivalent to a seed-only
ordered query schedule followed by processing its labels.

Uniform examples and independent uniform membership queries simulate each other with the
same sample count and learning guarantee. The sample law draws with replacement. The final
clause includes additional random coins independent of those samples via a product measure;
with a fixed deterministic processor the guarantee is exactly `LearnsUniformExamples`.
Only the uniformly sampled query model is identified with uniform examples. Hypotheses may
lie outside `C`; `n = 0`, `m = 0`, and nonnegative parameter endpoints are included. Measurability
of execution is the background condition needed for probability events on a general seed
space. Confidence is `1 - δ` when `δ ≤ 1`.

Sources: Dana Angluin, "Queries and Concept Learning", *Machine Learning* 2 (1988), 319–342;
Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §3.4. -/
public theorem_wanted randomizedMembershipQueryLearner
    (n m q : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → QueryTree n) (C : ConceptClass (Input n) Bool) (ε δ : ℝ≥0) :
    (∀ ω f x, (T ω).eval f x =
      (predictionTree (T ω).tree (T ω).labels x).eval f) ∧
    (QueryBound T q ↔ ∀ ω a, (pathQueries (T ω).tree a).length ≤ q) ∧
    (QueryBound T q → ∀ ω f, (queries (T ω).tree f).length ≤ q) ∧
    (LearnsQueries μ T C ε δ ↔
      (∀ f ∈ C, Measurable (fun ω => (T ω).eval f)) ∧
      ∀ f ∈ C, μ {ω | (ε : ℝ≥0∞) <
        ({x | (T ω).eval f x ≠ f x}.ncard : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n} ≤ (δ : ℝ≥0∞)) ∧
    (Nonadaptive T ↔ ∃ Q : Ω → List (Input n), ∃ B : Ω → List Bool → Input n → Bool,
      ∀ ω f, queries (T ω).tree f = Q ω ∧ (T ω).eval f = B ω ((Q ω).map f)) ∧
    ∃ simulate : Learner (Input n) Bool m → (Fin m → Input n) → QueryTree n,
      (∀ A s, (simulate A s).tree.depth = m ∧
        ∀ f, queries (simulate A s).tree f = List.ofFn s ∧
          (simulate A s).eval f = A (fun j => (s j, f (s j)))) ∧
      (∀ A, LearnsQueries (sampleLaw n m) (simulate A) C ε δ ↔
        LearnsUniformExamples A C ε δ) ∧
      (∀ U : (Fin m → Input n) → QueryTree n,
        (∀ s f, queries (U s).tree f = List.ofFn s) →
        ∃ A : Learner (Input n) Bool m,
          (∀ s f, (U s).eval f = A (fun j => (s j, f (s j)))) ∧
          (LearnsQueries (sampleLaw n m) U C ε δ ↔ LearnsUniformExamples A C ε δ)) ∧
      (∀ A : Ω → Learner (Input n) Bool m,
        (∀ S : LabeledSample (Input n) Bool m, Measurable (fun ω => A ω S)) →
        (LearnsQueries (μ.prod (sampleLaw n m))
          (fun p => simulate (A p.1) p.2) C ε δ ↔
          ∀ f ∈ C, (μ.prod (sampleLaw n m))
            {p | (ε : ℝ≥0∞) < trueError (cubeLaw n) f
              (A p.1 (fun j => (p.2 j, f (p.2 j))))} ≤ (δ : ℝ≥0∞)))

end Cslib.RandomizedMembershipQueryWanted
