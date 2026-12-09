/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Measurement scales, invariance and graphical expressiveness

Stevens's admissible recodings and permissible statements, together with Mackinlay's
criterion that a graphical sentence encode all and only the intended facts.
-/

public section

namespace Cslib.Visualization

/-- Stevens's four measurement scale types. -/
inductive ScaleType
  | nominal
  | ordinal
  | interval
  | ratio

/-- Bundled definitions of measurement scales and graphical expressiveness. A scale on a type
`Object` of objects is a function $\mathrm{Object} \to \mathbb{R}$. For each scale type,
`admissible` is a subgroup of the permutations of $\mathbb{R}$: all of them for nominal, the
strictly increasing ones for ordinal, $x \mapsto ax + b$ with $0 < a$ for interval and
$x \mapsto ax$ with $0 < a$ for ratio, nested from ratio up to nominal. A statement $P$ is
`permissible` when $P(f \circ s) \leftrightarrow P(s)$, a statistic $T$ is `invariant` when
$T(f \circ s) = T(s)$, and a real statistic $T$ is `equivariant` when $T(f \circ s) = f(T(s))$, each
for every scale $s$ and admissible $f$. A set of facts is `expressible` in a language of sentences,
under a semantics that assigns each sentence its set of encoded facts, when some sentence of the
language encodes exactly that set. -/
structure ScaleEncodingDefinitions (Object Value Sentence Fact : Type*) where
  admissible : ScaleType → Subgroup (Equiv.Perm ℝ)
  nominal_eq_top : admissible .nominal = ⊤
  ordinal_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .ordinal ↔ StrictMono f
  interval_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .interval ↔
    ∃ (a b : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x + b
  ratio_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .ratio ↔
    ∃ (a : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x
  nested : admissible .ratio ≤ admissible .interval ∧
    admissible .interval ≤ admissible .ordinal ∧
    admissible .ordinal ≤ admissible .nominal
  permissible : ScaleType → ((Object → ℝ) → Prop) → Prop
  permissible_iff : ∀ (k : ScaleType) (P : (Object → ℝ) → Prop),
    permissible k P ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → (P (f ∘ s) ↔ P s)
  invariant : ScaleType → ((Object → ℝ) → Value) → Prop
  invariant_iff : ∀ (k : ScaleType) (T : (Object → ℝ) → Value),
    invariant k T ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → T (f ∘ s) = T s
  equivariant : ScaleType → ((Object → ℝ) → ℝ) → Prop
  equivariant_iff : ∀ (k : ScaleType) (T : (Object → ℝ) → ℝ),
    equivariant k T ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → T (f ∘ s) = f (T s)
  expressible : Set Sentence → (Sentence → Set Fact) → Set Fact → Prop
  expressible_iff : ∀ (language : Set Sentence) (encodes : Sentence → Set Fact)
      (facts : Set Fact),
    expressible language encodes facts ↔
      ∃ (sentence : Sentence), sentence ∈ language ∧
        facts ⊆ encodes sentence ∧ encodes sentence ⊆ facts

/-- **Measurement scales, invariance and graphical expressiveness.** Construct the bundled
`ScaleEncodingDefinitions` for arbitrary types of objects, statistic outputs, graphical sentences
and facts, with no finiteness or nonemptiness assumptions. Scales are real-valued assignments.
Admissible recodings form nested subgroups of real permutations: nominal admits every bijection,
ordinal admits strictly increasing bijections, interval admits `x ↦ a * x + b` with `0 < a`,
and ratio admits `x ↦ a * x` with `0 < a`.

The ordinal definition explicitly requires bijectivity to express the nested-group interpretation:
a strictly increasing real function need not be surjective. Permissibility preserves a statement's
truth under the same admissible recoding of every value, for every assignment. Statistic invariance
preserves its output; real-valued location equivariance instead requires the output to be recoded
by that same transformation.

A language is a set of sentences and its semantics assigns a set of facts to each sentence.
A target set is expressible exactly when some sentence in the language encodes every target fact
and no additional fact.

Sources: S. S. Stevens, "On the theory of scales of measurement", Science 103(2684):677–680
(1946), Table 1 and pp. 678–679, https://doi.org/10.1126/science.103.2684.677;
J. Mackinlay, "Automating the design of graphical presentations of relational information",
ACM Transactions on Graphics 5(2):110–141 (1986), §5 (expressiveness) and §6 (effectiveness),
https://doi.org/10.1145/22949.22950. -/
def_wanted scalesInvarianceExpressiveness (Object Value Sentence Fact : Type*) :
    ScaleEncodingDefinitions Object Value Sentence Fact

end Cslib.Visualization
