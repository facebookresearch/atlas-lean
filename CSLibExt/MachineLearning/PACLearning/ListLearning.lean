/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Occam

/-!
# List PAC learning

A list predictor assigns to each point a finite set of labels, and its error under a
distribution is the probability that the label of a fresh example is not in the set predicted
for its point. A class is `k`-list PAC learnable when, from enough examples of any realizable
distribution, a learner outputs with high probability a predictor with at most `k` labels per
point and small error.

## Main definitions

* `IsListPredictor k μ`: every set `μ x` has at most `k` labels.
* `listError D μ`: the probability under `D` that the label is not in `μ x`.
* `IsListPACLearnable k H`: the class `H` is `k`-list PAC learnable in the realizable case.

## Main statements

* `listError_singleton`: the predictor `x ↦ {h x}` has the error of `h`.
* `isListPACLearnable_one_iff`: for a nonempty label type, `1`-list PAC learnability is CSLib's
  PAC learnability over the realizable family.
* `IsListPACLearnable.mono` and `IsListPACLearnable.antitone_C`: learnability is monotone in
  `k` and passes to subclasses.

## Implementation notes

* Samples are CSLib's `LabeledSample X Y m` and realizability is `realizableFamily`. As in
  CSLib's `IsPACLearnerFor`, the accuracy and the confidence lie in `(0, 1)`, a learner fails
  when the error exceeds the accuracy, and each accuracy and confidence has its own sample size
  and its own learner; Charikar and Pabbaraju's Definition 2 and the page have one algorithm
  for all of them.

## References

* [M. Charikar and C. Pabbaraju, *A Characterization of List Learnability*][charikar2023list]
* [N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff, *A Characterization of
  Multiclass Learnability*][brukhim2022multiclass]
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory Set
open scoped ENNReal NNReal

/-- **List predictor.** For sets $X$ and $Y$ and $k \in \mathbb{N}$, a $k$-list predictor is a
map $\mu$ assigning to each point $x \in X$ a finite set $\mu(x)$ of at most $k$ labels in $Y$.

Sources: [N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff, *A Characterization of
Multiclass Learnability* (Definition 30)][brukhim2022multiclass], which calls it a menu of
size $k$; [M. Charikar and C. Pabbaraju, *A Characterization of List Learnability*
(Definition 2)][charikar2023list]. -/
def IsListPredictor {X Y : Type*} (k : ℕ) (μ : X → Finset Y) : Prop :=
  ∀ x, (μ x).card ≤ k

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Error of a list predictor.** For measurable spaces $X$ and $Y$, a measure $D$ on
$X \times Y$ and a map $\mu$ assigning to each point of $X$ a finite set of labels in $Y$, the
error of $\mu$ is $D\{(x, y) : y \notin \mu(x)\}$. For a probability distribution $D$, it is the
probability that the label of an example drawn from $D$ is not in the set predicted for its
point.

Source: [M. Charikar and C. Pabbaraju, *A Characterization of List Learnability*
(Definition 2)][charikar2023list]. -/
noncomputable def listError (D : Measure (X × Y)) (μ : X → Finset Y) : ℝ≥0∞ :=
  D {p : X × Y | p.2 ∉ μ p.1}

/-- **List PAC learnability.** Let $X$ and $Y$ be measurable spaces, $H$ a class of functions
from $X$ to $Y$ and $k \in \mathbb{N}$. A probability distribution $D$ on $X \times Y$ is
realizable by $H$ if some $h \in H$ has error $D\{(x, y) : h(x) \ne y\} = 0$. The class $H$ is
$k$-list PAC learnable if for all $\varepsilon, \delta \in (0, 1)$ there are a sample size $m$
and a learner, mapping each sequence of $m$ labeled examples to a $k$-list predictor $\mu$
(a map assigning to each point of $X$ a finite set of at most $k$ labels), such that for every
probability distribution $D$ realizable by $H$, the probability over $m$ independent examples
drawn from $D$ that the error $D\{(x, y) : y \notin \mu(x)\}$ of the learner's output exceeds
$\varepsilon$ is at most $\delta$.

Source: [M. Charikar and C. Pabbaraju, *A Characterization of List Learnability*
(Definition 2)][charikar2023list], stated there for one learning algorithm serving every
$\varepsilon$ and $\delta$, with a sample size that also serves every larger one, and with
failure when the error is at least $\varepsilon$. -/
def IsListPACLearnable (k : ℕ) (H : ConceptClass X Y) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ (m : ℕ) (A : LabeledSample X Y m → X → Finset Y),
    (∀ S, IsListPredictor k (A S)) ∧
      ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D], D ∈ realizableFamily H →
        Measure.pi (fun _ : Fin m => D) {S | (ε.val : ℝ≥0∞) < listError D (A S)} ≤ δ.val

/-- **A single label.** For measurable spaces $X$ and $Y$, a measure $D$ on $X \times Y$ and a
function $h : X \to Y$, the error $D\{(x, y) : y \notin \{h(x)\}\}$ of the list predictor
$x \mapsto \{h(x)\}$ equals the error $D\{(x, y) : h(x) \ne y\}$ of $h$.

Source: derived here. -/
theorem listError_singleton (D : Measure (X × Y)) (h : X → Y) :
    listError D (fun x => {h x}) = error D h := by
  simp only [listError, error, Finset.mem_singleton, ne_comm]

/-- **One label per point.** Let $X$ and $Y$ be measurable spaces, with $Y$ nonempty, and $H$ a
class of functions from $X$ to $Y$; call a probability distribution $D$ on $X \times Y$
realizable by $H$ if some $h \in H$ has error $D\{(x, y) : h(x) \ne y\} = 0$. The following are
equivalent.
* $H$ is $1$-list PAC learnable: for all $\varepsilon, \delta \in (0, 1)$ there are a sample
  size $m$ and a learner mapping each sequence of $m$ labeled examples to a map $\mu$ assigning
  to each point of $X$ a finite set of at most one label, such that for every realizable $D$ the
  probability over $m$ independent examples drawn from $D$ that
  $D\{(x, y) : y \notin \mu(x)\}$ exceeds $\varepsilon$ is at most $\delta$.
* $H$ is PAC learnable over its realizable distributions: for all
  $\varepsilon, \delta \in (0, 1)$ there are a sample size $m$ and a learner mapping each
  sequence of $m$ labeled examples to a function $f : X \to Y$, such that for every realizable
  $D$ the probability over $m$ independent examples drawn from $D$ that
  $D\{(x, y) : f(x) \ne y\}$ exceeds $\varepsilon$ plus the infimum of
  $D\{(x, y) : c(x) \ne y\}$ over $c \in H$ is at most $\delta$.

Source: derived here, from [M. Charikar and C. Pabbaraju, *A Characterization of List
Learnability* (Definitions 1 and 2)][charikar2023list]. -/
theorem isListPACLearnable_one_iff [Nonempty Y] {H : ConceptClass X Y} :
    IsListPACLearnable 1 H ↔ IsPACLearnable H (realizableFamily H) := by
  classical
  constructor
  · intro hL ε δ
    obtain ⟨m, A, hA, hD⟩ := hL ε δ
    let B : Learner X Y m := fun S x =>
      if hne : (A S x).Nonempty then hne.choose else Classical.arbitrary Y
    refine ⟨m, B, fun D _ hDH => le_trans (measure_mono fun S hS => ?_) (hD D hDH)⟩
    simp only [Set.mem_ofPred_eq,
      optimalError_eq_zero_of_mem_realizableFamily hDH, zero_add] at hS ⊢
    refine hS.trans_le (measure_mono fun p hp hmem => hp ?_)
    have hne : (A S p.1).Nonempty := ⟨p.2, hmem⟩
    simp only [B, hne, ↓reduceDIte]
    exact Finset.card_le_one.1 (hA S p.1) _ hne.choose_spec _ hmem
  · intro hP ε δ
    obtain ⟨m, A, hA⟩ := hP ε δ
    refine ⟨m, fun S x => {A S x}, fun S x => (Finset.card_singleton _).le, fun D _ hDH => ?_⟩
    have h := hA D hDH
    simp only [optimalError_eq_zero_of_mem_realizableFamily hDH, zero_add] at h
    simpa only [listError_singleton] using h

/-- **More labels.** Let $X$ and $Y$ be measurable spaces, $H$ a class of functions from $X$ to
$Y$, and $k \le k'$ natural numbers. Call $H$ $j$-list PAC learnable if for all
$\varepsilon, \delta \in (0, 1)$ there are a sample size $m$ and a learner mapping each sequence
of $m$ labeled examples to a map $\mu$ assigning to each point of $X$ a finite set of at most $j$
labels, such that for every probability distribution $D$ on $X \times Y$ under which some
$h \in H$ has $D\{(x, y) : h(x) \ne y\} = 0$, the probability over $m$ independent examples
drawn from $D$ that $D\{(x, y) : y \notin \mu(x)\}$ exceeds $\varepsilon$ is at most $\delta$.
If $H$ is $k$-list PAC learnable, then $H$ is $k'$-list PAC learnable.

Source: derived here. -/
theorem IsListPACLearnable.mono {k k' : ℕ} (hk : k ≤ k') {H : ConceptClass X Y}
    (h : IsListPACLearnable k H) : IsListPACLearnable k' H := by
  intro ε δ
  obtain ⟨m, A, hA, hD⟩ := h ε δ
  exact ⟨m, A, fun S x => (hA S x).trans hk, hD⟩

/-- **Subclasses.** Let $X$ and $Y$ be measurable spaces, $k \in \mathbb{N}$, and
$H \subseteq H'$ classes of functions from $X$ to $Y$. Call a class $G$ $k$-list PAC learnable
if for all $\varepsilon, \delta \in (0, 1)$ there are a sample size $m$ and a learner mapping
each sequence of $m$ labeled examples to a map $\mu$ assigning to each point of $X$ a finite set
of at most $k$ labels, such that for every probability distribution $D$ on $X \times Y$ under
which some $h \in G$ has $D\{(x, y) : h(x) \ne y\} = 0$, the probability over $m$ independent
examples drawn from $D$ that $D\{(x, y) : y \notin \mu(x)\}$ exceeds $\varepsilon$ is at most
$\delta$. If $H'$ is $k$-list PAC learnable, then $H$ is $k$-list PAC learnable.

Source: derived here. -/
theorem IsListPACLearnable.antitone_C {k : ℕ} {H H' : ConceptClass X Y} (hH : H ⊆ H')
    (h : IsListPACLearnable k H') : IsListPACLearnable k H := by
  intro ε δ
  obtain ⟨m, A, hA, hD⟩ := h ε δ
  refine ⟨m, A, hA, fun D _ hDH => hD D ?_⟩
  obtain ⟨f, hf, h0⟩ := hDH
  exact ⟨f, hH hf, h0⟩

end Cslib.MachineLearning.PACLearning
