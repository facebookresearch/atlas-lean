/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import CSLibExt.Crypto.Privacy.Basic
public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

/-!
# Local randomizers and the shuffle model

Discrete local randomizers and a specification of the anonymous shuffled output law
and its differential privacy predicate.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- A randomizer `R` is `ε₀`-locally differentially private if, for all inputs `x, x'` and all
measurable events `E ⊆ Y`, `Pr[R(x) ∈ E] ≤ exp(ε₀) Pr[R(x') ∈ E]`. The `PMF` supplies
probability normalization. -/
def LocallyDifferentiallyPrivate {X Y : Type*} [MeasurableSpace Y]
    (R : X → PMF Y) (ε₀ : ℝ) : Prop :=
  DifferentiallyPrivate (fun _ _ => True) (fun x => (R x).toMeasure) ε₀ 0

/-- Independently sample one output per user, in user order. The list positions retain
the association between users and their outputs in the local model. -/
noncomputable def localModel {X Y : Type*} (R : X → PMF Y) {n : ℕ}
    (x : Fin n → X) : PMF (List Y) :=
  List.ofFnM (fun i => R (x i))

/-- Uniformly permute all message positions, retaining repeated messages. Only the message
values are released; neither the permutation nor sender labels are included in the output. -/
noncomputable def shuffleMessages {Y : Type*} (messages : List Y) : PMF (List Y) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin messages.length))).map
    (fun σ => List.ofFn (fun i => messages.get (σ i)))

/-- **Local randomizers and the shuffle model.** A shuffle model consists of an output law
`model.1` and a privacy predicate `model.2`. Each of `n` users independently applies `R` to
its input, producing a nonempty finite list of messages. The shuffler pools these lists and
independently draws a uniform permutation of all message positions, releasing the resulting
list of message values without sender identities. The output law is specified exactly by
`localModel` followed by `shuffleMessages`. The protocol is `(ε, δ)`-private precisely when
this law satisfies `DifferentiallyPrivate` for `hammingAdj` on the fixed-size dataset.

`LocallyDifferentiallyPrivate R₀ ε₀` expresses the local randomizer condition
`Pr[R₀(x) ∈ E] ≤ exp(ε₀) * Pr[R₀(x') ∈ E]` for all inputs and measurable events.
The one-message protocol is the instance sending the singleton list `[R₀(x)]`.
`PMF` models discrete randomized outputs and supplies normalization. Each batch is finite
and nonempty, as in the single- and multiple-message protocols; no finite message alphabet
or uniform bound on batch length is required. Measurable events are taken in the supplied
output σ-algebra. The intermediate trust assumption between the local and trusted-curator
central models is contextual: the shuffler is trusted to hide sender association.

Source version: Cheu et al., §3.2 (preceding Definition 3.4), use an encoder into `Yᵐ` for a
fixed `m` and a uniform shuffle of all `nm` positions; `m = 1` is their one-message case.
The variable, nonempty message lists here extend that definition.

Sources: A. Cheu, A. Smith, J. Ullman, D. Zeber, M. Zhilyaev,
*Distributed Differential Privacy via Shuffling*, EUROCRYPT 2019, arXiv:1808.01394;
U. Erlingsson, V. Feldman, I. Mironov, A. Raghunathan, K. Talwar, A. Thakurta,
*Amplification by Shuffling: From Local to Central Differential Privacy via Anonymity*,
SODA 2019, arXiv:1811.12469. -/
noncomputable def shuffleModel {X Y : Type*} [MeasurableSpace (List Y)]
    (R : X → PMF {messages : List Y // messages ≠ []}) (n : ℕ) :
    {model : ((Fin n → X) → PMF (List Y)) × (ℝ → ℝ≥0∞ → Prop) //
      (∀ x, model.1 x = (localModel R x).bind (fun batches =>
        shuffleMessages (batches.map Subtype.val).flatten)) ∧
      ∀ ε δ, model.2 ε δ ↔ DifferentiallyPrivate hammingAdj
        (fun x => (model.1 x).toMeasure) ε δ} := by
  let law := fun x : Fin n → X => (localModel R x).bind fun batches =>
    shuffleMessages (batches.map Subtype.val).flatten
  exact ⟨(law, fun ε δ => DifferentiallyPrivate hammingAdj (fun x => (law x).toMeasure) ε δ),
    fun _ => rfl, fun _ _ => Iff.rfl⟩

private noncomputable def tupleShuffle {Y : Type*} {n : ℕ} (f : Fin n → Y) : PMF (List Y) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
    fun p : Equiv.Perm (Fin n) => List.ofFn (f ∘ p)

private theorem precomp {Y : Type*} {n : ℕ} (f : Fin n → Y) (e : Equiv.Perm (Fin n)) :
    tupleShuffle (f ∘ e) = tupleShuffle f := by
  let uniform := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let emit := fun p : Equiv.Perm (Fin n) => List.ofFn (f ∘ p)
  have inv := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft e)
  change uniform.map (emit ∘ (Equiv.mulLeft e)) = uniform.map emit
  rw [← PMF.map_comp, inv]

private theorem get_positions {Y : Type*} {xs ys : List Y} (h : xs.Perm ys) :
    ∃ e : Fin ys.length ≃ Fin xs.length, ∀ i, xs.get (e i) = ys.get i := by
  classical
  have size (l : List Y) (y : Y) : Fintype.card {i // l.get i = y} = l.count y := by
    rw [Fintype.card_subtype]
    simpa only [List.ofFn_get] using (List.count_ofFn l.get y).symm
  let fibers (y : Y) : {i // ys.get i = y} ≃ {i // xs.get i = y} :=
    Fintype.equivOfCardEq (by rw [size, size, h.count_eq])
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

private theorem tuple_congr {Y : Type*} {m n : ℕ} (f : Fin m → Y) (g : Fin n → Y)
    (e : Fin n ≃ Fin m) (h : ∀ i, f (e i) = g i) : tupleShuffle f = tupleShuffle g := by
  have eq : n = m := by simpa using Fintype.card_congr e
  subst m
  rw [← show f ∘ e = g from funext h, precomp]

open scoped Classical in
/-- **Mass of a particular shuffled list.** The numerator counts permutations of positions
that give the specified list, not just distinct orderings. The denominator is the factorial
of the input length. Repetitions can give several permutations the same output.

Source: Cheu et al., [§3.2, definition of the uniform shuffler](https://arxiv.org/pdf/1808.01394v3#page=9),
for uniform sampling of positions. The fiber count is its pushforward mass. -/
theorem shuffleMessages_apply {Y : Type*} (xs ys : List Y) :
    shuffleMessages xs ys = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin xs.length) =>
      List.ofFn (fun i => xs.get (σ i)) = ys)).card : ℝ≥0∞) / xs.length.factorial := by
  rw [shuffleMessages, PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
  simp_rw [@eq_comm _ ys, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Permuting the input does not change the shuffle law.** Uniformly permuting positions
of two lists with the same multiset gives the same law on output lists, including when
messages are repeated. No probability distribution on the alphabet is assumed.

Source: Cheu et al., [§3.2, shuffler preceding Definition 3.4](https://arxiv.org/pdf/1808.01394v3#page=9),
for uniform permutation of pooled message positions. The law identity is derived here. -/
theorem shuffleMessages_eq_of_perm {Y : Type*} {xs ys : List Y} (h : xs.Perm ys) :
    shuffleMessages xs = shuffleMessages ys := by
  obtain ⟨e, he⟩ := get_positions h
  exact tuple_congr xs.get ys.get e he

/-- **Discarding order after shuffling recovers the exact message multiset.** Forgetting the
order of a shuffled list has probability one of returning its original multiset. Counts, not
just the set of distinct values or the total number of messages, are preserved.

Source: Cheu et al., [§3.2, shuffler preceding Definition 3.4](https://arxiv.org/pdf/1808.01394v3#page=9),
for the release in uniformly random order. The multiset identity is derived here. -/
theorem shuffleMessages_map_multiset {Y : Type*} (xs : List Y) :
    (shuffleMessages xs).map (fun ys : List Y => (ys : Multiset Y)) =
      PMF.pure (xs : Multiset Y) := by
  rw [shuffleMessages, PMF.map_comp]
  have eq (p : Equiv.Perm (Fin xs.length)) :
      (List.ofFn (fun i => xs.get (p i)) : Multiset Y) = xs := by
    apply Multiset.coe_eq_coe.mpr
    simpa only [Function.comp_def, List.ofFn_get] using p.ofFn_comp_perm xs.get
  change PMF.map (fun p : Equiv.Perm (Fin xs.length) =>
    (List.ofFn (fun i => xs.get (p i)) : Multiset Y)) _ = _
  rw [funext eq]; exact PMF.map_const _ _

/-- **Randomly order a multiset of messages.** This release picks a uniform permutation of
positions of any representative list. Its output law is independent of the chosen list,
without requiring an order or a finite enumeration of the alphabet.

Source: Cheu et al., [§3.2](https://arxiv.org/pdf/1808.01394v3#page=9), for the uniform shuffler.
The well-defined release from the multiset is derived here. -/
noncomputable def shuffleBag {Y : Type*} : Multiset Y → PMF (List Y) :=
  Quotient.lift shuffleMessages fun _ _ h => shuffleMessages_eq_of_perm h

/-- **Equality of shuffled laws is exactly equality of multiset laws.** For arbitrary
discrete laws on finite input lists, shuffling forgets their order and nothing else at the
level of distributions. The output retains multiplicities and any information in list length.

Sources:
- Cheu et al., [§3.2, p. 9](https://arxiv.org/pdf/1808.01394v3#page=9), for uniform permutation of pooled message positions.
- Balle, Bell, Gascón and Nissim, [*The Privacy Blanket of the Shuffle Model*, §2.2, pp. 6–7](https://arxiv.org/pdf/1903.02837#page=7), identify the fixed-length shuffled release with the multiset of messages. The law equivalence here also covers random finite lengths. -/
theorem bind_shuffleMessages_eq_iff {Y : Type*} (p q : PMF (List Y)) :
    p.bind shuffleMessages = q.bind shuffleMessages ↔
      p.map (fun xs : List Y => (xs : Multiset Y)) =
        q.map (fun xs : List Y => (xs : Multiset Y)) := by
  constructor
  · intro h
    have eq := congrArg (fun r : PMF (List Y) => r.map (fun xs : List Y => (xs : Multiset Y))) h
    simp only [PMF.map_bind, shuffleMessages_map_multiset] at eq
    exact eq
  · intro h
    have eq := congrArg (fun r : PMF (Multiset Y) => r.bind shuffleBag) h
    simp only [PMF.bind_map] at eq
    exact eq

/-- **When two datasets give identical shuffled transcripts.** Apply the same local encoder
to each user and pool all its messages. Two datasets give equal output laws exactly when
the laws of their pooled multisets agree. Batches may have different positive lengths.
This is an exact equality criterion, not a privacy amplification bound.

Source: Cheu et al., [§3.2, Definition 3.4](https://arxiv.org/pdf/1808.01394v3#page=9), for
the model with fixed batch length. The lifted multiset-law criterion is derived here. -/
theorem shuffleModel_eq_iff_pooled_multiset {X Y : Type*} [MeasurableSpace (List Y)]
    (R : X → PMF {messages : List Y // messages ≠ []}) {n : ℕ} (x x' : Fin n → X) :
    let pool := fun batches : List {messages : List Y // messages ≠ []} =>
      (batches.map Subtype.val).flatten
    ((shuffleModel R n).val.1 x = (shuffleModel R n).val.1 x') ↔
      (localModel R x).map (fun bs => (pool bs : Multiset Y)) =
        (localModel R x').map (fun bs => (pool bs : Multiset Y)) := by
  intro pool
  have eq := bind_shuffleMessages_eq_iff ((localModel R x).map pool) ((localModel R x').map pool)
  simpa only [(shuffleModel R n).property.1, PMF.bind_map, PMF.map_comp, Function.comp_def, pool]
    using eq

open MeasureTheory ProbabilityTheory in
/-- **Shuffled transcripts and pooled histograms have the same privacy parameters.** For a
countable alphabet with measurable singletons in the list and multiset spaces, an arbitrary
discrete mechanism followed by uniform shuffling is $(\varepsilon,\delta)$-private exactly
when its multiset release is. The relation between neighboring inputs is arbitrary. This
compares two releases, not the shuffled mechanism with the original ordered one.

Sources:
- Cheu et al., [§§3.1–3.2, Lemma 3.2 and Definition 3.4](https://arxiv.org/pdf/1808.01394v3#page=9),
  for shuffled privacy and post-processing. Post-processing applies in each direction.
- Balle et al., [§2.2, pp. 6–7](https://arxiv.org/pdf/1903.02837#page=7), for the multiset description of fixed-length shuffled messages.
- Erlingsson et al., [§4, Algorithm 4](https://arxiv.org/pdf/1811.12469v2#page=11), for a
  permutation-based model. No amplification estimate from that work is asserted here. -/
theorem differentiallyPrivate_shuffle_iff_multiset {X Y : Type*} [Countable Y]
    [MeasurableSpace (List Y)] [MeasurableSingletonClass (List Y)]
    [MeasurableSpace (Multiset Y)] [MeasurableSingletonClass (Multiset Y)]
    (p : X → PMF (List Y)) (adj : X → X → Prop) (ε : ℝ) (δ : ℝ≥0∞) :
    DifferentiallyPrivate adj (fun x => ((p x).bind shuffleMessages).toMeasure) ε δ ↔
      DifferentiallyPrivate adj
        (fun x => ((p x).map (fun ys : List Y => (ys : Multiset Y))).toMeasure) ε δ := by
  let bag (xs : List Y) : Multiset Y := xs
  let κ : Kernel (Multiset Y) (List Y) :=
    ⟨fun a => (shuffleBag a).toMeasure, measurable_of_countable _⟩
  let _ : IsMarkovKernel κ :=
    ⟨fun a => (inferInstance : IsProbabilityMeasure (shuffleBag a).toMeasure)⟩
  have recover (x) : (((p x).bind shuffleMessages).toMeasure).map bag =
      ((p x).map bag).toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.map_bind]
    simp only [bag, shuffleMessages_map_multiset]; rfl
  have release (x) : (((p x).map bag).toMeasure).bind κ =
      ((p x).bind shuffleMessages).toMeasure := by
    have eq : ((p x).map bag).bind shuffleBag = (p x).bind shuffleMessages := PMF.bind_map ..
    rw [← eq]
    ext E hE
    rw [Measure.bind_apply hE κ.aemeasurable, lintegral_countable',
      PMF.toMeasure_bind_apply _ _ _ hE]
    refine tsum_congr fun a => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact mul_comm _ _
  constructor
  · intro priv; have h := priv.map (measurable_of_countable bag)
    simpa only [recover] using h
  · intro priv; have h := priv.bind κ
    change DifferentiallyPrivate adj (fun x => (((p x).map bag).toMeasure).bind κ) ε δ at h
    simp only [release] at h
    exact h

end Cslib.Crypto.Privacy
