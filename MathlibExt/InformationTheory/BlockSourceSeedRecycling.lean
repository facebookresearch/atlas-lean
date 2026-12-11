/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Extracting backwards from correlated blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26 and Lemmas 6.27–6.28, pp. 189–190: Vadhan extracts backwards from
bit-string blocks using only the final external seed. Here conditional PMFs and bijective
seed–suffix splits implement the two-block and iterated constructions. -/

public section

namespace MathlibExt.InformationTheory.BlockSourceSeedRecycling

open Finset PMF
open scoped ENNReal

variable {A B S T O Z V : Type*}

/-- **A min-entropy requirement on a discrete source.** A probability mass function $P$ has
at least $k$ bits of min-entropy when every point has mass at most $2^{-k}$. Taking real
masses loses no information because probability atoms are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189: each block conditioned on its prefix must be a k-source. Here
that threshold is the atom bound 2^(−k) on a discrete law. -/
def HasEntropy (k : ℝ) (P : PMF A) := ∀ x, (P x).toReal ≤ (2 : ℝ) ^ (-k)

/-- **A bound in statistical distance.** Two discrete laws are $e$-close if the absolute
difference in probabilities of every event is at most $e$. On finite alphabets this is the
event formulation of total variation distance, with maximum possible distance one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, proof of Lemma 6.27, p. 190: the output is compared to uniform by statistical
difference; here closeness means a bound on the absolute probability difference for every event.
-/
def Close (e : ℝ) (P Q : PMF A) := ∀ E : Set A,
  |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤ e

/-- **Running a seeded map.** Given a source law $P$ on $A$ and a nonempty finite seed space
$S$, apply $F$ to a source sample and an independent uniform seed from $S$. The output law
here does not additionally reveal the external seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.27, p. 189: each constituent runs with an independent uniform bit seed. Here a
nonempty finite seed space is used and the output law does not reveal the seed. -/
noncomputable def run [Fintype S] [Nonempty S] (F : A → S → O) (P : PMF A) : PMF O :=
  P.bind fun x ↦ (uniformFintype S).map (F x)

/-- **Ordinary extractor guarantee.** A map with nonempty finite seed and output spaces
is a $(k,e)$-extractor if every source with at least $k$ bits of min-entropy gives an output
$e$-close in statistical distance to uniform when the seed is independent and uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.27, p. 189: the hypotheses are ordinary (kᵢ,εᵢ) bit-string extractors; here they
are stated on discrete laws with finite seed and output alphabets, not as strong extraction. -/
def Extractor [Fintype S] [Nonempty S] [Fintype O] [Nonempty O] (k e : ℝ) (F : A → S → O) :=
  ∀ P : PMF A, HasEntropy k P → Close e (run F P) (uniformFintype O)

/-- **Joint law of a prefix and its next block.** Draw the first component from $P$ and, at
observed prefix $x$, use the conditional law $Q(x)$ to draw the next block. Values of $Q$
outside the support of $P$ do not influence the joint distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Definition 6.26, p. 189: block entropy is conditional on earlier blocks. Here a prefix
law and conditional kernel define the joint law, with no constraint needed at zero-mass
prefixes. -/
noncomputable def joint (P : PMF A) (Q : A → PMF B) : PMF (A × B) :=
  P.bind fun x ↦ (Q x).map (Prod.mk x)

/-- **Backward extraction using one external seed.** For maps on two blocks, let `split`
identify the second output alphabet with $S\times Z$. Apply the second map with external seed
in $T$, feed its $S$ component to the first map, and retain its $Z$ component as a suffix. The
output lies in $O\times Z$; the algorithm does not sample a fresh seed for the first block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.27, pp. 189–190: split the second extractor's bits into a seed prefix and a
retained suffix. Here any bijection onto seed × suffix implements the split; no independent
first seed is drawn. -/
def recycle (F : A → S → O) (G : B → T → V) (split : V ≃ S × Z) (x : A × B) (t : T) : O × Z :=
  let v := split (G x.2 t)
  (F x.1 v.1, v.2)

private theorem close_map {e : ℝ} {P Q : PMF A} (h : Close e P Q) (f : A → B) :
    Close e (P.map f) (Q.map f) := fun E ↦ by
  simpa only [toOuterMeasure_map_apply] using h (f ⁻¹' E)

private theorem close_tri {P Q R : PMF A} {e t : ℝ} (h : Close e P Q) (h' : Close t Q R) :
    Close (e + t) P R := fun E ↦ (abs_sub_le _ (Q.toOuterMeasure E).toReal _).trans
      (add_le_add (h E) (h' E))

private theorem finite_event (P : PMF A) (E : Set A) : P.toOuterMeasure E ≠ ⊤ := by
  have h : P.toOuterMeasure E ≤ P.toOuterMeasure Set.univ :=
    P.toOuterMeasure.mono (Set.subset_univ E)
  have hu : P.toOuterMeasure Set.univ = 1 := by
    rw [toOuterMeasure_apply, Set.indicator_univ, P.tsum_coe]
  exact ne_top_of_le_ne_top (by simp) (h.trans_eq hu)

private theorem mix_prob [Fintype A] (P : PMF A) (Q : A → PMF B) (E : Set B) :
    ((P.bind Q).toOuterMeasure E).toReal = ∑ x, (P x).toReal * ((Q x).toOuterMeasure E).toReal := by
  rw [toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun x _ ↦ ENNReal.mul_ne_top (P.apply_ne_top x) (finite_event _ _)

private theorem close_mix [Finite A] {e : ℝ} (P : PMF A) {Q R : A → PMF B}
    (h : ∀ x, P x ≠ 0 → Close e (Q x) (R x)) : Close e (P.bind Q) (P.bind R) := by
  let _ := Fintype.ofFinite A
  intro E; rw [mix_prob, mix_prob, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hsum : ∑ x, (P x).toReal = 1 := by
    have h := P.tsum_coe; rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x), h]; simp
  calc _ ≤ ∑ x, (P x).toReal * e := by
           apply sum_le_sum; intro x _; rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
           by_cases hx : P x = 0
           · simp [hx]
           · exact mul_le_mul_of_nonneg_left (h x hx E) ENNReal.toReal_nonneg
       _ = e := by rw [← sum_mul, hsum, one_mul]

private theorem uniform_equiv [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) :
    (uniformFintype A).map e = uniformFintype B := by
  classical
  ext b; rw [map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha; rw [ite_eq_right (fun he ↦ ha (e.injective (by simpa using he.symm))) ]

private theorem uniform_pair [Fintype S] [Nonempty S] [Fintype Z] [Nonempty Z] :
    ((uniformFintype Z).bind fun z ↦ (uniformFintype S).map (fun s ↦ (s,z))) =
      uniformFintype (S × Z) := by
  classical
  ext y; rw [bind_apply, tsum_eq_single y.2]
  · rw [map_apply, tsum_eq_single y.1]
    · simp [Fintype.card_prod, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · intro s hs; exact ite_eq_right (fun he ↦ hs (congrArg Prod.fst he.symm))
  · intro z hz; simp [map_apply, show ∀ s : S, y ≠ (s,z) from
      fun _ h ↦ hz (congrArg Prod.snd h.symm)]

variable [Finite A] [Fintype S] [Nonempty S] [Fintype O] [Nonempty O]
  [Fintype T] [Nonempty T] [Fintype Z] [Nonempty Z] [Fintype V] [Nonempty V]

/-- **Appending one conditionally extractable block.**
A prefix law $P$ need not have any pointwise entropy bound if its seeded map $F$ is already known
to give $e_1$-close output under an independent uniform seed. If every positive-mass prefix has a
next-block law with $k_2$ bits of min-entropy and $G$ is an ordinary $(k_2,e_2)$-extractor, the
backwards composition has error at most $e_1+e_2$ on the actual joint law. This step can be
iterated without requiring independence of blocks or of their unconditioned extractor outputs.
All block, seed and output alphabets are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, proof of Lemma 6.27 and Lemma 6.28, p. 190: the hybrid proof adds the next block's
error. This induction step needs only a prefix extractor already known to work on the given law
and conditional entropy at positive-mass prefixes. -/
theorem append_block (P : PMF A) (Q : A → PMF B) (F : A → S → O) (G : B → T → V)
    (split : V ≃ S × Z) {k e₁ e₂ : ℝ} (hP : Close e₁ (run F P) (uniformFintype O))
    (hQ : ∀ x, P x ≠ 0 → HasEntropy k (Q x)) (hG : Extractor k e₂ G) :
    Close (e₁ + e₂) (run (recycle F G split) (joint P Q)) (uniformFintype (O × Z)) := by
  let f (x : A) (v : V) := (F x (split v).1, (split v).2)
  let h (x : A) (p : S × Z) := (F x p.1, p.2)
  let K (x : A) := (uniformFintype (S × Z)).map (h x)
  have first : Close e₂ (P.bind fun x ↦ (run G (Q x)).map (f x)) (P.bind K) := by
    apply close_mix; intro x hx
    have H := close_map (hG _ (hQ x hx)) (f x)
    have eq : (uniformFintype V).map (f x) = K x := by
      simpa [K, f, h, map_comp, Function.comp_def] using
        congrArg (PMF.map (h x)) (uniform_equiv split)
    rwa [eq] at H
  have actual : run (recycle F G split) (joint P Q) = P.bind fun x ↦ (run G (Q x)).map (f x) := by
    simp only [run, joint, bind_bind, bind_map, PMF.map_bind, PMF.map_comp]; rfl
  have hybrid : P.bind K = (uniformFintype Z).bind fun z ↦ (run F P).map (fun o ↦ (o,z)) := by
    simp only [K, ← uniform_pair (S := S) (Z := Z), PMF.map_bind, PMF.map_comp, run, h,
      Function.comp_def]
    exact bind_comm ..
  have last := close_mix (uniformFintype Z) (fun z _ ↦ close_map hP (fun o ↦ (o,z)))
  rw [uniform_pair, ← hybrid] at last
  rw [actual, add_comm]; exact close_tri first last

/-- **Backward-seed composition for a two-block source.**
Let the first block have law $P$ of min-entropy at least $k_1$. At each prefix of positive mass
the conditional second-block law $Q(x)$ has min-entropy at least $k_2$. Given ordinary extractors
at these thresholds, and a bijective split of the second output into first seed and leftover
symbols, the joint output differs from the uniform product by at most $e_1+e_2$ in total
variation. Only the second extractor receives an externally sampled seed. All block, seed and
output alphabets are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.27, pp. 189–190: one external d₂-bit seed suffices and errors add for a
two-block source. Here conditional PMFs and a bijective output split replace bit-string lengths;
block independence is not required. -/
theorem two_block (P : PMF A) (Q : A → PMF B) (F : A → S → O) (G : B → T → V)
    (split : V ≃ S × Z) {k₁ k₂ e₁ e₂ : ℝ} (hP : HasEntropy k₁ P)
    (hQ : ∀ x, P x ≠ 0 → HasEntropy k₂ (Q x)) (hF : Extractor k₁ e₁ F) (hG : Extractor k₂ e₂ G) :
    Close (e₁ + e₂) (run (recycle F G split) (joint P Q)) (uniformFintype (O × Z)) :=
  append_block P Q F G split (hF P hP) hQ hG

/-- **Backward extraction from a sequence of blocks.** Begin with one source and its ordinary
extractor. At stage $i$, append a block using its law conditional on the whole prefix, split its
seeded output into the old seed and a suffix, and append that suffix to the old output. The
bijections `hist` and `out` only change how tuples are represented. After $t$ extensions the
single externally uniform seed has type $D_t$, and statistical error is at most the initial
extractor error plus the sum of the $t$ new extractor errors. No joint independence is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.28, p. 190: backwards splitting gives total error Σ εᵢ with the final seed
alone. Here each new block is conditioned on its whole positive-mass prefix and tuple
representations may change by bijections. -/
theorem many_block {H X D M Y L : ℕ → Type*} [∀ i, Finite (H i)]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, Finite (L i)] [∀ i, Nonempty (L i)]
    (P : ∀ i, PMF (H i)) (Q : ∀ i, H i → PMF (X i)) (F : ∀ i, H i → D i → M i)
    (G : ∀ i, X i → D (i + 1) → Y i) (split : ∀ i, Y i ≃ D i × L i)
    (hist : ∀ i, H i × X i ≃ H (i + 1)) (out : ∀ i, M i × L i ≃ M (i + 1))
    (hjoint : ∀ i, P (i + 1) = (joint (P i) (Q i)).map (hist i))
    (halg : ∀ i x t, F (i + 1) (hist i x) t = out i (recycle (F i) (G i) (split i) x t))
    {k₀ e₀ : ℝ} (h₀ : HasEntropy k₀ (P 0)) (hF : Extractor k₀ e₀ (F 0)) {k e : ℕ → ℝ}
    (hc : ∀ i x, P i x ≠ 0 → HasEntropy (k i) (Q i x)) (hG : ∀ i, Extractor (k i) (e i) (G i))
    (t : ℕ) : Close (e₀ + ∑ i ∈ range t, e i) (run (F t) (P t)) (uniformFintype (M t)) := by
  induction t with
  | zero => simpa using hF _ h₀
  | succ t ih =>
    let _ := Fintype.ofFinite (L t)
    have h := close_map (append_block (P t) (Q t) (F t) (G t) (split t) ih (hc t) (hG t)) (out t)
    rw [uniform_equiv] at h
    have eq : run (F (t+1)) (P (t+1)) =
        (run (recycle (F t) (G t) (split t)) (joint (P t) (Q t))).map (out t) := by
      rw [hjoint]; simp only [run, bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext x; congr 1; funext s; exact halg t x s
    rw [eq, sum_range_succ, ← add_assoc]; exact h

local notation "Bits" n:max => Fin n → Bool

/-- **Bit lengths under a literal prefix split.** For two conditionally valid blocks and two
ordinary extractors, suppose the second output has $d_1+z$ bits, with $d_1$ the seed length
of the first extractor. Using just $d_2$ external seed bits, split off the first $d_1$ bits,
extract $m_1$ bits from block one, and append the retained $z$ bits. The resulting $m_1+z$-bit
string is within the sum of the two extractor errors of uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, Lemma 6.27, pp. 189–190: the output has m₁+m₂−d₁ bits using d₂ seed bits when m₂≥d₁.
Here m₂=d₁+z supplies a literal d₁-bit prefix, leaves z bits, and gives error e₁+e₂. -/
theorem two_block_bits {n₁ n₂ d₁ d₂ m₁ z : ℕ} (P : PMF (Fin n₁ → Bool))
    (Q : (Fin n₁ → Bool) → PMF (Fin n₂ → Bool)) (F : Bits n₁ → Bits d₁ → Bits m₁)
    (G : Bits n₂ → Bits d₂ → Bits(d₁ + z)) {k₁ k₂ e₁ e₂ : ℝ} (hP : HasEntropy k₁ P)
    (hQ : ∀ x, P x ≠ 0 → HasEntropy k₂ (Q x)) (hF : Extractor k₁ e₁ F) (hG : Extractor k₂ e₂ G) :
    Close (e₁ + e₂) ((run (recycle F G (Fin.appendEquiv d₁ z).symm) (joint P Q)).map
      (Fin.appendEquiv m₁ z)) (uniformFintype (Fin (m₁ + z) → Bool)) := by
  have h := close_map (two_block P Q F G (Fin.appendEquiv d₁ z).symm hP hQ hF hG)
    (Fin.appendEquiv m₁ z)
  rwa [uniform_equiv] at h

end MathlibExt.InformationTheory.BlockSourceSeedRecycling
