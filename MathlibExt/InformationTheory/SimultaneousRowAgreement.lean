/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous agreement lists for a random neighbor table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1 and Theorem 8.2, pp. 286–287; The source states one simultaneous list bound
and leaves its proof as an exercise; here a weighted integer-threshold theorem supplies a proof.
-/

public section

namespace InformationTheory.SimultaneousRowAgreement

open Finset MeasureTheory

private abbrev Row (D M : ℕ) := Fin D → Fin M
private abbrev Table (N D M : ℕ) := Fin N → Row D M
private def positions {D M : ℕ} (T : Finset (Fin M)) (w : Row D M) := univ.filter (fun i ↦ w i ∈ T)

/-- **Rows meeting an integer hit threshold.**
A row of the table qualifies when at least $h$ of its $D$ positions land in the target set
$T$. Hits are counted with multiplicity in positions; the result is a set of row indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Theorem 8.2, p. 287; The source uses fractional agreement lists; here rows are selected by
an integer lower bound on the number of hits. -/
@[expose] def rows {N D M : ℕ} (G : Fin N → Fin D → Fin M) (T : Finset (Fin M)) (h : ℕ) :=
  univ.filter (fun x ↦ h ≤ (univ.filter (fun i ↦ G x i ∈ T)).card)

/-- **Binomial tail by counting complete rows.**
Out of $M^D$ rows, sum the counts having exactly $j$ hits, for $h\le j\le D$, when the target
has size $t\le M$. Here $M>0$; both natural differences in the expression are truncated at
zero in general. An empty summation interval contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1, pp. 286–287; The book defines the tail via iid Bernoulli trials; here it
is defined by counting full M-ary words at each feasible hit count. -/
@[expose] noncomputable def tail (D M t h : ℕ) : ℝ :=
  ((∑ j ∈ Icc h D, D.choose j * t ^ j * (M - t) ^ (D - j) : ℕ) : ℝ) / (M : ℝ) ^ D

/-- **Normalized binomial sum.**
For output size $M>0$, target size $0\le t\le M$, degree $D$ and integer cutoff $h$, the
counting formula is the sum of binomial masses at $j=h,\ldots,D$ with success probability
$p=t/M$. Natural subtraction in $D-j$ clips at zero, but every summation index is at most $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1, pp. 286–287; The source uses the Bernoulli tail; here the normalized row
count is proved equal to its binomial sum at success probability t/M. -/
theorem tail_eq (D M t h : ℕ) [NeZero M] (ht : t ≤ M) :
    tail D M t h = ∑ j ∈ Icc h D,
      (D.choose j : ℝ) * (t / (M : ℝ)) ^ j * (1 - t / (M : ℝ)) ^ (D - j) := by
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have he : 1 - t / (M : ℝ) = ((M : ℝ) - t) / M := by field_simp
  rw [tail, Nat.cast_sum, sum_div]; apply sum_congr rfl; intro j hj
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ht, he, div_pow]
  rw [show (M : ℝ) ^ D = M ^ j * (M : ℝ) ^ (D - j) by
    rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hj).2]]
  ring

private lemma pattern {D M : ℕ} (T : Finset (Fin M)) (A : Finset (Fin D)) :
    (univ.filter (fun w : Row D M ↦ positions T w = A)).card =
      T.card ^ A.card * (M - T.card) ^ (D - A.card) := by
  have he : univ.filter (fun w : Row D M ↦ positions T w = A) =
      Fintype.piFinset (fun i ↦ if i ∈ A then T else Tᶜ) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, positions]
    constructor
    · intro h i; specialize h i
      by_cases hi : i ∈ A <;> simp_all
    · intro h i; specialize h i
      by_cases hi : i ∈ A <;> simp_all
  rw [he, Fintype.card_piFinset]; simp only [apply_ite, card_compl, Fintype.card_fin]
  rw [prod_ite]; simp [card_compl, show univ.filter (fun i ↦ i ∉ A) = Aᶜ by ext; simp]

private lemma exact_hits {D M : ℕ} (T : Finset (Fin M)) (j : ℕ) :
    (univ.filter (fun w : Row D M ↦ (positions T w).card = j)).card =
    D.choose j * T.card ^ j * (M - T.card) ^ (D - j) := by
  let S := univ.filter (fun w : Row D M ↦ (positions T w).card = j)
  rw [card_eq_sum_card_fiberwise (s := S) (t := univ.powersetCard j) (f := positions T)
    (fun w hw ↦ mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hw).2⟩)]
  have he A (hA : A ∈ (univ : Finset (Fin D)).powersetCard j) :
      (S.filter fun w ↦ positions T w = A).card = T.card ^ j * (M - T.card) ^ (D - j) := by
    have hc := (mem_powersetCard.mp hA).2
    have eq : S.filter (fun w ↦ positions T w = A) = univ.filter (fun w ↦ positions T w = A) := by
      ext w; by_cases h : positions T w = A <;> simp [S, h, hc]
    rw [eq, pattern, hc]
  rw [sum_congr rfl he]; simp [Nat.mul_assoc]

private abbrev good {D M : ℕ} (T : Finset (Fin M)) (h : ℕ) :=
  univ.filter (fun w : Row D M ↦ h ≤ (positions T w).card)

private lemma good_set {D M : ℕ} (T : Finset (Fin M)) (h : ℕ) :
    (↑(good (D := D) T h) : Set (Row D M)) = {w | h ≤ (positions T w).card} := by
  ext w; simp [good]

private lemma count_tail {D M : ℕ} (T : Finset (Fin M)) (h : ℕ) :
    (good (D := D) T h).card = ∑ j ∈ Icc h D, D.choose j * T.card ^ j * (M - T.card) ^ (D - j) := by
  rw [card_eq_sum_card_fiberwise (f := fun w ↦ (positions T w).card) (t := Icc h D)
    (fun w hw ↦ mem_Icc.mpr ⟨(mem_filter.mp hw).2, by simpa using card_le_univ (positions T w)⟩)]
  apply sum_congr rfl; intro j hj
  rw [← exact_hits T j]; congr 1; ext w
  by_cases hh : (positions T w).card = j <;> simp [hh,(mem_Icc.mp hj).1]

/-- **Exact probability of one qualifying row.**
For $M>0$ choose a full length-$D$ row uniformly from all functions into the output alphabet.
The probability of obtaining at least $h$ hits in $T$ is the binomial tail at $t=|T|$.
In particular at threshold $D$ this is $(t/M)^D$, including the full-agreement convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1, pp. 286–287; The source specifies full agreement separately; here uniform
M-ary rows realize the tail, including (t/M)^D at h=D. -/
theorem row_probability (D M h : ℕ) [NeZero M] (T : Finset (Fin M)) :
    (PMF.uniformFintype (Fin D → Fin M)).toMeasure.real
      {w | h ≤ (univ.filter (fun i ↦ w i ∈ T)).card} = tail D M T.card h ∧
    tail D M T.card D = (T.card / (M : ℝ)) ^ D := by
  constructor
  · change (PMF.uniformFintype (Row D M)).toMeasure.real {w | h ≤ (positions T w).card} = _
    rw [← good_set (D := D) T h, measureReal_def,
      PMF.toMeasure_uniformFintype_apply _ (good (D := D) T h).measurableSet]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← Set.toFinset_card]
    simp [count_tail, tail]
  · simp [tail, div_pow]

/-- **Budget charge for one size pair and threshold.**
For $N$ rows, $D$ positions, $M>0$ symbols, a requested list cap $K>0$ and targets of
cardinality $t$, multiply the number of $K$-row and $t$-symbol subsets by the $K$th power
of the exact one-row tail. This pays for the event that at least $K$ rows qualify.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Theorem 8.2, p. 287; The source uses two subset counts and a Kth tail power; here that
product is the charge for an integer hit threshold. -/
@[expose] noncomputable def charge (N D M K t h : ℕ) : ℝ :=
  N.choose K * M.choose t * tail D M t h ^ K

private noncomputable abbrev law (N D M : ℕ) [NeZero M] : Measure (Table N D M) :=
  Measure.pi fun _ ↦ (PMF.uniformFintype (Row D M)).toMeasure

private lemma witness {N D M : ℕ} [NeZero M] (S : Finset (Fin N)) (T : Finset (Fin M)) (h : ℕ) :
    (law N D M).real {G | S ⊆ rows G T h} = tail D M T.card h ^ S.card := by
  classical
  let E : Set (Row D M) := ↑(good (D := D) T h)
  let f (i : Fin N) : Set (Row D M) := if i ∈ S then E else Set.univ
  have hs : {G : Table N D M | S ⊆ rows G T h} = Set.univ.pi f := by
    ext G; change (S ⊆ rows G T h) ↔ ∀ i ∈ Set.univ, G i ∈ f i
    simp only [Set.mem_univ, true_implies]; constructor
    · intro hh i; by_cases hi : i ∈ S
      · rw [show f i = E from ite_eq_left hi]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hh hi)).2⟩
      · simp [f, hi]
    · intro hh i hi; have he : G i ∈ E := by simpa [f, hi] using hh i
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  rw [hs, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hp i : ((PMF.uniformFintype (Row D M)).toMeasure (f i)).toReal =
      if i ∈ S then tail D M T.card h else 1 := by
    by_cases hi : i ∈ S
    · simp only [f, ite_eq_left hi, E, good_set]; exact (row_probability D M h T).1
    · simp [f, hi]
  simp only [hp, prod_ite_mem, univ_inter, prod_const]

private lemma one_charge {N D M K t : ℕ} [NeZero M] (h : ℕ) :
    (law N D M).real {G | ∃ T : Finset (Fin M), T.card = t ∧ K ≤ (rows G T h).card} ≤
      charge N D M K t h := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard K
  let V := (univ : Finset (Fin M)).powersetCard t
  let E (p : U × V) := {G : Table N D M | p.1.val ⊆ rows G p.2.val h}
  have sub : {G : Table N D M | ∃ T : Finset (Fin M), T.card = t ∧ K ≤ (rows G T h).card} ⊆
      ⋃ p, E p := by
    rintro G ⟨T, hT, hh⟩; obtain ⟨S, hS, hK⟩ := exists_subset_card_eq hh
    exact Set.mem_iUnion.mpr ⟨(⟨S, mem_powersetCard.mpr ⟨subset_univ _, hK⟩⟩,
      ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩⟩), hS⟩
  apply (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  have he (p : U × V) : (law N D M).real (E p) = tail D M t h ^ K := by
    dsimp only [E]
    rw [witness, (mem_powersetCard.mp p.1.property).2, (mem_powersetCard.mp p.2.property).2]
  simp only [he, sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul]
  simp [U, V, charge, Nat.cast_mul]

private lemma anti {N D M : ℕ} (G : Table N D M) (T : Finset (Fin M)) {u v : ℕ} (hu : u ≤ v) :
    rows G T v ⊆ rows G T u := fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, hu.trans (mem_filter.mp hx).2⟩

/-- **Random-table failure bound at a fixed size pair.**
The rows of an $N$ by $D$ table are independent uniform words over $M>0$ symbols. For fixed
$K,t,h$, the probability that some $t$-element target has at least $K$ qualifying rows is
at most the binomial charge. The two subset counts enumerate row and target witnesses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Theorem 8.2, p. 287; The source leaves the proof as an exercise; independent row witnesses
here bound the probability that a t-set has at least K qualifying rows. -/
theorem list_tail {N D M K t : ℕ} [NeZero M] (h : ℕ) :
    (Measure.pi (fun _ : Fin N ↦ (PMF.uniformFintype (Fin D → Fin M)).toMeasure)).real
      {G | ∃ T : Finset (Fin M), T.card = t ∧ K ≤ (rows G T h).card} ≤ charge N D M K t h :=
  one_charge h

private lemma any_threshold {N D M : ℕ} [NeZero M] (K t : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    (law N D M).real {G | ∃ (h : ℕ) (T : Finset (Fin M)), charge N D M K t h ≤ b ∧
      T.card = t ∧ K ≤ (rows G T h).card} ≤ b := by
  classical
  by_cases hh : ∃ h, charge N D M K t h ≤ b
  · let u := Nat.find hh
    have sub : {G : Table N D M | ∃ h T, charge N D M K t h ≤ b ∧ T.card = t ∧
        K ≤ (rows G T h).card} ⊆ {G | ∃ T, T.card = t ∧ K ≤ (rows G T u).card} := by
      rintro G ⟨h, T, hc, ht, hs⟩
      exact ⟨T, ht, hs.trans (card_le_card (anti G T (Nat.find_min' hh hc)))⟩
    exact (measureReal_mono sub).trans ((one_charge u).trans (Nat.find_spec hh))
  · have he : {G : Table N D M | ∃ h T, charge N D M K t h ≤ b ∧ T.card = t ∧
        K ≤ (rows G T h).card} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; rintro _ ⟨h, _, hc, _⟩; exact hh ⟨h, hc⟩
    rw [he, measureReal_empty]; exact hb

/-- **One table for all qualifying thresholds under a finite budget.**
Assign each $1\le K\le N$, $1\le t\le M$ a nonnegative budget, with total strictly below one.
There is one table $G$ such that for every such size pair, every $t$-element target and every
integer hit threshold $h$ whose charge fits the budget, fewer than $K$ rows qualify. The
budget is paid once per size pair, not once per threshold: protect its least feasible $h$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Theorem 8.2, p. 287; The source uses 1/(4K²t²); here any nonnegative allocation totaling
less than one suffices, charging only the least qualifying cutoff per pair. -/
theorem simultaneous (N D M : ℕ) [NeZero M] (w : ℕ → ℕ → ℝ) (hw : ∀ K t, 0 ≤ w K t)
    (htotal : (∑ i : Fin N, ∑ j : Fin M, w (i.val + 1) (j.val + 1)) < 1) :
    ∃ G : Fin N → Fin D → Fin M, ∀ (K : ℕ) (T : Finset (Fin M)) (h : ℕ),
      0 < K → T.Nonempty → charge N D M K T.card h ≤ w K T.card → (rows G T h).card < K := by
  classical
  let B (p : Fin N × Fin M) := {G : Table N D M | ∃ (h : ℕ) (T : Finset (Fin M)),
    charge N D M (p.1.val + 1) (p.2.val + 1) h ≤ w (p.1.val + 1) (p.2.val + 1) ∧
      T.card = p.2.val + 1 ∧ p.1.val + 1 ≤ (rows G T h).card}
  have hl : (law N D M).real (⋃ p, B p) < 1 := by
    apply (measureReal_iUnion_fintype_le B).trans_lt
    apply (sum_le_sum (s := univ) (fun p _ ↦ any_threshold (N := N) (D := D) (M := M)
      (p.1.val + 1) (p.2.val + 1) _ (hw _ _))).trans_lt
    simpa only [Fintype.sum_prod_type] using htotal
  obtain ⟨G, hG⟩ : ∃ G, G ∉ ⋃ p, B p := by
    by_contra! hall; rw [Set.eq_univ_of_forall hall] at hl; simp at hl
  refine ⟨G,?_⟩; intro K T h hK hT hc; by_contra! hbig
  have hkN : K ≤ N := hbig.trans (by simpa using card_le_univ (rows G T h))
  have htM : T.card ≤ M := by simpa using card_le_univ T
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have ht := card_pos.mpr hT
  let p : Fin N × Fin M := (⟨i, by omega⟩,⟨T.card - 1, by omega⟩)
  apply hG; apply Set.mem_iUnion.mpr; refine ⟨p, h, T,?_,?_, hbig⟩
  · dsimp [p]; simpa only [Nat.sub_add_cancel ht] using hc
  · exact (Nat.sub_add_cancel ht).symm

/-- **Integer cutoff for the real agreement convention.**
At positive degree $D$ and $0<\alpha<1$, agreement must strictly exceed $\alpha$, requiring
$\lfloor D\alpha\rfloor+1$ hits. At $\alpha=1$ the convention is instead full agreement:
all $D$ positions must hit. The value outside this parameter interval is not used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1, pp. 286–287; The source uses strict excess for α<1 and full agreement at
one; here the integer cutoffs are ⌊Dα⌋+1 and D, respectively. -/
@[expose] noncomputable def cutoff (D : ℕ) (α : ℝ) := if α = 1 then D else ⌊D * α⌋₊+1

/-- **Meaning of the real agreement list.**
For $D>0$, $0<\alpha\le1$, a row is in the integer-cutoff list exactly when all positions
hit at $\alpha=1$, or its empirical hit fraction exceeds $\alpha$ at $\alpha<1$. In
particular an exact tie at an interior threshold is excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.1 and Theorem 8.2, pp. 286–287; Integer-list membership is proved equivalent
to the source’s fractional test, excluding interior ties but accepting full agreement at one. -/
theorem mem_cutoff {N D M : ℕ} (hD : 0 < D) (G : Fin N → Fin D → Fin M) (T : Finset (Fin M))
    (x : Fin N) {α : ℝ} (ha : α ∈ Set.Ioc 0 1) : x ∈ rows G T (cutoff D α) ↔
    if α = 1 then ∀ i, G x i ∈ T else α < ((univ.filter fun i ↦ G x i ∈ T).card : ℝ) / D := by
  by_cases h : α = 1
  · simp only [rows, cutoff, h, ite_true, mem_filter, mem_univ, true_and]
    constructor
    · intro hc
      have he : univ.filter (fun i ↦ G x i ∈ T) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simpa using hc)
      intro i; exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ univ.filter (fun j ↦ G x j ∈ T))).2
    · intro hh; simp [hh]
  · simp only [rows, cutoff, ite_eq_right h, mem_filter, mem_univ, true_and, Nat.succ_le_iff]
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) ha.1.le),
      lt_div_iff₀ (Nat.cast_pos.mpr hD), mul_comm]

private noncomputable def fee (K t : ℕ) : ℝ := 1 / (4 * (K : ℝ) ^ 2 * (t : ℝ) ^ 2)
private noncomputable abbrev delta (i : ℕ) := 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)

private lemma fee_total (N M : ℕ) :
    (∑ i : Fin N, ∑ j : Fin M, fee (i.val + 1) (j.val + 1)) < 1 := by
  have sumD (n : ℕ) : (∑ i : Fin n, delta i.val) = 1 - 1 / ((n : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; dsimp [delta]; push_cast; ring
  have one (i : ℕ) : 1 / (2 * ((i : ℝ) + 1) ^ 2) ≤ delta i := by
    dsimp [delta]; field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hd (i) : 0 ≤ delta i := (by positivity : (0 : ℝ) ≤ 1 / (2 * ((i : ℝ) + 1) ^ 2)).trans (one i)
  have hb (i j : ℕ) : fee (i + 1) (j + 1) ≤ delta i * delta j := by
    have h := mul_le_mul (one i) (one j) (by positivity) (hd i)
    dsimp [fee]; push_cast; convert h using 1; field_simp; ring
  apply (sum_le_sum (s := univ) (fun (i : Fin N) _ ↦ sum_le_sum (s := univ)
    (fun (j : Fin M) _ ↦ hb i j))).trans_lt
  simp only [← mul_sum, ← sum_mul, sumD]
  have ha : 0 ≤ 1 - 1 / ((N : ℝ) + 1) := sumD N ▸ sum_nonneg (fun i _ ↦ hd i.val)
  have h1 : 1 - 1 / ((M : ℝ) + 1) ≤ 1 := sub_le_self _ (by positivity)
  have hpos : 0 < 1 / ((N : ℝ) + 1) := by positivity
  exact lt_of_le_of_lt (mul_le_of_le_one_right ha h1) (by linarith)

/-- **Unified list bounds on a single table.**
For $D,M>0$ there exists one $N$-row table that works for every nonempty target $T$, every
positive $K$, and every $0<\alpha\le1$ whose binomial charge is at most $1/(4K^2|T|^2)$:
the agreement list has strictly fewer than $K$ elements. The empty target has an empty list
at every allowed threshold, with no division by its cardinality. This is a nonconstructive
existence result; the strict list bound also implies the book's weak one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Theorem 8.2, p. 287; The source states a weak minimum-cap bound without proof; the same
table here gives <K for each qualifying positive K, with empty targets treated separately. -/
theorem unified (N D M : ℕ) [NeZero D] [NeZero M] : ∃ G : Fin N → Fin D → Fin M,
    ∀ (T : Finset (Fin M)) (α : ℝ), α ∈ Set.Ioc 0 1 →
      (T=∅ → rows G T (cutoff D α) = ∅) ∧ (T.Nonempty → ∀ K > 0,
      charge N D M K T.card (cutoff D α) ≤ 1 / (4 * (K : ℝ) ^ 2 * (T.card : ℝ) ^ 2) →
        (rows G T (cutoff D α)).card < K) := by
  obtain ⟨G, hG⟩ := simultaneous N D M fee (fun _ _ ↦ by dsimp [fee]; positivity) (fee_total N M)
  refine ⟨G,?_⟩; intro T α ha
  have hem (hT : T=∅) : rows G T (cutoff D α) = ∅ := by
    subst T
    have hp : 0 < cutoff D α := by unfold cutoff; split_ifs <;> first | exact NeZero.pos D | omega
    simp [rows, Nat.not_le_of_gt hp]
  exact ⟨hem, fun hT K hK hc ↦ hG K T _ hK hT hc⟩

end InformationTheory.SimultaneousRowAgreement
