/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dispersers, trapped rows and empty rectangles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.20, p. 182, and §5.3.3, Proposition 5.33, pp. 154–155: dispersion is
coverage by neighborhoods and expansion has a full-agreement list test. Here these give an exact
integer rectangle threshold and an attained minimum support for finite capped laws. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.DisperserRectangles

open Finset

variable {X D Y : Type*}

/-- **Atom-capped source.** A finite input law has nonnegative real masses summing to one.
At positive integer $K$, require each mass to be at most $1/K$, the min-entropy condition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182: the source tests all k-sources with K=2^k
integral; here normalized real masses on any finite input alphabet have cap 1/K. -/
def Source [Fintype X] (K : ℕ) (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1 / (K : ℝ)) ∧ ∑ x, p x = 1

/-- **Distinct neighbors.** For a labeled map from left vertices and seed labels to the right
alphabet, collect all endpoints reached from a given left set, without counting repetitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3.3, Proposition 5.33 and proof, pp. 154–155: N(S) is the set of reached right vertices; here
it is the union over all rows in S and all labels, ignoring multiplicity. -/
def neighbors [Fintype D] [DecidableEq Y] (f : X → D → Y) (S : Finset X) : Finset Y :=
  (S ×ˢ univ).image fun z ↦ f z.1 z.2

/-- **Positive support.** For real masses on a finite alphabet, count exactly the points at
which the mass is strictly positive; zero-mass vertices are not covered.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19, p. 182: the requirement concerns support size, not closeness to
uniform; here support consists exactly of atoms of positive mass. -/
noncomputable def positive [Fintype X] (p : X → ℝ) : Finset X := univ.filter fun x ↦ 0 < p x

/-- **Output mass with a uniform seed.** Independently sample a left vertex with law $p$ and
a uniform label from a nonempty finite label type. The mass at $y$ counts all labeled edges
ending at $y$, weighting each by its starting mass divided by the degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182: Disp(X,U_d) uses a uniform independent
seed; here its finite mass formula counts each labeled edge with its multiplicity. -/
noncomputable def output [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (p : X → ℝ)
    (y : Y) := (∑ x, ∑ d, if f x d = y then p x else 0) / Fintype.card D

private lemma mem_neighbors [Fintype D] [DecidableEq Y] (f : X → D → Y) (S : Finset X) (y : Y) :
    y ∈ neighbors f S ↔ ∃ x ∈ S, ∃ d, f x d = y := by
  simp [neighbors, Prod.exists]

private lemma mono_neighbors [Fintype D] [DecidableEq Y] (f : X → D → Y) {S T : Finset X}
    (h : S ⊆ T) : neighbors f S ⊆ neighbors f T := by
  intro y hy; obtain ⟨x,hx,d,hd⟩ := (mem_neighbors ..).mp hy
  exact (mem_neighbors ..).mpr ⟨x, h hx, d, hd⟩

/-- **Support of the induced probability law.** For any normalized nonnegative law on the
finite left type and nonempty finite seed type, the output law is normalized and nonnegative.
Its positive support is exactly the set of distinct neighbors of the positive input support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.20, p. 182, identifies dispersers with expanders. For an arbitrary finite
input law, normalization and equality of positive output support with the neighborhood of
positive input support are proved here. -/
theorem output_spec [Fintype X] [Fintype D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (f : X → D → Y) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (∀ y, 0 ≤ output f p y) ∧ (∑ y, output f p y) = 1 ∧
      positive (output f p) = neighbors f (positive p) := by
  classical
  have hD : 0 < (Fintype.card D : ℝ) := by positivity
  have hn x d y : 0 ≤ (if f x d = y then p x else 0) := by split <;> first | exact hp x | rfl
  refine ⟨fun y ↦ div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun d _ ↦ hn x d y) hD.le, ?_, ?_⟩
  · have H x : (∑ y, ∑ d, if f x d = y then p x else 0) = Fintype.card D * p x := by
      rw [sum_comm]; simp
    simp only [output, ← sum_div]; rw [sum_comm]
    simp_rw [H, ← mul_sum, hs, mul_one, div_self hD.ne']
  · ext y; simp only [positive, mem_filter, mem_univ, true_and, output, div_pos_iff_of_pos_right hD,
      mem_neighbors]
    constructor
    · intro h; by_contra! hh
      have he x d : (if f x d = y then p x else 0) = 0 := by
        split <;> rename_i he
        · by_contra hne; exact hh x (lt_of_le_of_ne (hp x) (Ne.symm hne)) d he
        · rfl
      simp [he] at h
    · rintro ⟨x,hx,d,hd⟩
      apply sum_pos' (fun u _ ↦ sum_nonneg fun v _ ↦ hn u v y)
      exact ⟨x, mem_univ _, sum_pos' (fun v _ ↦ hn x v y) ⟨d, mem_univ _, by simpa [hd] using hx⟩⟩

private noncomputable def flat [DecidableEq X] (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

private lemma flat_spec [Fintype X] [DecidableEq X] (S : Finset X) (hS : 0 < S.card) :
    Source S.card (flat S) ∧ positive (flat S) = S := by
  have h : 0 < (S.card : ℝ) := by exact_mod_cast hS
  refine ⟨⟨fun x ↦ ?_, ?_⟩, ?_⟩
  · by_cases hx : x ∈ S <;> simp [flat, hx, h.le]
  · simp [flat, h.ne']
  · ext x; by_cases hx : x ∈ S <;> simp [positive, flat, hx, h]

private lemma enough [Fintype X] {K : ℕ} (hk : 0 < K) {p : X → ℝ} (hp : Source K p) :
    K ≤ (positive p).card := by
  have hsum : ∑ x ∈ positive p, p x = 1 := by
    rw [← hp.2]; apply sum_subset (subset_univ _)
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, h⟩)) (hp.1 x).1
  have h := sum_le_sum (s := positive p) (fun x _ ↦ (hp.1 x).2)
  rw [hsum, sum_const, nsmul_eq_mul, mul_one_div] at h
  exact_mod_cast (one_le_div₀ (by exact_mod_cast hk)).mp h

/-- **All capped sources versus sets of exactly $K$ rows.** For finite alphabets, nonempty
uniform seed labels, and $K>0$, coverage of at least $B$ right vertices for every $1/K$-capped
source is equivalent to that same coverage for the distinct neighbors of every $K$-row set.
Take $B=(1-\varepsilon)|Y|$ for the usual disperser threshold. No flat decomposition is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.20, p. 182: for K=2^k the required coverage is (1−ε)M for every K-element
neighborhood; here the equivalence with all capped sources is proved at any real coverage
threshold, without a flat decomposition. -/
theorem support_iff [Fintype X] [Fintype D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (f : X → D → Y) {K : ℕ} (hk : 0 < K) (B : ℝ) :
    (∀ p, Source K p → B ≤ ((positive (output f p)).card : ℝ)) ↔
      ∀ S : Finset X, S.card = K → B ≤ ((neighbors f S).card : ℝ) := by
  classical
  constructor
  · intro h S hs
    obtain ⟨hp,he⟩ := flat_spec S (hs ▸ hk)
    specialize h (flat S) (hs ▸ hp)
    rwa [(output_spec f _ (fun x ↦ (hp.1 x).1) hp.2).2.2, he] at h
  · intro h p hp
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (enough hk hp)
    rw [(output_spec f p (fun x ↦ (hp.1 x).1) hp.2).2.2]
    exact (h S hc).trans (by exact_mod_cast card_le_card (mono_neighbors f hS))

/-- **Rows trapped inside a right set.** Given a subset $T$ of the actual output alphabet,
collect those left vertices for which every seed label leads into $T$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3.3, Proposition 5.33 and proof, pp. 154–155: the proof uses the list of rows with all
neighbors in T⊆[M]; here T ranges over the output alphabet, not seed–output pairs. -/
def trapped [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (T : Finset Y) : Finset X :=
  univ.filter fun x ↦ ∀ d, f x d ∈ T

private lemma trap_iff [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y)
    (S : Finset X) (T : Finset Y) : S ⊆ trapped f T ↔ neighbors f S ⊆ T := by
  constructor
  · rintro h y hy; obtain ⟨x,hx,d,rfl⟩ := (mem_neighbors ..).mp hy
    exact (mem_filter.mp (h hx)).2 d
  · intro h x hx; exact mem_filter.mpr ⟨mem_univ _, fun d ↦ h ((mem_neighbors ..).mpr ⟨x,hx,d,rfl⟩)⟩

/-- **Trapped-row characterization.** For a finite set of left vertices, finite seed labels,
integer $K$ and real coverage threshold $B$, every $K$-row neighborhood has size at least $B$
exactly when every right set of size *strictly less* than $B$ traps *strictly fewer* than $K$
rows. This criterion tests right vertices, not pairs of seed labels and right vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3.3, Proposition 5.33, pp. 154–155: following its proof with T⊆[M], rather than the
seed–output type in its statement, this gives the full-agreement iff with strict thresholds
|T|<B and list size <K. -/
theorem trapped_iff [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (K : ℕ) (B : ℝ) :
    (∀ S : Finset X, S.card = K → B ≤ ((neighbors f S).card : ℝ)) ↔
      ∀ T : Finset Y, (T.card : ℝ) < B → (trapped f T).card < K := by
  constructor
  · intro h T ht; by_contra! hn
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hn
    exact ht.not_ge ((h S hc).trans (Nat.cast_le.mpr (card_le_card ((trap_iff ..).mp hS))))
  · intro h S hc; by_contra! ht
    have hn := h _ ht
    have hs : S ⊆ trapped f (neighbors f S) := (trap_iff ..).mpr (Subset.rfl)
    exact hn.not_ge (hc ▸ card_le_card hs)

/-- **Sharp forbidden rectangle size.** For $K>0$, $\varepsilon\ge0$, finite alphabets and a
nonempty uniform seed type, all $1/K$-capped sources cover at least $(1-\varepsilon)M$
outputs exactly when every rectangle of $K$ left rows and $\lfloor\varepsilon M\rfloor+1$
right vertices contains an edge, where $M=|Y|$. The extra one matters: exactly
$\lfloor\varepsilon M\rfloor$ missing vertices are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3.3, Proposition 5.33, pp. 154–155, and §6.2.2, Proposition 6.20, p. 182: from their list and
coverage conditions we derive the forbidden empty rectangle with K rows and exactly floor(εM)+1
actual outputs. Equality at floor(εM) missing vertices is allowed. -/
theorem rectangles [Fintype X] [Fintype D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (f : X → D → Y) {K : ℕ} (hk : 0 < K) {ε : ℝ} (hε : 0 ≤ ε) :
    let M := (Fintype.card Y : ℝ)
    (∀ p, Source K p → (1-ε)*M ≤ ((positive (output f p)).card : ℝ)) ↔
      ∀ S : Finset X, S.card = K → ∀ T : Finset Y, T.card = ⌊ε*M⌋₊ + 1 →
        ∃ x ∈ S, ∃ d, f x d ∈ T := by
  classical
  intro M; rw [support_iff f hk]
  have hmiss (S : Finset X) : (1-ε)*M ≤ ((neighbors f S).card : ℝ) ↔
      (neighbors f S)ᶜ.card ≤ ⌊ε*M⌋₊ := by
    have hpos : 0 ≤ ε*M := mul_nonneg hε (Nat.cast_nonneg _)
    rw [Nat.le_floor_iff hpos, card_compl, Nat.cast_sub (card_le_univ _)]
    dsimp [M]; constructor <;> intro h <;> linarith
  constructor
  · intro h S hS T hT; by_contra! hh
    have hin : T ⊆ (neighbors f S)ᶜ := by
      intro y hy; apply mem_compl.mpr
      intro hn; obtain ⟨x,hx,d,rfl⟩ := (mem_neighbors ..).mp hn; exact hh x hx d hy
    have := card_le_card hin; have := (hmiss S).mp (h S hS); omega
  · intro h S hS; apply (hmiss S).mpr; by_contra! hn
    obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hn)
    obtain ⟨x,hx,d,hy⟩ := h S hS T hc
    exact (mem_compl.mp (hT hy)) ((mem_neighbors ..).mpr ⟨x,hx,d,rfl⟩)

/-- **The worst output support is attained by a flat source.** For a labeled map on finite
alphabets with nonempty seed type and $1\le K\le |X|$, some $K$-row set $S$ has a neighborhood
whose cardinality is the *least attained* output support among all $1/K$-capped sources. The
witness law is uniform on $S$, even when different rows or labels share endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.20, p. 182, characterizes dispersers by expansion of K-element
neighborhoods. Here a flat K-row source attaining the least support among all capped laws is
proved to exist for 1≤K≤|X|. -/
theorem worst_support [Fintype X] [Fintype D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (f : X → D → Y) {K : ℕ} (hk : 0 < K) (hle : K ≤ Fintype.card X) :
    ∃ S : Finset X, S.card = K ∧ IsLeast
      {m : ℕ | ∃ p, Source K p ∧ (positive (output f p)).card = m} (neighbors f S).card := by
  classical
  let A := (univ : Finset X).powersetCard K
  have hA : A.Nonempty := powersetCard_nonempty.mpr (by simpa using hle)
  obtain ⟨S, hS, hmin⟩ := exists_min_image A (fun S ↦ (neighbors f S).card) hA
  have hc := (mem_powersetCard.mp hS).2
  obtain ⟨hp, he⟩ := flat_spec S (hc ▸ hk)
  refine ⟨S, hc, ⟨flat S, hc ▸ hp, ?_⟩, ?_⟩
  · rw [(output_spec f _ (fun x ↦ (hp.1 x).1) hp.2).2.2, he]
  · rintro m ⟨p,hw,rfl⟩
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (enough hk hw)
    rw [(output_spec f _ (fun x ↦ (hw.1 x).1) hw.2).2.2]
    exact (hmin T (mem_powersetCard.mpr ⟨subset_univ _, ht⟩)).trans
      (card_le_card (mono_neighbors f hT))

end MathlibExt.InformationTheory.DisperserRectangles
