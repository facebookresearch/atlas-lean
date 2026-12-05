/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DependenceForestLaw
public import MathlibExt.Probability.FiniteTransport
public import MathlibExt.Probability.TwoByTwoMargins

/-!
# Covariance-matched joint tables on a fingerprint tree network

Ludwig, Dührkop and Böcker (2018) score candidate structures against a predicted molecular
fingerprint, the predicted probabilities `p_i = P(X_i = 1)` of binary molecular properties `X_i`,
with a tree Bayesian network: a tree on the properties oriented away from a root `r`, with joint
law `P(x) = P(x_r) ∏_{(j, i)} P(x_j, x_i) / P(x_j)` over its edges `(j, i)`. The table of an edge
has marginals `p_j` and `p_i`, which leaves one degree of freedom, its entry `q₁₁`; it is set to
`c + p_j p_i` to give the pair a target covariance `c`, clamped so that the table stays a
probability table: `q₁₁ = max {0, p_j + p_i - 1, min {p_j, p_i, c + p_j p_i}}`.

Properties take values in `Bool`, with `true` for `1`. The tree is an
`InformationTheory.DependenceForest` whose only variable without a parent is the root, and the
joint law is its `tableLaw` (`MathlibExt/InformationTheory/DependenceForestLaw.lean`).

## Main definitions

* `clampedTable p p' c`: the clamped table of a pair with marginals `p` and `p'` and target
  covariance `c`;
* `IsPairTable p p' q`: `q` is a probability table of a pair of binary properties with marginals
  `p` and `p'`;
* `jointLaw τ p c`: the product of the clamped tables along the tree, which is the joint law of
  the network when the `p i` lie in `[0, 1]`.

## Main results

* `covariance_matched_joint_tables`: for every real `t`, exactly one table with the prescribed
  sums has the entry `q₁₁ = t`, and it is a probability table exactly when `t` lies in
  `[max {0, p + p' - 1}, min {p, p'}]`; the clamped table is a probability table with the
  prescribed marginals (Lemma 1 of the source); when it misses the target, no probability table
  with these marginals has its entry `q₁₁` beyond it (Lemmas 2 and 3), so its covariance is as
  close to the target as the marginals allow, and equal to it when the target can be met; and the
  joint law of a tree network is a probability law whose marginals are the `p_i`, whose law on
  each edge is the clamped table, and which factorizes as above with its own marginals.

The facts about one pair are also `clamped_pair_tables`, with no universe to fix. A pair table
is a coupling of the Bernoulli weight vectors `(p, 1 - p)` and `(p', 1 - p')`
(`isPairTable_iff_isCoupling`, for `MathlibExt.Probability.FiniteTransport.IsCoupling`), and the
interval is the real half of `MetaMathlibExt.two_by_two_cell_bounds` for the rows `p, 1 - p` and
the columns `p', 1 - p'`. The proofs for one pair go through that interval, onto which the clamp
projects the target `c + p p'`. The laws of the
network come from `InformationTheory.DependenceForest.sum_mul_tableLaw` and its companions.

## References

* M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
  identification via molecular fingerprints", *Bioinformatics* 34 (2018), i333–i340, Section 3.
-/

@[expose] public section

universe u

namespace Domains.Biology.ComputationalBiology.FingerprintTreeNetwork

open Finset InformationTheory

/-- **Clamped pair table of a fingerprint tree network.** For reals `p`, `p'` and `c`, the clamped
table is the function `Bool → Bool → ℝ` with entries
`q₁₁ = max (max 0 (p + p' - 1)) (min (min p p') (c + p * p'))`, `q₁₀ = p - q₁₁`, `q₀₁ = p' - q₁₁`
and `q₀₀ = 1 - (q₁₁ + q₁₀ + q₀₁)`: `clampedTable p p' c a b` is `q_{ab}`, with `true` for `1` and
`false` for `0`.

Source: M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3,
Eqs. (4) and (6). -/
noncomputable def clampedTable (p p' c : ℝ) (a b : Bool) : ℝ :=
  let q₁₁ := max (max 0 (p + p' - 1)) (min (min p p') (c + p * p'))
  match a, b with
  | true, true => q₁₁
  | true, false => p - q₁₁
  | false, true => p' - q₁₁
  | false, false => 1 - (q₁₁ + (p - q₁₁) + (p' - q₁₁))

/-- **Pair tables of a fingerprint tree network with given marginals.** For reals `p` and `p'`, a
table `q : Bool → Bool → ℝ` is a pair table with marginals `p` and `p'` when its four entries lie
in `[0, 1]` and sum to `1`, `q true true + q true false = p` and `q true true + q false true = p'`;
`q a b` is its entry at the values `a` and `b`, with `true` for `1`. Compare
`MathlibExt.Probability.FiniteTransport.IsCoupling` of the weight vectors
`b ↦ if b then p else 1 - p` and `b ↦ if b then p' else 1 - p'`, and
`MetaMathlibExt.two_by_two_cell_bounds`.

Source: M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3,
Eq. (4) and the requirement that the four entries lie in `[0, 1]`. -/
def IsPairTable (p p' : ℝ) (q : Bool → Bool → ℝ) : Prop :=
  (∀ a b, q a b ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ a, ∑ b, q a b = 1 ∧
    q true true + q true false = p ∧ q true true + q false true = p'

/-- **Product of clamped pair tables along a fingerprint tree network.** For a dependence forest
`τ` on a finite type `ι` and reals `p i` and `c j i`, `jointLaw τ p c x`, for `x : ι → Bool`, is
`τ.tableLaw μ q x` with `μ i b = p i` for `b = true`, `μ i b = 1 - p i` for `b = false` and
`q j i = clampedTable (p j) (p i) (c j i)`: the product over the `i : ι` of `μ i (x i)` when `i`
has no parent and of `clampedTable (p j) (p i) (c j i) (x j) (x i) / μ j (x j)` when `j` is the
parent of `i`, a quotient by `0` being `0`.

Source: M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3,
Eq. (3), with the tables of Eqs. (4) and (6). -/
noncomputable def jointLaw {ι : Type*} [Fintype ι] (τ : DependenceForest ι) (p : ι → ℝ)
    (c : ι → ι → ℝ) (x : ι → Bool) : ℝ :=
  τ.tableLaw (fun i b ↦ if b then p i else 1 - p i) (fun j i ↦ clampedTable (p j) (p i) (c j i)) x

section Tables

variable {p p' c : ℝ}

private theorem clampedTable_true_true :
    clampedTable p p' c true true = max (max 0 (p + p' - 1)) (min (min p p') (c + p * p')) :=
  rfl

private theorem clampedTable_true_false :
    clampedTable p p' c true false = p - clampedTable p p' c true true :=
  rfl

private theorem clampedTable_false_true :
    clampedTable p p' c false true = p' - clampedTable p p' c true true :=
  rfl

private theorem clampedTable_false_false :
    clampedTable p p' c false false = 1 - p - p' + clampedTable p p' c true true := by
  simp only [clampedTable]
  ring

-- A pair table with marginals `p` and `p'` is a coupling of the Bernoulli weight vectors
-- `(p, 1 - p)` and `(p', 1 - p')`, and conversely.
theorem isPairTable_iff_isCoupling (p p' : ℝ) (q : Bool → Bool → ℝ) :
    IsPairTable p p' q ↔ MathlibExt.Probability.FiniteTransport.IsCoupling
      (fun b ↦ if b then p else 1 - p) (fun b ↦ if b then p' else 1 - p') q := by
  constructor
  · rintro ⟨h01, hs, h1, h2⟩
    simp only [Fintype.sum_bool] at hs
    refine ⟨fun a b ↦ (h01 a b).1, fun a ↦ ?_, fun b ↦ ?_⟩
    · cases a <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · cases b <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · rintro ⟨h0, hrow, hcol⟩
    have r₁ := hrow true
    have r₀ := hrow false
    have c₁ := hcol true
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at r₁ r₀ c₁
    refine ⟨fun a b ↦ ⟨h0 a b, ?_⟩, ?_, r₁, c₁⟩
    · have := h0 true true
      have := h0 true false
      have := h0 false true
      have := h0 false false
      cases a <;> cases b <;> linarith
    · simp only [Fintype.sum_bool]
      linarith

-- The row and column sums of a pair table, as `MetaMathlibExt.two_by_two_cell_bounds` takes them.
private theorem sums_of_isPairTable {q : Bool → Bool → ℝ} (hq : IsPairTable p p' q) :
    q true true + q true false = p ∧ q false true + q false false = 1 - p ∧
      q true true + q false true = p' ∧ q true false + q false false = 1 - p' := by
  obtain ⟨-, hrow, hcol⟩ := (isPairTable_iff_isCoupling p p' q).mp hq
  have r₁ := hrow true
  have r₀ := hrow false
  have c₁ := hcol true
  have c₀ := hcol false
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at r₁ r₀ c₁ c₀
  exact ⟨r₁, r₀, c₁, c₀⟩

-- The entry `q₁₁` of a pair table lies in the interval `[max 0 (p + p' - 1), min p p']`: the real
-- half of `MetaMathlibExt.two_by_two_cell_bounds`, for the rows `p, 1 - p` and the columns
-- `p', 1 - p'`.
private theorem bounds_of_isPairTable {q : Bool → Bool → ℝ} (hq : IsPairTable p p' q) :
    max 0 (p + p' - 1) ≤ q true true ∧ q true true ≤ min p p' := by
  have h0 := ((isPairTable_iff_isCoupling p p' q).mp hq).1
  obtain ⟨r₁, r₀, c₁, c₀⟩ := sums_of_isPairTable hq
  have h := (MetaMathlibExt.two_by_two_cell_bounds.2 (r₁ := p) (r₂ := 1 - p) (c₁ := p')
    (c₂ := 1 - p') (x := q true true) (by ring)).mp
    ⟨q true false, q false true, q false false, h0 _ _, h0 _ _, h0 _ _, h0 _ _, r₁, r₀, c₁, c₀⟩
  rwa [show p + p' - (p + (1 - p)) = p + p' - 1 by ring] at h

-- The clamped entry `q₁₁` lies in the same interval.
private theorem bounds_clampedTable (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (p + p' - 1) ≤ clampedTable p p' c true true ∧
      clampedTable p p' c true true ≤ min p p' := by
  have hLU : max 0 (p + p' - 1) ≤ min p p' :=
    max_le (le_min hp.1 hp'.1) (le_min (by linarith [hp'.2]) (by linarith [hp.2]))
  rw [clampedTable_true_true]
  exact ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩

private theorem isPairTable_clampedTable (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) : IsPairTable p p' (clampedTable p p' c) := by
  obtain ⟨hL, hU⟩ := bounds_clampedTable (c := c) hp hp'
  have h0 := (max_le_iff.mp hL).1
  have h1 := (max_le_iff.mp hL).2
  have h2 := (le_min_iff.mp hU).1
  have h3 := (le_min_iff.mp hU).2
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hp'0, hp'1⟩ := hp'
  refine ⟨fun a b ↦ ?_, ?_, ?_, ?_⟩
  · cases a <;> cases b <;>
      simp only [clampedTable_false_false, clampedTable_false_true, clampedTable_true_false,
        Set.mem_Icc] <;> constructor <;> linarith
  · simp only [Fintype.sum_bool, clampedTable_false_false, clampedTable_false_true,
      clampedTable_true_false]
    ring
  · rw [clampedTable_true_false]
    ring
  · rw [clampedTable_false_true]
    ring

-- A table with the prescribed sums is determined by its entry `q₁₁`.
private theorem eq_of_sums {q q' : Bool → Bool → ℝ}
    (hq : ∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧ q true true + q false true = p')
    (hq' : ∑ a, ∑ b, q' a b = 1 ∧ q' true true + q' true false = p ∧
      q' true true + q' false true = p')
    (h : q true true = q' true true) : q = q' := by
  obtain ⟨hs, h1, h2⟩ := hq
  obtain ⟨hs', h1', h2'⟩ := hq'
  simp only [Fintype.sum_bool] at hs hs'
  funext a b
  cases a <;> cases b <;> linarith

-- Every value of `q₁₁` is that of exactly one table with the prescribed sums.
private theorem existsUnique_of_sums (t : ℝ) : ∃! q : Bool → Bool → ℝ,
    (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧ q true true + q false true = p') ∧
      q true true = t := by
  refine ⟨fun a b ↦ match a, b with
    | true, true => t
    | true, false => p - t
    | false, true => p' - t
    | false, false => 1 - p - p' + t, ⟨⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · simp only [Fintype.sum_bool]
    ring
  · ring
  · ring
  · rintro q ⟨hq, ht⟩
    refine eq_of_sums hq ⟨?_, ?_, ?_⟩ ht
    · simp only [Fintype.sum_bool]
      ring
    · ring
    · ring

-- A table with the prescribed sums is a pair table exactly when its entry `q₁₁` lies in
-- `[max 0 (p + p' - 1), min p p']`: by `MetaMathlibExt.two_by_two_cell_bounds`, whose witnesses
-- the prescribed sums force to be the other three entries, and `isPairTable_iff_isCoupling`.
private theorem isPairTable_iff (q : Bool → Bool → ℝ) :
    IsPairTable p p' q ↔
      (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧ q true true + q false true = p') ∧
        max 0 (p + p' - 1) ≤ q true true ∧ q true true ≤ min p p' := by
  refine ⟨fun hq ↦ ⟨hq.2, bounds_of_isPairTable hq⟩, ?_⟩
  rintro ⟨⟨hs, h1, h2⟩, hb⟩
  rw [show p + p' - 1 = p + p' - (p + (1 - p)) by ring] at hb
  obtain ⟨y, z, w, hx, hy, hz, hw, e₁, e₂, e₃, e₄⟩ :=
    (MetaMathlibExt.two_by_two_cell_bounds.2 (r₁ := p) (r₂ := 1 - p) (c₁ := p') (c₂ := 1 - p')
      (x := q true true) (by ring)).mpr hb
  simp only [Fintype.sum_bool] at hs
  refine (isPairTable_iff_isCoupling p p' q).mpr ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · cases a <;> cases b <;> linarith
  · cases a <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · cases b <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] <;> linarith

-- The clauses of `covariance_matched_joint_tables` for one pair: for every `t`, exactly one table
-- with the prescribed sums has `q₁₁ = t`; such a table is a pair table exactly when `q₁₁` lies in
-- `[max 0 (p + p' - 1), min p p']`; Lemmas 1–3; and the closest covariance.
theorem clamped_pair_tables (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t : ℝ, ∃! q : Bool → Bool → ℝ,
      (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧ q true true + q false true = p') ∧
        q true true = t) ∧
    (∀ q, IsPairTable p p' q ↔
      (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧ q true true + q false true = p') ∧
        max 0 (p + p' - 1) ≤ q true true ∧ q true true ≤ min p p') ∧
    IsPairTable p p' (clampedTable p p' c) ∧
      (clampedTable p p' c true true < c + p * p' →
        ∀ q, IsPairTable p p' q → q true true ≤ clampedTable p p' c true true) ∧
      (c + p * p' < clampedTable p p' c true true →
        ∀ q, IsPairTable p p' q → clampedTable p p' c true true ≤ q true true) ∧
      (∀ q, IsPairTable p p' q →
        |clampedTable p p' c true true - p * p' - c| ≤ |q true true - p * p' - c|) ∧
      ((∃ q, IsPairTable p p' q ∧ q true true - p * p' = c) →
        clampedTable p p' c true true - p * p' = c) := by
  have hq := clampedTable_true_true (p := p) (p' := p') (c := c)
  obtain ⟨hL, hU⟩ := bounds_clampedTable (c := c) hp hp'
  have hLU := hL.trans hU
  set L := max 0 (p + p' - 1)
  set U := min p p'
  set t := c + p * p'
  -- The clamp is the projection of the target `t` onto the interval `[L, U]`.
  have hupper : U ≤ t → clampedTable p p' c true true = U := fun h ↦ by
    rw [hq, min_eq_left h, max_eq_right hLU]
  have hlower : t ≤ L → clampedTable p p' c true true = L := fun h ↦ by
    rw [hq, min_eq_right (h.trans hLU), max_eq_left h]
  have hinside : L ≤ t → t ≤ U → clampedTable p p' c true true = t := fun h₁ h₂ ↦ by
    rw [hq, min_eq_right h₂, max_eq_right h₁]
  have hclosest : ∀ q, IsPairTable p p' q →
      |clampedTable p p' c true true - p * p' - c| ≤ |q true true - p * p' - c| := by
    intro q hq'
    obtain ⟨hq₁, hq₂⟩ := bounds_of_isPairTable hq'
    have e₁ : clampedTable p p' c true true - p * p' - c = clampedTable p p' c true true - t := by
      ring
    have e₂ : q true true - p * p' - c = q true true - t := by ring
    rw [e₁, e₂]
    rcases le_total t L with h | h
    · rw [hlower h, abs_of_nonneg (by linarith)]
      exact (by linarith : L - t ≤ q true true - t).trans (le_abs_self _)
    · rcases le_total U t with h' | h'
      · rw [hupper h', abs_of_nonpos (by linarith)]
        exact (by linarith : -(U - t) ≤ -(q true true - t)).trans (neg_le_abs _)
      · rw [hinside h h', sub_self, abs_zero]
        exact abs_nonneg _
  refine ⟨fun t ↦ existsUnique_of_sums t, isPairTable_iff,
    isPairTable_clampedTable hp hp', fun hlt q hq' ↦ ?_, fun hgt q hq' ↦ ?_, hclosest, ?_⟩
  · have hUt : U ≤ t := by
      by_contra h
      rcases le_total L t with h₁ | h₁
      · rw [hinside h₁ (not_le.mp h).le] at hlt
        exact lt_irrefl _ hlt
      · rw [hlower h₁] at hlt
        exact absurd (hlt.trans_le h₁) (lt_irrefl _)
    rw [hupper hUt]
    exact (bounds_of_isPairTable hq').2
  · have htL : t ≤ L := by
      by_contra h
      rcases le_total U t with h₁ | h₁
      · rw [hupper h₁] at hgt
        exact absurd (hgt.trans_le h₁) (lt_irrefl _)
      · rw [hinside (not_le.mp h).le h₁] at hgt
        exact lt_irrefl _ hgt
    rw [hlower htL]
    exact (bounds_of_isPairTable hq').1
  · rintro ⟨q, hq', hcq⟩
    have := hclosest q hq'
    rw [show q true true - p * p' - c = 0 by linarith, abs_zero, abs_nonpos_iff] at this
    linarith

end Tables

section Network

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : DependenceForest ι} {p : ι → ℝ}
  {c : ι → ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
-- The laws of the properties and the tables of the network.
private theorem network_hypotheses (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i (b : Bool), 0 ≤ (if b then p i else 1 - p i)) ∧
    (∀ i, ∑ b : Bool, (if b then p i else 1 - p i) = 1) ∧
    (∀ i j : ι, ∀ a b, 0 ≤ clampedTable (p j) (p i) (c j i) a b) ∧
    (∀ i j : ι, ∀ a : Bool,
      ∑ b, clampedTable (p j) (p i) (c j i) a b = if a then p j else 1 - p j) ∧
    (∀ i j : ι, ∀ b : Bool,
      ∑ a, clampedTable (p j) (p i) (c j i) a b = if b then p i else 1 - p i) := by
  refine ⟨fun i b ↦ ?_, fun i ↦ ?_, fun i j a b ↦ ((isPairTable_clampedTable (hp j) (hp i)).1 a
    b).1, fun i j a ↦ ?_, fun i j b ↦ ?_⟩
  · cases b <;> simp <;> linarith [(hp i).1, (hp i).2]
  · simp
  · cases a <;> simp only [Fintype.sum_bool, clampedTable_true_false, clampedTable_false_true,
      clampedTable_false_false, Bool.false_eq_true, ↓reduceIte] <;> ring
  · cases b <;> simp only [Fintype.sum_bool, clampedTable_true_false, clampedTable_false_true,
      clampedTable_false_false, Bool.false_eq_true, ↓reduceIte] <;> ring

-- For a tree with root `r`, the joint law is `P(x_r) ∏_{(j, i)} q_{x_j x_i} / P(x_j)`.
private theorem jointLaw_eq_root {r : ι} (hr : τ.parent r = none)
    (hroot : ∀ i, τ.parent i = none → i = r) (x : ι → Bool) :
    jointLaw τ p c x = (if x r then p r else 1 - p r) *
      ∏ e ∈ univ.filter (fun e : ι × ι ↦ τ.parent e.2 = some e.1),
        clampedTable (p e.1) (p e.2) (c e.1 e.2) (x e.1) (x e.2) /
          (if x e.1 then p e.1 else 1 - p e.1) := by
  rw [jointLaw, DependenceForest.tableLaw, ← mul_prod_erase univ _ (mem_univ r)]
  simp only [hr]
  congr 1
  symm
  refine prod_nbij' (fun e ↦ e.2) (fun i ↦ ((τ.parent i).getD i, i)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have he' : τ.parent e.2 = some e.1 := (mem_filter.mp he).2
    refine mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩
    rw [h, hr] at he'
    simp at he'
  · intro i hi
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp fun h ↦ (ne_of_mem_erase hi) (hroot i h)
    simp [hj]
  · intro e he
    have he' : τ.parent e.2 = some e.1 := (mem_filter.mp he).2
    simp [he']
  · intro i _
    rfl
  · intro e he
    have he' : τ.parent e.2 = some e.1 := (mem_filter.mp he).2
    simp [he']

end Network

/-- **Covariance-matched joint tables on a fingerprint tree network.** Let molecular properties
take values in `Bool`, with `true` for `1`. For marginals `p, p' ∈ [0, 1]` and a target
covariance `c ∈ ℝ`, let `q = clampedTable p p' c`, whose entries are
`q₁₁ = max (max 0 (p + p' - 1)) (min (min p p') (c + p * p'))`, `q₁₀ = p - q₁₁`, `q₀₁ = p' - q₁₁`
and `q₀₀ = 1 - (q₁₁ + q₁₀ + q₀₁)`, and call a table `q'` valid when it is a pair table with
marginals `p` and `p'` (`IsPairTable p p' q'`: its entries lie in `[0, 1]` and sum to `1`,
`q'₁₁ + q'₁₀ = p` and `q'₁₁ + q'₀₁ = p'`). Then:
* for every real `t` there is exactly one table `q'` whose entries sum to `1` with
  `q'₁₁ + q'₁₀ = p`, `q'₁₁ + q'₀₁ = p'` and `q'₁₁ = t`, and a table whose entries sum to `1` with
  these two marginal sums is valid exactly when `max 0 (p + p' - 1) ≤ q'₁₁ ≤ min p p'`;
* `q` is valid (Lemma 1);
* if `q₁₁ < c + p * p'`, every valid `q'` has `q'₁₁ ≤ q₁₁` (Lemma 2), and if `q₁₁ > c + p * p'`,
  every valid `q'` has `q₁₁ ≤ q'₁₁` (Lemma 3);
* the covariance `q₁₁ - p * p'` of `q` is at least as close to `c` as that of every valid `q'`,
  `|q₁₁ - p * p' - c| ≤ |q'₁₁ - p * p' - c|`, and it equals `c` when the covariance
  `q'₁₁ - p * p'` of some valid `q'` does.

Let `τ` be a dependence tree on a finite type `ι` of properties with root `r`, the only variable
without a parent: its edges `(j, i)`, with `j` the parent of `i`, form a tree on `ι` oriented away
from `r`. Let `p i ∈ [0, 1]` for every `i`, let `c : ι → ι → ℝ`, and let `P = jointLaw τ p c`, the
joint law of the network with the clamped tables `clampedTable (p j) (p i) (c j i)` of its edges.
Write `P(X_i = b)` for the sum of `P x` over the `x : ι → Bool` with `x i = b`, and
`P(X_j = a, X_i = b)` for its sum over those with `x j = a` and `x i = b`. Then `P x ≥ 0` for
every `x`; `∑_x P x = 1`; `P(X_i = b)` is `p i` for `b = true` and `1 - p i` for `b = false`;
`P(X_j = a, X_i = b) = clampedTable (p j) (p i) (c j i) a b` for every edge `(j, i)`; and for
every `x`, `P x = P(X_r = x r) ∏_{(j, i)} P(X_j = x j, X_i = x i) / P(X_j = x j)`, the product
over the edges, a quotient by `0` being `0`.

Source: M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite
identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3: the
joint law of the tree, Eq. (3); the clamped table, Eqs. (4)–(6); Lemmas 1–3; and the remark after
Eq. (6) that a covariance other than the target is chosen as large or as small as possible. -/
theorem covariance_matched_joint_tables :
    (∀ p p' c : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → p' ∈ Set.Icc (0 : ℝ) 1 →
      (∀ t : ℝ, ∃! q : Bool → Bool → ℝ,
        (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧
          q true true + q false true = p') ∧ q true true = t) ∧
      (∀ q, IsPairTable p p' q ↔
        (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = p ∧
          q true true + q false true = p') ∧
          max 0 (p + p' - 1) ≤ q true true ∧ q true true ≤ min p p') ∧
      IsPairTable p p' (clampedTable p p' c) ∧
      (clampedTable p p' c true true < c + p * p' →
        ∀ q, IsPairTable p p' q → q true true ≤ clampedTable p p' c true true) ∧
      (c + p * p' < clampedTable p p' c true true →
        ∀ q, IsPairTable p p' q → clampedTable p p' c true true ≤ q true true) ∧
      (∀ q, IsPairTable p p' q →
        |clampedTable p p' c true true - p * p' - c| ≤ |q true true - p * p' - c|) ∧
      ((∃ q, IsPairTable p p' q ∧ q true true - p * p' = c) →
        clampedTable p p' c true true - p * p' = c)) ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (τ : DependenceForest ι) (r : ι),
      τ.parent r = none → (∀ i, τ.parent i = none → i = r) →
      ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → ∀ c : ι → ι → ℝ,
        (∀ x, 0 ≤ jointLaw τ p c x) ∧ ∑ x, jointLaw τ p c x = 1 ∧
        (∀ i b, ∑ x with x i = b, jointLaw τ p c x = if b then p i else 1 - p i) ∧
        (∀ i j, τ.parent i = some j → ∀ a b,
          ∑ x with x j = a ∧ x i = b, jointLaw τ p c x = clampedTable (p j) (p i) (c j i) a b) ∧
        ∀ x, jointLaw τ p c x = (∑ y with y r = x r, jointLaw τ p c y) *
          ∏ e ∈ univ.filter (fun e : ι × ι ↦ τ.parent e.2 = some e.1),
            (∑ y with y e.1 = x e.1 ∧ y e.2 = x e.2, jointLaw τ p c y) /
              ∑ y with y e.1 = x e.1, jointLaw τ p c y := by
  refine ⟨fun p p' c hp hp' ↦ clamped_pair_tables hp hp', ?_⟩
  intro ι _ _ τ r hr hroot p hp c
  obtain ⟨hμ0, hμ1, hq0, hql, hqr⟩ := network_hypotheses (c := c) hp
  have hsingle : ∀ i b, ∑ x with x i = b, jointLaw τ p c x = if b then p i else 1 - p i := by
    intro i b
    have h : ∑ x, (if x i = b then 1 else 0) * jointLaw τ p c x =
        ∑ a : Bool, (if a = b then 1 else 0) * (if a then p i else 1 - p i) :=
      DependenceForest.sum_mul_tableLaw (τ := τ) hμ1 (fun i j _ ↦ hq0 i j) (fun i j _ ↦ hql i j)
        (fun i j _ ↦ hqr i j) i fun a ↦ if a = b then 1 else 0
    rw [sum_filter]
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h]
    cases b <;> simp
  have hpair : ∀ i j, τ.parent i = some j → ∀ a b,
      ∑ x with x j = a ∧ x i = b, jointLaw τ p c x = clampedTable (p j) (p i) (c j i) a b := by
    intro i j hij a b
    have h : ∑ x, (if x j = a ∧ x i = b then 1 else 0) * jointLaw τ p c x =
        ∑ a' : Bool, ∑ b' : Bool,
          (if a' = a ∧ b' = b then 1 else 0) * clampedTable (p j) (p i) (c j i) a' b' :=
      DependenceForest.sum_mul_tableLaw_of_parent (τ := τ) hμ1 (fun i j _ ↦ hq0 i j)
        (fun i j _ ↦ hql i j) (fun i j _ ↦ hqr i j) hij fun a' b' ↦ if a' = a ∧ b' = b then 1 else 0
    rw [sum_filter]
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h]
    cases a <;> cases b <;> simp
  refine ⟨fun x ↦ DependenceForest.tableLaw_nonneg hμ0 (fun i j _ ↦ hq0 i j) x,
    DependenceForest.sum_tableLaw hμ1 (fun i j _ ↦ hq0 i j) (fun i j _ ↦ hql i j)
      (fun i j _ ↦ hqr i j), hsingle, hpair, fun x ↦ ?_⟩
  rw [jointLaw_eq_root hr hroot x, hsingle r (x r)]
  congr 1
  refine prod_congr rfl fun e he ↦ ?_
  have he' : τ.parent e.2 = some e.1 := (mem_filter.mp he).2
  rw [hpair e.2 e.1 he' (x e.1) (x e.2), hsingle e.1 (x e.1)]

end Domains.Biology.ComputationalBiology.FingerprintTreeNetwork
