/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.KakutaniFixedPoint
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Rental harmony

Su's rental harmony theorem (F. E. Su, *Rental harmony: Sperner's lemma in fair division*,
Amer. Math. Monthly 106 (1999), §§6–7). Housemates `i : ι` share a house with rooms `j : ι`,
as many rooms as housemates, and the total rent is normalized to `1`, so a price vector is a
point `p` of the standard price simplex `priceSimplex ι`. At every price vector each housemate `i`
names a nonempty set `D i p` of rooms that are best for them (ties allowed). Assume

* each set `{p ∈ Δ | j ∈ D i p}` is closed (closed best-room sets), and
* *miserly tenants*: when some room is free, every room a tenant finds best is free.

Then there are prices `p ∈ Δ` and a permutation `σ` assigning to each housemate `i` a room `σ i`
that is best for `i` at `p`, so no housemate envies another.

## Proof

Su's proof triangulates the simplex and applies Sperner's lemma to the owner labeling. Here the
same combinatorics enters through Kakutani's fixed-point theorem
(`MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self`), which this library derives
from Brouwer's theorem and so from the Sperner-based KKM lemma. The state is a pair `(p, M)` of
a price vector and a row-stochastic matrix (row `i` is housemate `i`'s mixed choice of room).
The correspondence sends `(p, M)` to all pairs `(q, N)` where each row `N i` is supported on
`D i p` and `q` is supported on the rooms of maximal total demand `∑ i, M i j`. Its graph is
closed because the constraints are finitely many closed conditions.

At a fixed point, if some room were free then, by miserliness, every room with positive price
would have zero demand while still maximizing demand; since the total demand is the number of
housemates, this is impossible. So all prices are positive, every room maximizes demand, all
column sums equal `1`, and `M` is doubly stochastic with support inside the best-room sets.
Birkhoff's theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`) then gives a permutation
inside the support of `M`.

## Main results

* `exists_prices_perm_mem_demand`: rental harmony over any nonempty finite type of rooms, such as
  `Fin n` with `0 < n`.
* `priceSimplex`: the price simplex, the range of the weights of `Convexity.StdSimplex ℝ ι`.
* `exists_perm_pos_of_doublyStochastic`: a doubly stochastic matrix has a permutation in its
  support.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  no. 10, 930–942, §§6–7.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.RentalHarmony

open Finset

variable {ι : Type*} [Fintype ι]

/-- The price simplex: the range of the canonical weight map of Mathlib's standard simplex
`Convexity.StdSimplex ℝ ι` into `ι → ℝ`, i.e. the price vectors with nonnegative entries summing
to the total rent `1` (`mem_priceSimplex`). -/
abbrev priceSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ ι => (t.weights : ι → ℝ))

theorem mem_priceSimplex {p : ι → ℝ} :
    p ∈ priceSimplex ι ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := by
  rw [priceSimplex, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

theorem single_mem_priceSimplex [DecidableEq ι] (j : ι) :
    (Pi.single j 1 : ι → ℝ) ∈ priceSimplex ι :=
  ⟨.single j, by simp [Finsupp.single_eq_pi_single]⟩

/-- Convexity: the price simplex is the range of the weight map, an affine map of convex spaces. -/
theorem convex_priceSimplex : Convex ℝ (priceSimplex ι) :=
  Convexity.ConvexSpace.AffineMap.convex_range
    ⟨fun t : Convexity.StdSimplex ℝ ι => (t.weights : ι → ℝ),
      (Convexity.IsAffineMap.linearMap (Finsupp.lcoeFun (R := ℝ))).comp
        (Convexity.StdSimplex.isAffineMap_weights ℝ ι)⟩

/-- Compactness: the continuous image of the compact space `Convexity.StdSimplex ℝ ι`. -/
theorem isCompact_priceSimplex : IsCompact (priceSimplex ι) :=
  isCompact_range (by fun_prop)

/-- A real square matrix with nonnegative entries whose rows and columns all sum to `1` has a
permutation `σ` with every entry `M i (σ i)` positive. This is the support form of Birkhoff's
theorem. -/
theorem exists_perm_pos_of_doublyStochastic (M : ι → ι → ℝ) (hnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1) :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i) := by
  classical
  have hds : Matrix.of M ∈ doublyStochastic ℝ ι :=
    (mem_doublyStochastic_iff_sum).2 ⟨hnn, hrow, hcol⟩
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra h
    push Not at h
    have : ∑ σ, w σ ≤ 0 := Finset.sum_nonpos fun σ _ => h σ
    linarith
  refine ⟨σ, fun i => ?_⟩
  have hentry : M i (σ i) =
      ∑ τ : Equiv.Perm ι, w τ * (if σ i ∈ τ.toPEquiv i then (1 : ℝ) else 0) := by
    have := congrArg (fun A : Matrix ι ι ℝ => A i (σ i)) hwM
    simp only [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, smul_eq_mul,
      Matrix.of_apply] at this
    exact this.symm
  rw [hentry]
  have hterm : ∀ τ ∈ (univ : Finset (Equiv.Perm ι)),
      0 ≤ w τ * (if σ i ∈ τ.toPEquiv i then (1 : ℝ) else 0) := by
    intro τ _
    split_ifs
    · simpa using hw0 τ
    · simp
  have hle := Finset.single_le_sum hterm (Finset.mem_univ σ)
  have hσσ : (w σ * (if σ i ∈ σ.toPEquiv i then (1 : ℝ) else 0)) = w σ := by
    simp [Equiv.toPEquiv_apply]
  linarith

/-- **Rental harmony** (Su 1999, §§6–7). Rooms and housemates are indexed by the same nonempty
finite type `ι`; prices range over the standard simplex (nonnegative, summing to the total rent
`1`). `D i p` is the set of rooms housemate `i` finds best at prices `p`. If these sets are
nonempty, each `{p ∈ Δ | j ∈ D i p}` is closed, and housemates are miserly (when some room is
free, only free rooms are best), then at some prices there is a permutation `σ` giving every
housemate `i` a best room `σ i`. -/
theorem exists_prices_perm_mem_demand [Nonempty ι] (D : ι → (ι → ℝ) → Set ι)
    (hne : ∀ i, ∀ p ∈ priceSimplex ι, (D i p).Nonempty)
    (hclosed : ∀ i j, IsClosed {p | p ∈ priceSimplex ι ∧ j ∈ D i p})
    (hmiserly : ∀ i, ∀ p ∈ priceSimplex ι, ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ priceSimplex ι, ∃ σ : Equiv.Perm ι, ∀ i, σ i ∈ D i p := by
  classical
  -- The joint state: a price vector and a row-stochastic matrix.
  set Δ : Set (ι → ℝ) := priceSimplex ι with hΔ
  set K : Set ((ι → ℝ) × (ι → ι → ℝ)) := Δ ×ˢ Set.univ.pi (fun _ : ι => Δ) with hK
  have hKc : IsCompact K :=
    isCompact_priceSimplex.prod (isCompact_univ_pi fun _ => isCompact_priceSimplex)
  have hKcv : Convex ℝ K :=
    convex_priceSimplex.prod (convex_pi fun _ _ => convex_priceSimplex)
  have hsingle : ∀ j : ι, (Pi.single j 1 : ι → ℝ) ∈ Δ := fun j => single_mem_priceSimplex j
  have hKne : K.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨(Pi.single j 1, fun _ => Pi.single j 1), hsingle j, fun _ _ => hsingle j⟩
  have hsingle_pos : ∀ j k : ι, 0 < (Pi.single j 1 : ι → ℝ) k → k = j := by
    intro j k hk
    by_contra h
    simp [h] at hk
  -- Best responses: prices on the most demanded rooms, tenants on their best rooms.
  let Φ : (ι → ℝ) × (ι → ι → ℝ) → Set ((ι → ℝ) × (ι → ι → ℝ)) := fun x =>
    {y | y ∈ K ∧ (∀ j, 0 < y.1 j → ∀ k, ∑ i, x.2 i k ≤ ∑ i, x.2 i j) ∧
      ∀ i j, 0 < y.2 i j → j ∈ D i x.1}
  have hΦne : ∀ x ∈ K, (Φ x).Nonempty := by
    intro x hx
    obtain ⟨jmax, -, hjmax⟩ :=
      Finset.exists_max_image univ (fun j => ∑ i, x.2 i j) univ_nonempty
    have hd : ∀ i, ∃ j, j ∈ D i x.1 := fun i => hne i x.1 hx.1
    choose d hd using hd
    refine ⟨(Pi.single jmax 1, fun i => Pi.single (d i) 1), ⟨hsingle jmax, fun i _ => hsingle _⟩,
      ?_, ?_⟩
    · intro j hj k
      rw [hsingle_pos _ _ hj]
      exact hjmax k (mem_univ k)
    · intro i j hj
      rw [hsingle_pos _ _ hj]
      exact hd i
  have hpos_comb : ∀ {a b u v : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a * u + b * v → 0 < u ∨ 0 < v := by
    intro a b u v ha hb h
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos ha hc.1
    have := mul_nonpos_of_nonneg_of_nonpos hb hc.2
    linarith
  have hΦcv : ∀ x ∈ K, Convex ℝ (Φ x) := by
    intro x _ y hy z hz a b ha hb hab
    refine ⟨hKcv hy.1 hz.1 ha hb hab, ?_, ?_⟩
    · intro j hj
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      rcases hpos_comb ha hb hj with h | h
      · exact hy.2.1 j h
      · exact hz.2.1 j h
    · intro i j hj
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      rcases hpos_comb ha hb hj with h | h
      · exact hy.2.2 i j h
      · exact hz.2.2 i j h
  have hΦK : ∀ x ∈ K, Φ x ⊆ K := fun _ _ _ hy => hy.1
  -- The graph is a finite intersection of closed sets.
  have hgraph : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
      q.1 ∈ K ∧ q.2 ∈ Φ q.1} := by
    have hKcl : IsClosed K := hKc.isClosed
    have h1 : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) | q.1 ∈ K} :=
      hKcl.preimage continuous_fst
    have h2 : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) | q.2 ∈ K} :=
      hKcl.preimage continuous_snd
    have h3 : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
        ∀ j k, q.2.1 j ≤ 0 ∨ ∑ i, q.1.2 i k ≤ ∑ i, q.1.2 i j} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
      have hA : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
          q.2.1 j ≤ 0} := isClosed_le (by fun_prop) continuous_const
      have hB : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
          ∑ i, q.1.2 i k ≤ ∑ i, q.1.2 i j} := isClosed_le (by fun_prop) (by fun_prop)
      exact hA.union hB
    have h4 : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
        ∀ i j, q.2.2 i j ≤ 0 ∨ (q.1.1 ∈ Δ ∧ j ∈ D i q.1.1)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      have hA : IsClosed {q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) |
          q.2.2 i j ≤ 0} := isClosed_le (by fun_prop) continuous_const
      have hB : IsClosed ((fun q : ((ι → ℝ) × (ι → ι → ℝ)) × ((ι → ℝ) × (ι → ι → ℝ)) => q.1.1) ⁻¹'
          {p | p ∈ Δ ∧ j ∈ D i p}) := (hclosed i j).preimage (by fun_prop)
      exact hA.union hB
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hq1, hq2, hp, hM⟩
      refine ⟨hq1, hq2, fun j k => ?_, fun i j => ?_⟩
      · rcases le_or_gt (q.2.1 j) 0 with h | h
        · exact Or.inl h
        · exact Or.inr (hp j h k)
      · rcases le_or_gt (q.2.2 i j) 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hq1.1, hM i j h⟩
    · rintro ⟨hq1, hq2, hp, hM⟩
      refine ⟨hq1, hq2, fun j hj k => ?_, fun i j hj => ?_⟩
      · exact (hp j k).resolve_left (not_le.2 hj)
      · exact ((hM i j).resolve_left (not_le.2 hj)).2
  -- Kakutani.
  obtain ⟨⟨p, M⟩, hxK, -, hp, hM⟩ :=
    MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self hKc hKcv hKne hΦne hΦcv hΦK
      hgraph
  simp only at hp hM
  have hpΔ : p ∈ Δ := hxK.1
  have hMΔ : ∀ i, M i ∈ Δ := fun i => hxK.2 i (Set.mem_univ i)
  have hp' := mem_priceSimplex.1 hpΔ
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j => (mem_priceSimplex.1 (hMΔ i)).1 j
  have hMrow : ∀ i, ∑ j, M i j = 1 := fun i => (mem_priceSimplex.1 (hMΔ i)).2
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have htotal : ∑ j, ∑ i, M i j = Fintype.card ι := by
    rw [Finset.sum_comm]
    simp [hMrow]
  -- Every price is positive.
  have hp_pos : ∀ j, 0 < p j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₀, hj₀⟩ := hcon
    have hj₀0 : p j₀ = 0 := le_antisymm hj₀ (hp'.1 j₀)
    obtain ⟨k, hk⟩ : ∃ k, 0 < p k := by
      by_contra h
      push Not at h
      have : ∑ k, p k ≤ 0 := Finset.sum_nonpos fun k _ => h k
      linarith [hp'.2]
    have hck : ∑ i, M i k ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_contra hpos
      push Not at hpos
      have := hmiserly i p hpΔ j₀ hj₀0 k (hM i k hpos)
      linarith
    have : ∑ j, ∑ i, M i j ≤ 0 :=
      Finset.sum_nonpos fun j _ => (hp k hk j).trans hck
    linarith
  -- Hence every room has total demand `1`.
  have hcol : ∀ j, ∑ i, M i j = 1 := by
    intro j
    have heq : ∀ l, ∑ i, M i l = ∑ i, M i j := fun l =>
      le_antisymm (hp j (hp_pos j) l) (hp l (hp_pos l) j)
    have : ∑ l, ∑ i, M i l = Fintype.card ι * ∑ i, M i j := by
      simp [heq]
    rw [htotal] at this
    have hne0 : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
    field_simp at this
    linarith
  -- Birkhoff gives a permutation inside the support.
  obtain ⟨σ, hσ⟩ := exists_perm_pos_of_doublyStochastic M hMnn hMrow hcol
  exact ⟨p, hpΔ, σ, fun i => hM i (σ i) (hσ i)⟩

end MathlibExt.GameTheory.FairDivision.RentalHarmony
