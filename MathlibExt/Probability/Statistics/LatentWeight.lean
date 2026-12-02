/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Latent weights of model classes and the exchangeable weight

Let `Ω` be a finite set and `𝒬` a class of probability distributions on `Ω`, the models. The
*latent weight* of `𝒬` in a distribution `P` is
`λ_𝒬(P) = sup {λ ∈ [0, 1] : λ * Q ω ≤ P ω for every ω, for some Q ∈ 𝒬}`:
the largest fraction of `P` that a model from `𝒬` explains when the rest is arbitrary
contamination. For the exchangeable distributions `ℰ` on the words `ι → 𝒳` it has a closed form,
a sum of minima of `P` over the orbits of the words under the permutations of the coordinates,
from which the behaviour under mixtures, marginals and lumping of letters follows.

Distributions are elements of Mathlib's `Convexity.StdSimplex ℝ Ω`, the finitely supported
probability weights on `Ω`, with weights `P.weights ω`; for finite `Ω` these are all the
probability distributions. A model class is a set of them, and "closed" refers to the topology
of `StdSimplex ℝ Ω`, which for finite `Ω` is induced by the embedding in `Ω → ℝ`.

## Main definitions

* `latentWeight 𝒬 P`: the latent weight `λ_𝒬(P)`, as `sSup` of the feasible weights.
* `exchangeableDistributions ι 𝒳`: the class `ℰ` of distributions on `ι → 𝒳` invariant under
  the permutations of the coordinates.
* `coordOrbit x`: the orbit `[x]` of a word under the permutations of the coordinates, as a
  `Finset`; `coe_coordOrbit` identifies it with Mathlib's `MulAction.orbit` for the action of
  `(Equiv.Perm ι)ᵈᵐᵃ` by precomposition.

## Main results

* `latentWeight_eq_sSup_mixture`: `λ_𝒬(P)` is the supremum of the `λ ∈ [0, 1]` with
  `P = λ Q + (1 - λ) R` for some `Q ∈ 𝒬` and some distribution `R`.
* `latentWeight_of_isClosed`: for a nonempty closed class, `λ_𝒬(P) = 1` exactly when `P ∈ 𝒬`,
  and `λ_𝒬(P) = max_{Q ∈ 𝒬} min_{ω : Q ω > 0} P ω / Q ω`, attained.
* `latentWeight_exchangeableDistributions`: `λ_ℰ(P) = ∑_x min_{y ∈ [x]} P y
  = ∑_z |z| · min_{x ∈ z} P x`, and for `λ_ℰ(P) > 0` the unique exchangeable component.
* `latentWeight_exchangeable_of_mixture`, `latentWeight_exchangeable_le_marginal`,
  `latentWeight_exchangeable_le_map_comp`: mixtures with a component of weight `0`, marginals
  (and the extendability of the component when the weights agree), and lumping of letters.

## Implementation notes

Pearson and Lladser take the supremum over all real `λ`; negative `λ` are feasible as soon as
`𝒬` is nonempty and no `λ > 1` is, so the two suprema agree for nonempty `𝒬`. For an empty class
the feasible set here is empty and the value is the convention `sSup ∅ = 0`.

Their proof of the attainment in Theorem 2.3 argues that `Q ↦ min_ω P ω / Q ω` is continuous on
`𝒬`; it is only upper semicontinuous (for `P = (1, 0)` and `Q_n = (1 - 1/n, 1/n) → (1, 0)` the
minima are `0`, while the minimum at the limit is `1`). The proof here uses instead that the set
of feasible pairs `(λ, Q)` is closed in the compact space `[0, 1] × StdSimplex ℝ Ω`, so the set
of feasible `λ` is compact and contains its supremum.

Section 3 of the source assumes `d = |ι| > 1` and `|𝒳| > 1`; the results here hold for all finite
`ι` and `𝒳`.

## References

* A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020):
  Section 2 (latent weights) and Section 3 (exchangeable weights). -/

@[expose] public section

open Finset Convexity

namespace MathlibExt.Probability.Statistics.LatentWeight

/-! ### Minima over finite sets -/

section FinsetInf

variable {α : Type*} {s : Finset α} {f : α → ℝ}

theorem finsetInf_le {y : α} (hy : y ∈ s) : ⨅ z : s, f z ≤ f y :=
  ciInf_le (f := fun z : s => f z) (Set.finite_range _).bddBelow (⟨y, hy⟩ : s)

theorem le_finsetInf (hs : s.Nonempty) {a : ℝ} (h : ∀ y ∈ s, a ≤ f y) : a ≤ ⨅ z : s, f z := by
  have := hs.to_subtype
  exact le_ciInf fun z => h z z.2

theorem exists_eq_finsetInf (hs : s.Nonempty) : ∃ y ∈ s, f y = ⨅ z : s, f z := by
  have := hs.to_subtype
  obtain ⟨⟨y, hy⟩, h⟩ := exists_eq_ciInf_of_finite (f := fun z : s => f z)
  exact ⟨y, hy, h⟩

theorem finsetInf_singleton (a : α) : ⨅ z : ({a} : Finset α), f z = f a :=
  le_antisymm (finsetInf_le (mem_singleton_self a))
    (le_finsetInf (singleton_nonempty a) fun y hy => by rw [mem_singleton.1 hy])

theorem finsetInf_eq_inf' (hs : s.Nonempty) : ⨅ z : s, f z = s.inf' hs f := by
  apply le_antisymm
  · obtain ⟨y, hy, h⟩ := Finset.exists_mem_eq_inf' hs f
    rw [h]
    exact finsetInf_le hy
  · exact le_finsetInf hs fun y hy => Finset.inf'_le f hy

end FinsetInf

/-! ### Distributions on a finite set -/

section StdSimplex

variable {Ω : Type*}

-- A distribution gives positive weight to some point.
theorem exists_pos_weights (Q : StdSimplex ℝ Ω) : ∃ ω, 0 < Q.weights ω := by
  obtain ⟨ω, hω⟩ := Q.support_weights_nonempty
  exact ⟨ω, lt_of_le_of_ne (Q.weights_nonneg ω) (Ne.symm (Finsupp.mem_support_iff.1 hω))⟩

theorem nonempty_pos_weights (Q : StdSimplex ℝ Ω) : Nonempty {ω // 0 < Q.weights ω} :=
  let ⟨ω, hω⟩ := exists_pos_weights Q
  ⟨⟨ω, hω⟩⟩

-- The distribution on a finite type with weight function `f`.
noncomputable def ofFun [Fintype Ω] (f : Ω → ℝ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∑ ω, f ω = 1) :
    StdSimplex ℝ Ω where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg ω := by simpa using h0 ω
  total := by simpa [Finsupp.sum_fintype] using h1

@[simp]
theorem weights_ofFun [Fintype Ω] (f : Ω → ℝ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∑ ω, f ω = 1) (ω : Ω) :
    (ofFun f h0 h1).weights ω = f ω := by
  simp [ofFun]

-- Two distributions with `Q ≤ P` pointwise are equal.
theorem eq_of_forall_le [Finite Ω] {P Q : StdSimplex ℝ Ω}
    (h : ∀ ω, Q.weights ω ≤ P.weights ω) : Q = P := by
  have := Fintype.ofFinite Ω
  have heq := (Finset.sum_eq_sum_iff_of_le fun ω (_ : ω ∈ univ) => h ω).1
    (by rw [Q.total_of_fintype, P.total_of_fintype])
  ext ω
  exact heq ω (mem_univ ω)

-- The weights of a pushforward `P.map g` are the sums of the weights over the fibres of `g`.
theorem weights_map_apply [Fintype Ω] {β : Type*} [DecidableEq β] (g : Ω → β)
    (P : StdSimplex ℝ Ω) (y : β) :
    (P.map g).weights y = ∑ x ∈ univ.filter (fun x => g x = y), P.weights x := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : g x = y
  · simp [hx]
  · simp [hx]

-- Domination `t • Q ≤ P` passes to pushforwards.
theorem mul_weights_map_le [Finite Ω] {β : Type*} (g : Ω → β) {P Q : StdSimplex ℝ Ω} {t : ℝ}
    (h : ∀ x, t * Q.weights x ≤ P.weights x) (y : β) :
    t * (Q.map g).weights y ≤ (P.map g).weights y := by
  classical
  have := Fintype.ofFinite Ω
  rw [weights_map_apply, weights_map_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => h x

end StdSimplex

/-! ### Latent weight of a model class -/

section LatentWeight

variable {Ω : Type*}

/-- **Latent weight of a model class.** For a set `𝒬` of probability distributions on a type `Ω`
(the model class; elements of `StdSimplex ℝ Ω`, the finitely supported distributions, which are
all the distributions when `Ω` is finite) and a distribution `P` on `Ω`, the latent weight of `𝒬`
in `P` is `λ_𝒬(P) = sup {λ ∈ [0, 1] : λ * Q ω ≤ P ω for every ω ∈ Ω, for some Q ∈ 𝒬}`. The set
is bounded above by `1`; when it is empty, as for `𝒬 = ∅`, the value is `sSup ∅ = 0`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Definition 2.1. -/
noncomputable def latentWeight (𝒬 : Set (StdSimplex ℝ Ω)) (P : StdSimplex ℝ Ω) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∀ ω, t * Q.weights ω ≤ P.weights ω}

variable {𝒬 : Set (StdSimplex ℝ Ω)} {P : StdSimplex ℝ Ω}

theorem latentWeight_nonneg : 0 ≤ latentWeight 𝒬 P :=
  Real.sSup_nonneg fun _ ht => ht.1.1

theorem latentWeight_le_one : latentWeight 𝒬 P ≤ 1 :=
  Real.sSup_le (fun _ ht => ht.1.2) zero_le_one

theorem le_latentWeight {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {Q : StdSimplex ℝ Ω} (hQ : Q ∈ 𝒬)
    (h : ∀ ω, t * Q.weights ω ≤ P.weights ω) : t ≤ latentWeight 𝒬 P :=
  le_csSup ⟨1, fun _ hs => hs.1.2⟩ ⟨ht, Q, hQ, h⟩

-- A nonempty class makes `λ = 0` feasible.
theorem zero_mem_setOf_mul_le (h𝒬 : 𝒬.Nonempty) :
    (0 : ℝ) ∈ {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∀ ω, t * Q.weights ω ≤ P.weights ω} := by
  obtain ⟨Q, hQ⟩ := h𝒬
  exact ⟨⟨le_rfl, zero_le_one⟩, Q, hQ, fun ω => by rw [zero_mul]; exact P.weights_nonneg ω⟩

-- `t • Q ≤ P` exactly when `t` is at most the least ratio `P ω / Q ω` over the support of `Q`.
theorem forall_mul_le_iff [Finite Ω] (P Q : StdSimplex ℝ Ω) (t : ℝ) :
    (∀ ω, t * Q.weights ω ≤ P.weights ω) ↔
      t ≤ ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω := by
  have := nonempty_pos_weights Q
  constructor
  · intro h
    exact le_ciInf fun ω => (le_div_iff₀ ω.2).2 (h ω)
  · intro h ω
    rcases (Q.weights_nonneg ω).lt_or_eq with hω | hω
    · exact (le_div_iff₀ hω).1 (h.trans (ciInf_le (Set.finite_range _).bddBelow
        (⟨ω, hω⟩ : {ω // 0 < Q.weights ω})))
    · rw [← hω, mul_zero]
      exact P.weights_nonneg ω

theorem iInf_div_nonneg (P Q : StdSimplex ℝ Ω) :
    0 ≤ ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω := by
  have := nonempty_pos_weights Q
  exact le_ciInf fun ω => div_nonneg (P.weights_nonneg _) ω.2.le

theorem iInf_div_le_one [Finite Ω] (P Q : StdSimplex ℝ Ω) :
    ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω ≤ 1 := by
  have := Fintype.ofFinite Ω
  set r := ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω
  have h := (forall_mul_le_iff P Q r).2 le_rfl
  calc r = ∑ ω, r * Q.weights ω := by rw [← Finset.mul_sum, Q.total_of_fintype, mul_one]
    _ ≤ ∑ ω, P.weights ω := Finset.sum_le_sum fun ω _ => h ω
    _ = 1 := P.total_of_fintype

-- With the convention `P ω / Q ω = ⊤` where `Q ω = 0`, the minimum over all of `Ω` is the
-- minimum over the support of `Q`.
theorem iInf_ite_eq_coe [Finite Ω] (P Q : StdSimplex ℝ Ω) :
    (⨅ ω, if 0 < Q.weights ω then ((P.weights ω / Q.weights ω : ℝ) : EReal) else ⊤) =
      ((⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω : ℝ) : EReal) := by
  have := nonempty_pos_weights Q
  apply le_antisymm
  · obtain ⟨⟨ω, hω⟩, h⟩ :=
      exists_eq_ciInf_of_finite (f := fun ω : {ω // 0 < Q.weights ω} => P.weights ω / Q.weights ω)
    refine (iInf_le _ ω).trans ?_
    rw [ite_eq_left hω, ← h]
  · refine le_iInf fun ω => ?_
    split_ifs with hω
    · exact EReal.coe_le_coe_iff.2 (ciInf_le (Set.finite_range _).bddBelow
        (⟨ω, hω⟩ : {ω // 0 < Q.weights ω}))
    · exact le_top

-- For a closed class, the feasible set of `λ` is compact.
theorem isCompact_setOf_mul_le [Finite Ω] (hcl : IsClosed 𝒬) (P : StdSimplex ℝ Ω) :
    IsCompact {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∀ ω, t * Q.weights ω ≤ P.weights ω} := by
  let K : Set (ℝ × StdSimplex ℝ Ω) :=
    Prod.fst ⁻¹' Set.Icc 0 1 ∩ (Prod.snd ⁻¹' 𝒬 ∩ ⋂ ω, {p | p.1 * p.2.weights ω ≤ P.weights ω})
  have hKc : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter ((hcl.preimage continuous_snd).inter
      (isClosed_iInter fun ω => isClosed_le
        (continuous_fst.mul ((StdSimplex.continuous_weights_apply ℝ ω).comp continuous_snd))
        continuous_const))
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ : Set (StdSimplex ℝ Ω)))
      ).of_isClosed_subset hKc fun p hp => ⟨hp.1, Set.mem_univ _⟩
  convert hK.image continuous_fst using 1
  ext t
  constructor
  · rintro ⟨ht, Q, hQ, h⟩
    exact ⟨(t, Q), ⟨ht, hQ, Set.mem_iInter.2 h⟩, rfl⟩
  · rintro ⟨⟨t', Q⟩, ⟨ht, hQ, h⟩, rfl⟩
    exact ⟨ht, Q, hQ, Set.mem_iInter.1 h⟩

/-- **Latent weight of a closed model class.** Let `Ω` be finite and `𝒬` a nonempty set of
probability distributions on `Ω`, closed in the topology of `StdSimplex ℝ Ω` (induced by the
embedding in `Ω → ℝ`: the topology of pointwise convergence of the weights, which is also that of
the total variation distance). For every distribution `P` on `Ω`:
* `λ_𝒬(P) = 1` if and only if `P ∈ 𝒬`;
* `λ_𝒬(P) = max_{Q ∈ 𝒬} min_{ω : Q ω > 0} P ω / Q ω`, the maximum attained by some `Q ∈ 𝒬`; the
  inner minimum runs over the support of `Q`, which is nonempty;
* equivalently, reading `P ω / Q ω` as `+∞` (`⊤` in `EReal`) for every `ω` with `Q ω = 0`, also
  when `P ω = 0`, `λ_𝒬(P) = max_{Q ∈ 𝒬} min_{ω ∈ Ω} P ω / Q ω` in `EReal`, attained by some
  `Q ∈ 𝒬`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 2.2 (the first item), Theorem 2.3 (the third item, with the attainment) and equation (2.3)
in its proof (the inner minimum over the support). -/
theorem latentWeight_of_isClosed [Finite Ω] (hne : 𝒬.Nonempty) (hcl : IsClosed 𝒬)
    (P : StdSimplex ℝ Ω) :
    (latentWeight 𝒬 P = 1 ↔ P ∈ 𝒬) ∧
    IsGreatest ((fun Q => ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω) '' 𝒬)
      (latentWeight 𝒬 P) ∧
    IsGreatest ((fun Q => ⨅ ω, if 0 < Q.weights ω then ((P.weights ω / Q.weights ω : ℝ) : EReal)
        else ⊤) '' 𝒬) (latentWeight 𝒬 P : EReal) := by
  have hmem : latentWeight 𝒬 P ∈
      {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∀ ω, t * Q.weights ω ≤ P.weights ω} :=
    (isCompact_setOf_mul_le hcl P).sSup_mem ⟨0, zero_mem_setOf_mul_le hne⟩
  have hr : ∀ Q ∈ 𝒬, ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω ≤
      latentWeight 𝒬 P := fun Q hQ =>
    le_latentWeight ⟨iInf_div_nonneg P Q, iInf_div_le_one P Q⟩ hQ
      ((forall_mul_le_iff P Q _).2 le_rfl)
  obtain ⟨-, Q₀, hQ₀, h₀⟩ := hmem
  have hmax : IsGreatest ((fun Q => ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω) '' 𝒬)
      (latentWeight 𝒬 P) :=
    ⟨⟨Q₀, hQ₀, le_antisymm (hr Q₀ hQ₀) ((forall_mul_le_iff P Q₀ _).1 h₀)⟩,
      by rintro _ ⟨Q, hQ, rfl⟩; exact hr Q hQ⟩
  refine ⟨⟨fun h1 => ?_, fun hP => ?_⟩, hmax, ?_⟩
  · have hle : ∀ ω, Q₀.weights ω ≤ P.weights ω := fun ω => by
      simpa [h1] using h₀ ω
    rw [← eq_of_forall_le hle]
    exact hQ₀
  · exact le_antisymm latentWeight_le_one
      (le_latentWeight ⟨zero_le_one, le_rfl⟩ hP fun ω => by rw [one_mul])
  · have hfun : (fun Q : StdSimplex ℝ Ω => ⨅ ω, if 0 < Q.weights ω then
        ((P.weights ω / Q.weights ω : ℝ) : EReal) else ⊤) =
        (fun r : ℝ => (r : EReal)) ∘
          fun Q => ⨅ ω : {ω // 0 < Q.weights ω}, P.weights ω / Q.weights ω :=
      funext fun Q => iInf_ite_eq_coe P Q
    rw [hfun, Set.image_comp]
    exact (EReal.coe_strictMono.monotone).map_isGreatest hmax

/-- **Latent weight as a contamination fraction.** For a set `𝒬` of probability distributions on a
finite type `Ω` and a distribution `P` on `Ω`, `λ_𝒬(P)` is the supremum of the `λ ∈ [0, 1]` such
that `P = λ Q + (1 - λ) R` for some `Q ∈ 𝒬` and some probability distribution `R` on `Ω`: the
largest fraction of `P` explained by a model from `𝒬` when the rest, `R`, is arbitrary
contamination.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Section 2: the decomposition `P = λ Q + (1 - λ) R` with `R = (P - λ Q) / (1 - λ)` is used in the
proofs of Theorems 2.2 and 2.3 and stated at the maximum as equation (2.2). -/
theorem latentWeight_eq_sSup_mixture [Finite Ω] (𝒬 : Set (StdSimplex ℝ Ω))
    (P : StdSimplex ℝ Ω) :
    latentWeight 𝒬 P = sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∃ R : StdSimplex ℝ Ω,
      ∀ ω, P.weights ω = t * Q.weights ω + (1 - t) * R.weights ω} := by
  have := Fintype.ofFinite Ω
  unfold latentWeight
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, h⟩
    refine ⟨Q, hQ, ?_⟩
    rcases ht.2.lt_or_eq with ht1 | rfl
    · have h1t : 0 < 1 - t := sub_pos.2 ht1
      refine ⟨ofFun (fun ω => (P.weights ω - t * Q.weights ω) / (1 - t))
        (fun ω => div_nonneg (sub_nonneg.2 (h ω)) h1t.le) ?_, fun ω => ?_⟩
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total_of_fintype,
          Q.total_of_fintype, mul_one, div_self h1t.ne']
      · rw [weights_ofFun]
        field_simp
        ring
    · have hle : ∀ ω, Q.weights ω ≤ P.weights ω := fun ω => by simpa using h ω
      refine ⟨P, fun ω => ?_⟩
      rw [eq_of_forall_le hle]
      ring
  · rintro ⟨Q, hQ, R, h⟩
    refine ⟨Q, hQ, fun ω => ?_⟩
    rw [h ω]
    have := mul_nonneg (sub_nonneg.2 ht.2) (R.weights_nonneg ω)
    linarith

-- Latent weights cannot decrease under a pushforward that maps the class into the other class.
theorem latentWeight_le_latentWeight_map [Finite Ω] {β : Type*} {𝒬' : Set (StdSimplex ℝ β)}
    (g : Ω → β) (hg : ∀ Q ∈ 𝒬, Q.map g ∈ 𝒬') (P : StdSimplex ℝ Ω) :
    latentWeight 𝒬 P ≤ latentWeight 𝒬' (P.map g) := by
  by_cases hS :
      {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ 𝒬, ∀ ω, t * Q.weights ω ≤ P.weights ω}.Nonempty
  · refine csSup_le hS ?_
    rintro t ⟨ht, Q, hQ, h⟩
    exact le_latentWeight ht (hg Q hQ) (mul_weights_map_le g h)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [latentWeight, hS, Real.sSup_empty]
    exact latentWeight_nonneg

end LatentWeight

/-! ### The exchangeable weight -/

section Exchangeable

variable {ι 𝒳 : Type*}

/-- **Exchangeable distributions.** For types `ι` (the coordinates) and `𝒳` (the alphabet), the
probability distributions `Q` on the words `ι → 𝒳` (elements of `StdSimplex ℝ (ι → 𝒳)`) that are
invariant under every permutation of the coordinates: `Q (x ∘ σ) = Q x` for every word `x` and
every permutation `σ` of `ι`. For `ι = Fin d` these are the laws of the exchangeable random
vectors `(X_1, …, X_d)` with values in `𝒳`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Section 3. -/
def exchangeableDistributions (ι 𝒳 : Type*) : Set (StdSimplex ℝ (ι → 𝒳)) :=
  {Q | ∀ (σ : Equiv.Perm ι) (x : ι → 𝒳), Q.weights (x ∘ σ) = Q.weights x}

theorem isClosed_exchangeableDistributions : IsClosed (exchangeableDistributions ι 𝒳) := by
  simp only [exchangeableDistributions, Set.ofPred_forall]
  exact isClosed_iInter fun σ => isClosed_iInter fun x =>
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ _)
      (StdSimplex.continuous_weights_apply ℝ _)

section Orbit

variable [Fintype ι] [DecidableEq ι] [DecidableEq 𝒳]

-- The orbit `[x]` of a word `x` under the permutations of the coordinates.
def coordOrbit (x : ι → 𝒳) : Finset (ι → 𝒳) :=
  univ.image fun σ : Equiv.Perm ι => x ∘ σ

theorem mem_coordOrbit {x y : ι → 𝒳} : y ∈ coordOrbit x ↔ ∃ σ : Equiv.Perm ι, x ∘ σ = y := by
  simp [coordOrbit]

-- `coordOrbit x` is the orbit of `x` under the action of the permutations of `ι` on `ι → 𝒳`
-- by precomposition (`DomMulAct`).
theorem coe_coordOrbit (x : ι → 𝒳) :
    (coordOrbit x : Set (ι → 𝒳)) = MulAction.orbit (Equiv.Perm ι)ᵈᵐᵃ x := by
  ext y
  simp only [Finset.mem_coe, mem_coordOrbit, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨DomMulAct.mk σ, by ext i; simp [DomMulAct.smul_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨DomMulAct.mk.symm c, by ext i; simp [DomMulAct.smul_apply]⟩

theorem self_mem_coordOrbit (x : ι → 𝒳) : x ∈ coordOrbit x :=
  mem_coordOrbit.2 ⟨1, by simp⟩

theorem coordOrbit_nonempty (x : ι → 𝒳) : (coordOrbit x).Nonempty :=
  ⟨x, self_mem_coordOrbit x⟩

theorem coordOrbit_comp (x : ι → 𝒳) (σ : Equiv.Perm ι) : coordOrbit (x ∘ σ) = coordOrbit x := by
  ext y
  simp only [mem_coordOrbit]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨σ * τ, by ext i; simp⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨σ⁻¹ * τ, by ext i; simp⟩

theorem mem_coordOrbit_iff_coordOrbit_eq {x y : ι → 𝒳} :
    y ∈ coordOrbit x ↔ coordOrbit y = coordOrbit x := by
  constructor
  · intro h
    obtain ⟨σ, rfl⟩ := mem_coordOrbit.1 h
    exact coordOrbit_comp x σ
  · intro h
    rw [← h]
    exact self_mem_coordOrbit y

theorem weights_eq_of_mem_coordOrbit {Q : StdSimplex ℝ (ι → 𝒳)}
    (hQ : Q ∈ exchangeableDistributions ι 𝒳) {x y : ι → 𝒳} (h : y ∈ coordOrbit x) :
    Q.weights y = Q.weights x := by
  obtain ⟨σ, rfl⟩ := mem_coordOrbit.1 h
  exact hQ σ x

-- The words whose orbit is the orbit of `x` are the words of that orbit.
theorem filter_coordOrbit_eq [Fintype 𝒳] (x : ι → 𝒳) :
    univ.filter (fun a => coordOrbit a = coordOrbit x) = coordOrbit x := by
  ext a
  simp [mem_coordOrbit_iff_coordOrbit_eq]

-- Splitting a sum over words into sums over the orbits.
theorem sum_eq_sum_coordOrbit [Fintype 𝒳] (g : (ι → 𝒳) → ℝ) :
    ∑ x, g x = ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, ∑ x ∈ z, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := coordOrbit) (t := univ.image coordOrbit)
    fun x _ => mem_image_of_mem _ (mem_univ x)]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hz
  rw [filter_coordOrbit_eq]

-- Grouping a sum over words by orbits.
theorem sum_comp_coordOrbit [Fintype 𝒳] (φ : Finset (ι → 𝒳) → ℝ) :
    ∑ x, φ (coordOrbit x) = ∑ z ∈ univ.image coordOrbit, (#z : ℝ) * φ z := by
  rw [Finset.sum_comp]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hz
  rw [filter_coordOrbit_eq, nsmul_eq_mul]

end Orbit

-- The uniform distribution on the words is exchangeable.
theorem exists_mem_exchangeableDistributions [Finite ι] [Finite 𝒳] [Nonempty (ι → 𝒳)] :
    ∃ Q, Q ∈ exchangeableDistributions ι 𝒳 := by
  have := Fintype.ofFinite (ι → 𝒳)
  refine ⟨ofFun (fun _ => (Fintype.card (ι → 𝒳) : ℝ)⁻¹) (fun _ => by positivity) ?_,
    fun σ x => by simp⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

/-- **Exchangeable weight: closed form and exchangeable component.** Let `ι` and `𝒳` be finite,
`ℰ` the exchangeable distributions on the words `ι → 𝒳`, and `[x]` the orbit of a word `x` under
the permutations of the coordinates (`coordOrbit x`). For every distribution `P` on `ι → 𝒳`,
`λ_ℰ(P) = ∑_x min_{y ∈ [x]} P y = ∑_{z ∈ [𝒳^ι]} |z| · min_{x ∈ z} P x`,
the first sum over all words and the second over the set `[𝒳^ι]` of orbits. If `λ_ℰ(P) > 0`,
exactly one exchangeable `Q` satisfies `λ_ℰ(P) * Q x ≤ P x` for every word `x` (the exchangeable
component of `P`), namely `Q x = min_{y ∈ [x]} P y / λ_ℰ(P)`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 3.2, stated there for `|ι| > 1` and `|𝒳| > 1`. -/
theorem latentWeight_exchangeableDistributions [Fintype ι] [DecidableEq ι] [Fintype 𝒳]
    [DecidableEq 𝒳] (P : StdSimplex ℝ (ι → 𝒳)) :
    latentWeight (exchangeableDistributions ι 𝒳) P = ∑ x : ι → 𝒳, ⨅ y : coordOrbit x, P.weights y ∧
    latentWeight (exchangeableDistributions ι 𝒳) P =
      ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, (#z : ℝ) * ⨅ y : z, P.weights y ∧
    (0 < latentWeight (exchangeableDistributions ι 𝒳) P →
      ∃ Q ∈ exchangeableDistributions ι 𝒳,
        (∀ x : ι → 𝒳, Q.weights x =
          (⨅ y : coordOrbit x, P.weights y) / latentWeight (exchangeableDistributions ι 𝒳) P) ∧
        ∀ Q' ∈ exchangeableDistributions ι 𝒳,
          (∀ x, latentWeight (exchangeableDistributions ι 𝒳) P * Q'.weights x ≤ P.weights x) ↔
            Q' = Q) := by
  set m : (ι → 𝒳) → ℝ := fun x => ⨅ y : coordOrbit x, P.weights y with hm
  have hm_le : ∀ x, m x ≤ P.weights x := fun x => finsetInf_le (self_mem_coordOrbit x)
  have hm_nonneg : ∀ x, 0 ≤ m x := fun x =>
    le_finsetInf (coordOrbit_nonempty x) fun y _ => P.weights_nonneg y
  have hm_comp : ∀ (σ : Equiv.Perm ι) x, m (x ∘ σ) = m x := fun σ x =>
    congrArg (fun z : Finset (ι → 𝒳) => ⨅ y : z, P.weights y) (coordOrbit_comp x σ)
  have hle_m : ∀ Q ∈ exchangeableDistributions ι 𝒳, ∀ t : ℝ,
      (∀ x, t * Q.weights x ≤ P.weights x) → ∀ x, t * Q.weights x ≤ m x :=
    fun Q hQ t h x => le_finsetInf (coordOrbit_nonempty x) fun y hy => by
      rw [← weights_eq_of_mem_coordOrbit hQ hy]
      exact h y
  set μ := ∑ x, m x with hμ
  have hμ_le : μ ≤ 1 := (Finset.sum_le_sum fun x _ => hm_le x).trans_eq P.total_of_fintype
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun x _ => hm_nonneg x
  have hcomp : 0 < μ → ∃ Q ∈ exchangeableDistributions ι 𝒳, ∀ x, Q.weights x = m x / μ :=
    fun hμ0 => ⟨ofFun (fun x => m x / μ) (fun x => div_nonneg (hm_nonneg x) hμ0.le)
      (by rw [← Finset.sum_div, div_self hμ0.ne']), fun σ x => by simp [hm_comp],
      fun x => weights_ofFun _ _ _ x⟩
  have hgreat : IsGreatest
      {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ exchangeableDistributions ι 𝒳,
        ∀ x, t * Q.weights x ≤ P.weights x} μ := by
    refine ⟨⟨⟨hμ_nonneg, hμ_le⟩, ?_⟩, ?_⟩
    · rcases hμ_nonneg.lt_or_eq with hμ0 | hμ0
      · obtain ⟨Q, hQ, hQw⟩ := hcomp hμ0
        refine ⟨Q, hQ, fun x => ?_⟩
        rw [hQw x, mul_div_cancel₀ _ hμ0.ne']
        exact hm_le x
      · have := P.nonempty
        obtain ⟨Q, hQ⟩ := exists_mem_exchangeableDistributions (ι := ι) (𝒳 := 𝒳)
        refine ⟨Q, hQ, fun x => ?_⟩
        rw [← hμ0, zero_mul]
        exact P.weights_nonneg x
    · rintro t ⟨-, Q, hQ, h⟩
      calc t = ∑ x, t * Q.weights x := by rw [← Finset.mul_sum, Q.total_of_fintype, mul_one]
        _ ≤ μ := Finset.sum_le_sum fun x _ => hle_m Q hQ t h x
  have hlam : latentWeight (exchangeableDistributions ι 𝒳) P = μ := hgreat.csSup_eq
  refine ⟨hlam, hlam.trans (sum_comp_coordOrbit fun z : Finset (ι → 𝒳) => ⨅ y : z, P.weights y),
    fun hpos => ?_⟩
  rw [hlam] at hpos ⊢
  obtain ⟨Q, hQ, hQw⟩ := hcomp hpos
  refine ⟨Q, hQ, hQw, fun Q' hQ' => ⟨fun h => ?_, ?_⟩⟩
  · have hle := hle_m Q' hQ' μ h
    have heq := (Finset.sum_eq_sum_iff_of_le fun x (_ : x ∈ univ) => hle x).1
      (by rw [← Finset.mul_sum, Q'.total_of_fintype, mul_one])
    ext x
    rw [hQw x, ← heq x (mem_univ x)]
    field_simp
  · rintro rfl x
    rw [hQw x, mul_div_cancel₀ _ hpos.ne']
    exact hm_le x

/-- **Exchangeable weight of a mixture.** Let `ι` and `𝒳` be finite. If `P = β Q + (1 - β) R`
pointwise, for a real `β ≤ 1`, an exchangeable distribution `Q` and a distribution `R` on
`ι → 𝒳` with `λ_ℰ(R) = 0`, then `λ_ℰ(P) = β` (so such a decomposition forces `β ≥ 0`).

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Corollary 3.3, stated there for `0 ≤ β ≤ 1`. -/
theorem latentWeight_exchangeable_of_mixture [Finite ι] [Finite 𝒳] {β : ℝ} (hβ₁ : β ≤ 1)
    {P Q R : StdSimplex ℝ (ι → 𝒳)} (hQ : Q ∈ exchangeableDistributions ι 𝒳)
    (hR : latentWeight (exchangeableDistributions ι 𝒳) R = 0)
    (hP : ∀ x, P.weights x = β * Q.weights x + (1 - β) * R.weights x) :
    latentWeight (exchangeableDistributions ι 𝒳) P = β := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite 𝒳
  have hRsum := (latentWeight_exchangeableDistributions R).1
  rw [hR] at hRsum
  have key : ∀ x, (⨅ y : coordOrbit x, P.weights y) =
      β * Q.weights x + (1 - β) * ⨅ y : coordOrbit x, R.weights y := by
    intro x
    apply le_antisymm
    · obtain ⟨y, hy, hRy⟩ :=
        exists_eq_finsetInf (f := fun y => R.weights y) (coordOrbit_nonempty x)
      calc (⨅ y : coordOrbit x, P.weights y) ≤ P.weights y := finsetInf_le hy
        _ = _ := by rw [hP y, weights_eq_of_mem_coordOrbit hQ hy, hRy]
    · refine le_finsetInf (coordOrbit_nonempty x) fun y hy => ?_
      rw [hP y, weights_eq_of_mem_coordOrbit hQ hy]
      have hy' := finsetInf_le (f := fun y => R.weights y) hy
      have h1β : 0 ≤ 1 - β := sub_nonneg.2 hβ₁
      have := mul_le_mul_of_nonneg_left hy' h1β
      linarith
  rw [(latentWeight_exchangeableDistributions P).1]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Q.total_of_fintype, ← hRsum]
  ring

-- Pushforwards along maps that commute with the permutations of the coordinates preserve
-- exchangeability.
theorem map_mem_exchangeableDistributions [Finite ι] [Finite 𝒳] {κ 𝒴 : Type*}
    {g : (ι → 𝒳) → (κ → 𝒴)} (hg : ∀ τ : Equiv.Perm κ, ∃ σ : Equiv.Perm ι, ∀ x, g (x ∘ σ) = g x ∘ τ)
    {Q : StdSimplex ℝ (ι → 𝒳)} (hQ : Q ∈ exchangeableDistributions ι 𝒳) :
    Q.map g ∈ exchangeableDistributions κ 𝒴 := by
  classical
  have := Fintype.ofFinite (ι → 𝒳)
  intro τ y
  obtain ⟨σ, hσ⟩ := hg τ
  have hinj : ∀ a b : κ → 𝒴, a ∘ τ = b ∘ τ → a = b := fun a b h => by
    funext i
    simpa using congrFun h (τ.symm i)
  let e : (ι → 𝒳) ≃ (ι → 𝒳) :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  rw [weights_map_apply, weights_map_apply, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
  simp only [e, Equiv.coe_fn_mk, hσ, hQ σ x]
  by_cases hx : g x = y
  · simp [hx]
  · have : ¬ g x ∘ τ = y ∘ τ := fun h => hx (hinj _ _ h)
    simp [hx, this]

/-- **Marginals cannot decrease the exchangeable weight.** Let `ι` and `𝒳` be finite, `P` a
distribution on `ι → 𝒳` and `I ⊆ ι` a set of coordinates (the empty set included), and let `P_I`
be the marginal law of the coordinates in `I`, the pushforward of `P` along the restriction
`x ↦ (x i)_{i ∈ I}`. Then `λ_ℰ(P) ≤ λ_ℰ(P_I)`. If moreover `λ_ℰ(P) > 0` and
`λ_ℰ(P) = λ_ℰ(P_I)`, every exchangeable `Q'` on `I → 𝒳` with `λ_ℰ(P_I) * Q' ≤ P_I` pointwise (the
exchangeable component of `P_I`) is the marginal on `I` of an exchangeable distribution on
`ι → 𝒳`: it is `|ι|`-extendable.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 3.4 (stated for nonempty `I`) and Corollary 3.5. -/
theorem latentWeight_exchangeable_le_marginal [Finite ι] [Finite 𝒳] (P : StdSimplex ℝ (ι → 𝒳))
    (I : Finset ι) :
    latentWeight (exchangeableDistributions ι 𝒳) P ≤
        latentWeight (exchangeableDistributions I 𝒳) (P.map fun x (i : I) => x i) ∧
      (0 < latentWeight (exchangeableDistributions ι 𝒳) P →
        latentWeight (exchangeableDistributions ι 𝒳) P =
          latentWeight (exchangeableDistributions I 𝒳) (P.map fun x (i : I) => x i) →
        ∀ Q' ∈ exchangeableDistributions I 𝒳,
          (∀ y, latentWeight (exchangeableDistributions I 𝒳) (P.map fun x (i : I) => x i) *
            Q'.weights y ≤ (P.map fun x (i : I) => x i).weights y) →
          ∃ Q ∈ exchangeableDistributions ι 𝒳, Q.map (fun x (i : I) => x i) = Q') := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite 𝒳
  have hres : ∀ Q ∈ exchangeableDistributions ι 𝒳,
      Q.map (fun x (i : I) => x i) ∈ exchangeableDistributions I 𝒳 := fun Q hQ =>
    map_mem_exchangeableDistributions
      (fun τ => ⟨Equiv.Perm.ofSubtype τ, fun x => by funext i; simp⟩) hQ
  refine ⟨latentWeight_le_latentWeight_map _ hres P, fun hpos heq Q' hQ' hQ'le => ?_⟩
  obtain ⟨Q, hQ, -, hQiff⟩ := (latentWeight_exchangeableDistributions P).2.2 hpos
  have hQle := (hQiff Q hQ).2 rfl
  rw [heq] at hpos hQle
  have hcompI := (latentWeight_exchangeableDistributions (P.map fun x (i : I) => x i)).2.2
  obtain ⟨Q₀, -, -, hQ₀iff⟩ := hcompI hpos
  refine ⟨Q, hQ, ?_⟩
  have h1 : Q.map (fun x (i : I) => x i) = Q₀ :=
    (hQ₀iff _ (hres Q hQ)).1 (mul_weights_map_le (fun x (i : I) => x i) hQle)
  have h2 : Q' = Q₀ := (hQ₀iff Q' hQ').1 hQ'le
  rw [h1, h2]

/-- **Lumping letters cannot decrease the exchangeable weight.** Let `ι` and `𝒳` be finite and
`r : 𝒳 → 𝒴` a map to any type `𝒴`. For every distribution `P` on `ι → 𝒳`, with `P ∘ Φ⁻¹` its
pushforward along the coordinatewise map `Φ x = r ∘ x`, `λ_ℰ(P) ≤ λ_ℰ(P ∘ Φ⁻¹)`, the weights
taken for the exchangeable distributions on `ι → 𝒳` and on `ι → 𝒴`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 3.6, stated there for finite `𝒴`. -/
theorem latentWeight_exchangeable_le_map_comp [Finite ι] [Finite 𝒳] {𝒴 : Type*} (r : 𝒳 → 𝒴)
    (P : StdSimplex ℝ (ι → 𝒳)) :
    latentWeight (exchangeableDistributions ι 𝒳) P ≤
      latentWeight (exchangeableDistributions ι 𝒴) (P.map fun x => r ∘ x) :=
  latentWeight_le_latentWeight_map _
    (fun _ hQ => map_mem_exchangeableDistributions (fun τ => ⟨τ, fun _ => rfl⟩) hQ) P

end Exchangeable

end MathlibExt.Probability.Statistics.LatentWeight
