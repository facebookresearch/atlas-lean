/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.IntersectionGames
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The fair proportion index is the Shapley value on cluster systems

Let `X` be a finite set of species and `𝒞` a cluster system on `X`, a family of nonempty subsets,
such as the leaf sets below the edges of a rooted phylogenetic tree. A weighting `ω` assigns a real
number to every cluster. The fair proportion index shares the weight of every cluster equally
among its members, `FP(ω)(x) = ∑_{C ∈ 𝒞, x ∈ C} ω(C) / |C|` (`fairProportion`), and the
phylogenetic diversity game gives every coalition `M ⊆ X` the weight of the clusters that it meets,
`PD_ω(M) = ∑_{C ∈ 𝒞, C ∩ M ≠ ∅} ω(C)` (`pdGame`). With `g_C` the game of the coalitions meeting
`C` (`intersectionGame`), `PD_ω = ∑_{C ∈ 𝒞} ω(C) g_C`, and the games `PD_ω` form a linear space
`𝕻𝔻(𝒞)` (`pdGames`) of dimension `|𝒞|`.

On `𝕻𝔻(𝒞)`, Shapley's formula (`shapleyFormula`) is the only map to `ℝ^X` that is additive, Pareto
efficient and group proportional, and the fair proportion index of `ω` is the Shapley value of
`PD_ω`.

A split system `𝒮` is a set of bipartitions `A|B` of `X` into nonempty parts, with induced cluster
system `𝒞(𝒮) = {A, B : A|B ∈ 𝒮}` (`splitClusters`). A weighting `λ` of the splits gives the game
`PD_λ(M) = ∑_{A|B ∈ 𝒮, A ∩ M ≠ ∅, B ∩ M ≠ ∅} λ(A|B)` (`splitPDGame`). Two maps turn split
weightings into cluster weightings: `τ₁` (`splitEqualShare`) shares the weight of every split
equally between its parts, and `τ₂` (`splitProportionalShare`) gives the part `A` of `A|B` the share
`|B| / |X|`. They transport the fair proportion index to split systems
(`transportedFairProportion`).

## Main definitions

* `fairProportion`, `pdGame`, `pdGames`: the fair proportion index, the phylogenetic diversity
  game and the space `𝕻𝔻(𝒞)`.
* `IsSplitSystem`, `splitClusters`, `splitPDGame`: split systems, their induced cluster systems and
  their phylogenetic diversity games.
* `splitEqualShare`, `splitProportionalShare`, `transportedFairProportion`: the maps `τ₁` and `τ₂`,
  and the transported index `Ψ_τ(FP)(λ) = FP(τ(λ))`.

## Main results

* `sum_fairProportion`: for a cluster system, the fair proportion index is complete,
  `∑_{x ∈ X} FP(ω)(x) = ∑_{C ∈ 𝒞} ω(C)`.
* `pdGame_eq_sum_smul_intersectionGame`, `finrank_pdGames`: `PD_ω = ∑_{C ∈ 𝒞} ω(C) g_C`, and
  `𝕻𝔻(𝒞)` has dimension `|𝒞|` for a cluster system.
* `isAdditiveValue_and_isParetoEfficient_and_isGroupProportional_iff`: a map `𝕻𝔻(𝒞) → ℝ^X` is
  additive (`IsAdditiveValue`), Pareto efficient (`IsParetoEfficient`) and group proportional
  (`IsGroupProportional`) exactly when it is Shapley's formula.
* `fairProportion_eq_shapleyFormula`: `FP(ω) = SV(∑_{C ∈ 𝒞} ω(C) g_C) = SV(PD_ω)`.
* `mem_splitClusters_iff`, `empty_notMem_splitClusters`: for a split system, `𝒞(𝒮)` consists of
  the parts of the splits and does not contain `∅`.
* `transportedFairProportion_splitEqualShare`: for a split system, `Ψ_{τ₁}(FP)` is complete,
  `∑_{x ∈ X} Ψ_{τ₁}(FP)(λ)(x) = ∑_{S ∈ 𝒮} λ(S)`, with
  `Ψ_{τ₁}(FP)(λ)(x) = ∑_{A ∈ 𝒞(𝒮), x ∈ A} λ(A|(X \ A)) / (2 |A|)`.
* `splitPDGame_eq`: for a split system,
  `PD_λ = ∑_{C ∈ 𝒞(𝒮)} λ(C|(X \ C)) g_C - (∑_{S ∈ 𝒮} λ(S)) g_X`.
* `transportedFairProportion_splitProportionalShare`: for a split system, `FP(τ₂(λ)) = SV(PD_λ)`,
  with `SV(PD_λ)(x) = ∑_{A ∈ 𝒞(𝒮), x ∈ A} (|X \ A| / (|X| |A|)) λ(A|(X \ A))`.
* `transportedFairProportion_fin_three`: for `X = {a, b, c}` and the split `{a}|{b, c}` of weight
  `1`, the two transported indices are `(1/2, 1/4, 1/4)` and `(2/3, 1/6, 1/6)`.

## Implementation notes

* **Weightings** are functions on all subsets of `X` (`Finset X → ℝ`), and split weightings are
  functions on all unordered pairs of subsets (`Sym2 (Finset X) → ℝ`); only their values on `𝒞` and
  on `𝒮` enter. The reference's weightings of `𝒞` are the functions on `𝒫(X)` vanishing outside
  `𝒞`, and its weightings of `𝒮` the functions on all splits vanishing outside `𝒮`. Here the values
  outside `𝒞` and `𝒮` are unrestricted and play no role, so the results are equivalent.
* **Games** are the normalized games `CoopGame X`, with worth `0` at the empty coalition. The games
  `PD_ω`, `g_C` and `PD_λ` are normalized, so `𝕻𝔻(𝒞)` is a subspace of `CoopGame X`, itself a
  subspace of the games `𝒫(X) → ℝ` of the reference. The Shapley value is Shapley's formula
  `(1 / |X|!) ∑_{M ∋ x} (|M| - 1)! (|X| - |M|)! (g(M) - g(M \ {x}))`.
* **Families.** The characterization and `FP(ω) = SV(PD_ω)` hold for every finite family `𝒞` of
  subsets of `X`, where `g_∅` is the zero game; completeness and the dimension need `∅ ∉ 𝒞`, as for
  a cluster system. The reference also takes `X` and `𝒞` nonempty, which no result needs.
* **Splits** are unordered pairs `s(A, Aᶜ)` (`Sym2`), so `A|B = B|A`. The induced cluster system
  collects the `C` with `C|(X \ C) ∈ 𝒮`; for a split system these are the parts of the splits. A
  sum over the splits `A|B ∈ 𝒮` with `x ∈ A`, as in the formulas for `τ₁` and `τ₂`, is a sum over
  the clusters `A ∈ 𝒞(𝒮)` containing `x`, with `B = X \ A`, since exactly one part of a split
  contains `x`.
* **Linearity.** `fairProportion 𝒞`, `pdGame 𝒞`, `splitPDGame 𝒮`, `splitEqualShare`,
  `splitProportionalShare` and `transportedFairProportion 𝒮 τ` are linear maps, so the fair
  proportion index and the transported indices are linear.

## References

* V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
  Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103,
  <https://doi.org/10.1007/s11538-024-01332-x>: Section 2 (Eq. (4), Lemma 2.1), Section 4
  (Eqs. (7)–(10), Lemma 4.1, (PE), (GP), Theorem 4.3, Corollary 4.4), Section 5 (Eqs. (12)–(16),
  Theorem 5.1) and Section 6 (Eq. (17), Theorem 6.1, Corollary 6.2, Eq. (18)). The preprint
  arXiv:2403.15842v1 (2024) has the same numbering.
-/

@[expose] public section

open Finset MathlibExt.GameTheory.ShapleyValue

namespace Domains.Biology.Phylogenetics.FairProportionShapley

variable {X : Type*}

/-! ### Cluster systems -/

section FairProportion

variable [DecidableEq X]

/-- **Fair proportion index.** For a finite family $\mathcal{C}$ of subsets of $X$ and a weighting
$\omega$ of the subsets of $X$, the vector $FP(\omega)$ with
$FP(\omega)(x) = \sum_{C \in \mathcal{C}, x \in C} \omega(C) / |C|$ for every $x \in X$.

Source: introduced here, for the fair proportion index of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 2, Eq. (4), which is stated there for the weightings
$\omega : \mathcal{C} \to \mathbb{R}$ of a cluster system $\mathcal{C}$, a nonempty set of nonempty
subsets of a nonempty finite set $X$. -/
noncomputable def fairProportion (𝒞 : Finset (Finset X)) : (Finset X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun ω x := ∑ C ∈ 𝒞 with x ∈ C, ω C / (C.card : ℝ)
  map_add' ω ω' := by
    funext x
    simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' a ω := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_div_assoc]

theorem fairProportion_apply (𝒞 : Finset (Finset X)) (ω : Finset X → ℝ) (x : X) :
    fairProportion 𝒞 ω x = ∑ C ∈ 𝒞 with x ∈ C, ω C / (C.card : ℝ) :=
  rfl

/-- **The fair proportion index is complete.** For a family `𝒞` of nonempty subsets of `X` and
every weighting `ω`, the fair proportion index (`fairProportion`) satisfies
`∑_{x ∈ X} FP(ω)(x) = ∑_{C ∈ 𝒞} ω(C)`.

Source's version: for a cluster system `𝒞`, a nonempty set of nonempty subsets of a nonempty finite
set `X`, the fair proportion index is a complete linear index on the weightings of `𝒞`.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Lemma 2.1. -/
theorem sum_fairProportion [Fintype X] {𝒞 : Finset (Finset X)} (h𝒞 : ∅ ∉ 𝒞) (ω : Finset X → ℝ) :
    ∑ x, fairProportion 𝒞 ω x = ∑ C ∈ 𝒞, ω C := by
  have h : ∀ C ∈ 𝒞, ∑ x : X, (if x ∈ C then ω C / (C.card : ℝ) else 0) = ω C := by
    intro C hC
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => h𝒞 (h ▸ hC)
    have hcard : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    field_simp
  simp_rw [fairProportion_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl h

end FairProportion

open Classical in
/-- **Phylogenetic diversity game.** For a finite family $\mathcal{C}$ of subsets of $X$ and a
weighting $\omega$ of the subsets of $X$, the game $PD_\omega$ with
$PD_\omega(M) = \sum_{C \in \mathcal{C}, C \cap M \neq \emptyset} \omega(C)$ for every coalition
$M \subseteq X$.

Source: introduced here, for the phylogenetic diversity of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 4, Eq. (8), which is stated there for the weightings
$\omega : \mathcal{C} \to \mathbb{R}$ of a cluster system $\mathcal{C}$. -/
noncomputable def pdGame (𝒞 : Finset (Finset X)) : (Finset X → ℝ) →ₗ[ℝ] CoopGame X where
  toFun ω := ⟨fun M => ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, ω C, by simp⟩
  map_add' ω ω' := by
    ext M
    change ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, (ω C + ω' C) =
      (∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, ω C) +
        ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, ω' C
    exact Finset.sum_add_distrib
  map_smul' a ω := by
    ext M
    change ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, a * ω C =
      a * ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, ω C
    exact (Finset.mul_sum _ _ _).symm

open Classical in
theorem pdGame_charFun (𝒞 : Finset (Finset X)) (ω : Finset X → ℝ) (M : Set X) :
    (pdGame 𝒞 ω).charFun M = ∑ C ∈ 𝒞 with (↑C ∩ M).Nonempty, ω C :=
  rfl

/-- **The phylogenetic diversity game is a combination of the games of the clusters.** For a
family `𝒞` of subsets of `X` and a weighting `ω`, the game `PD_ω` (`pdGame`) is
`∑_{C ∈ 𝒞} ω(C) g_C`, where `g_C` is the game of the coalitions meeting `C`
(`intersectionGame`).

Source's version: for a cluster system `𝒞`, a nonempty set of nonempty subsets of a nonempty finite
set `X`, `PD_ω = ∑_{C ∈ 𝒞} ω(C) g_C` for every weighting `ω` of `𝒞`.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, proof of Lemma 4.1. -/
theorem pdGame_eq_sum_smul_intersectionGame (𝒞 : Finset (Finset X)) (ω : Finset X → ℝ) :
    pdGame 𝒞 ω = ∑ C ∈ 𝒞, ω C • intersectionGame C := by
  classical
  ext M
  rw [pdGame_charFun, charFun_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [charFun_smul, intersectionGame_charFun]
  split_ifs <;> simp

/-- **Space of phylogenetic diversity games.** For a finite family $\mathcal{C}$ of subsets of
$X$, the set $\mathbb{PD}(\mathcal{C})$ of the games $PD_\omega$ (`pdGame`) of the weightings
$\omega$, a submodule of the games on $X$.

Source: introduced here, for the set $\mathbb{PD}(\mathcal{C})$ of V. Moulton, A. Spillner and K.
Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of
Mathematical Biology 86 (2024), 103, Section 4, before Lemma 4.1, which is stated there for a
cluster system $\mathcal{C}$ as a set of games $\mathcal{P}(X) \to \mathbb{R}$. -/
noncomputable def pdGames (𝒞 : Finset (Finset X)) : Submodule ℝ (CoopGame X) :=
  LinearMap.range (pdGame 𝒞)

-- For `C ∈ 𝒞`, the game `g_C` lies in `𝕻𝔻(𝒞)`.
private theorem intersectionGame_mem_pdGames {𝒞 : Finset (Finset X)} {C : Finset X}
    (hC : C ∈ 𝒞) : intersectionGame C ∈ pdGames 𝒞 := by
  classical
  refine ⟨fun D => if D = C then 1 else 0, ?_⟩
  rw [pdGame_eq_sum_smul_intersectionGame]
  simp [ite_smul, hC]

-- `𝕻𝔻(𝒞)` is the span of the games `g_C`, `C ∈ 𝒞`.
private theorem pdGames_eq_span (𝒞 : Finset (Finset X)) :
    pdGames 𝒞 = Submodule.span ℝ (Set.range fun C : 𝒞 => intersectionGame (C : Finset X)) := by
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    rw [pdGame_eq_sum_smul_intersectionGame,
      ← Finset.sum_coe_sort 𝒞 (fun C => ω C • intersectionGame C)]
    exact Submodule.sum_mem _ fun C _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact intersectionGame_mem_pdGames C.2

/-- **The space of phylogenetic diversity games has dimension `|𝒞|`.** For a finite set `X` and a
family `𝒞` of nonempty subsets of `X`, the space `𝕻𝔻(𝒞)` of phylogenetic diversity games
(`pdGames`) has dimension `|𝒞|`.

Source's version: for a cluster system `𝒞`, a nonempty set of nonempty subsets of a nonempty finite
set `X`, `𝕻𝔻(𝒞)` is a linear subspace of the games on the subsets of `X` of dimension `|𝒞|`.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Lemma 4.1. -/
theorem finrank_pdGames [Finite X] {𝒞 : Finset (Finset X)} (h𝒞 : ∅ ∉ 𝒞) :
    Module.finrank ℝ (pdGames 𝒞) = 𝒞.card := by
  have hli : LinearIndependent ℝ (fun C : 𝒞 => intersectionGame (C : Finset X)) :=
    (linearIndependent_intersectionGame (Player := X)).comp
      (fun C : 𝒞 => (⟨C, fun h => h𝒞 (h ▸ C.2)⟩ : {T : Finset X // T ≠ ∅}))
      (fun C D h => Subtype.ext (congrArg Subtype.val h :))
  rw [pdGames_eq_span, finrank_span_eq_card hli, Fintype.card_coe]

/-! ### The Shapley value on the phylogenetic diversity games -/

/-- **Characterization of the Shapley value on `𝕻𝔻(𝒞)`.** The Shapley value is the unique additive,
Pareto efficient and group proportional index on `𝕻𝔻(𝒞)`: for a family `𝒞` of subsets of `X` and a
map `Φ` from the space `𝕻𝔻(𝒞)` of phylogenetic diversity games (`pdGames`) to `ℝ^X`, `Φ` is additive
(`IsAdditiveValue`), Pareto efficient (`IsParetoEfficient`) and group proportional
(`IsGroupProportional`) exactly when it is Shapley's formula (`shapleyFormula`) on `𝕻𝔻(𝒞)`.

Source's version: for a cluster system `𝒞`, a nonempty set of nonempty subsets of a nonempty finite
set `X`, the Shapley value is the unique index on `𝕻𝔻(𝒞)` that is additive and satisfies Pareto
efficiency and group proportionality.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Theorem 4.3. -/
theorem isAdditiveValue_and_isParetoEfficient_and_isGroupProportional_iff [Fintype X]
    [DecidableEq X] (𝒞 : Finset (Finset X)) (Φ : pdGames 𝒞 → X → ℝ) :
    (IsAdditiveValue Φ ∧ IsParetoEfficient Φ ∧ IsGroupProportional Φ) ↔
      Φ = fun g : pdGames 𝒞 => shapleyFormula (↑g : CoopGame X) := by
  constructor
  · rintro ⟨hadd, -, hgp⟩
    have hΦ0 : Φ 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      exact (left_eq_add.1 h)
    -- `Φ` agrees with Shapley's formula on each term `a g_C`, `C ∈ 𝒞`
    have hterm : ∀ (C : 𝒞) (a : ℝ),
        Φ ⟨a • intersectionGame (C : Finset X),
          Submodule.smul_mem _ a (intersectionGame_mem_pdGames C.2)⟩ =
        shapleyFormula (a • intersectionGame (C : Finset X)) := by
      intro C a
      by_cases hne : (C : Finset X).Nonempty
      · funext x
        rw [hgp _ hne a, map_smul, Pi.smul_apply, shapleyFormula_intersectionGame hne x,
          smul_eq_mul]
        split_ifs <;> ring
      · have h0 : (C : Finset X) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        have hz : (⟨a • intersectionGame (C : Finset X),
            Submodule.smul_mem _ a (intersectionGame_mem_pdGames C.2)⟩ : pdGames 𝒞) = 0 :=
          Subtype.ext (by simp [h0, intersectionGame_empty])
        rw [hz, hΦ0, h0, intersectionGame_empty, smul_zero, map_zero]
    let F : pdGames 𝒞 →+ (X → ℝ) := AddMonoidHom.mk' Φ hadd
    funext g
    obtain ⟨_, ω, rfl⟩ := g
    have hsum : (⟨pdGame 𝒞 ω, ⟨ω, rfl⟩⟩ : pdGames 𝒞) =
        ∑ C : 𝒞, ⟨ω C • intersectionGame (C : Finset X),
          Submodule.smul_mem _ (ω C) (intersectionGame_mem_pdGames C.2)⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change pdGame 𝒞 ω = ∑ C : 𝒞, ω C • intersectionGame (C : Finset X)
      rw [pdGame_eq_sum_smul_intersectionGame,
        ← Finset.sum_coe_sort 𝒞 (fun C => ω C • intersectionGame C)]
    have hF : Φ (∑ C : 𝒞, ⟨ω C • intersectionGame (C : Finset X),
        Submodule.smul_mem _ (ω C) (intersectionGame_mem_pdGames C.2)⟩) =
        ∑ C : 𝒞, Φ ⟨ω C • intersectionGame (C : Finset X),
          Submodule.smul_mem _ (ω C) (intersectionGame_mem_pdGames C.2)⟩ :=
      map_sum F _ _
    change Φ ⟨pdGame 𝒞 ω, ⟨ω, rfl⟩⟩ = shapleyFormula (pdGame 𝒞 ω)
    rw [hsum, hF, pdGame_eq_sum_smul_intersectionGame,
      ← Finset.sum_coe_sort 𝒞 (fun C => ω C • intersectionGame C), map_sum]
    exact Finset.sum_congr rfl fun C _ => hterm C (ω C)
  · rintro rfl
    refine ⟨fun g h => ?_, fun g => shapleyFormula_isEfficient (g : CoopGame X),
      fun C hC a h x => ?_⟩
    · simp only [Submodule.coe_add, map_add]
    · simp only [map_smul, Pi.smul_apply, smul_eq_mul, shapleyFormula_intersectionGame hC]
      split_ifs <;> ring

/-- **The fair proportion index is the Shapley value of the phylogenetic diversity game.** For a
family `𝒞` of subsets of `X` and every weighting `ω`, the fair proportion index
(`fairProportion`) of `ω` is Shapley's formula (`shapleyFormula`) at `∑_{C ∈ 𝒞} ω(C) g_C`, where
`g_C` is the game of the coalitions meeting `C` (`intersectionGame`), and this is Shapley's
formula at the phylogenetic diversity game `PD_ω` (`pdGame`).

Source's version: for a cluster system `𝒞`, a nonempty set of nonempty subsets of a nonempty finite
set `X`, and every weighting `ω : 𝒞 → ℝ`, `FP(ω) = SV(∑_{C ∈ 𝒞} ω(C) g_C) = SV(PD_ω)`.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Corollary 4.4. -/
theorem fairProportion_eq_shapleyFormula [Fintype X] [DecidableEq X] (𝒞 : Finset (Finset X))
    (ω : Finset X → ℝ) :
    fairProportion 𝒞 ω = shapleyFormula (∑ C ∈ 𝒞, ω C • intersectionGame C) ∧
      shapleyFormula (∑ C ∈ 𝒞, ω C • intersectionGame C) = shapleyFormula (pdGame 𝒞 ω) := by
  refine ⟨?_, by rw [pdGame_eq_sum_smul_intersectionGame]⟩
  funext x
  rw [map_sum, Finset.sum_apply, fairProportion_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hne : C.Nonempty
  · rw [shapleyFormula_intersectionGame hne]
    split_ifs <;> ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, intersectionGame_empty, map_zero]
    simp

/-! ### Split systems -/

section Splits

variable [Fintype X] [DecidableEq X]

/-- **Split system.** A finite set $\mathcal{S}$ of unordered pairs of subsets of $X$ in which
every element is a split $A|(X \setminus A)$, the pair `s(A, Aᶜ)`, with $A$ and $X \setminus A$
nonempty.

Source: introduced here, for the split systems of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 5, which are stated there as nonempty sets of splits $A|B$, the
bipartitions of $X$ into two nonempty parts, with $A|B = B|A$. -/
def IsSplitSystem (𝒮 : Finset (Sym2 (Finset X))) : Prop :=
  ∀ S ∈ 𝒮, ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ S = s(A, Aᶜ)

/-- **Induced cluster system.** For a finite set $\mathcal{S}$ of unordered pairs of subsets of
$X$, the subsets $C \subseteq X$ with $C|(X \setminus C) \in \mathcal{S}$.

Source: introduced here, for the cluster system $\mathcal{C}(\mathcal{S})$ of V. Moulton, A.
Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint",
Bulletin of Mathematical Biology 86 (2024), 103, Section 5, Eq. (13), which is stated there for a
split system $\mathcal{S}$ as the union of its splits, each split $A|B$ being the set
$\{A, B\}$. -/
def splitClusters (𝒮 : Finset (Sym2 (Finset X))) : Finset (Finset X) :=
  Finset.univ.filter fun C => s(C, Cᶜ) ∈ 𝒮

/-- **The induced cluster system consists of the parts of the splits.** For a split system `𝒮`
(`IsSplitSystem`), a subset `C ⊆ X` lies in the induced cluster system `𝒞(𝒮)`
(`splitClusters`) exactly when it is a part of a split in `𝒮`.

Source: derived here. -/
theorem mem_splitClusters_iff {𝒮 : Finset (Sym2 (Finset X))} (h𝒮 : IsSplitSystem 𝒮)
    {C : Finset X} : C ∈ splitClusters 𝒮 ↔ ∃ S ∈ 𝒮, C ∈ S := by
  simp only [splitClusters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨_, h, Sym2.mem_mk_left C Cᶜ⟩
  · rintro ⟨S, hS, hC⟩
    obtain ⟨A, -, -, rfl⟩ := h𝒮 S hS
    rcases Sym2.mem_iff.1 hC with rfl | rfl
    · exact hS
    · rwa [compl_compl, Sym2.eq_swap]

/-- **The induced cluster system of a split system has no empty cluster.** For a split system
`𝒮` (`IsSplitSystem`), the empty set does not lie in the induced cluster system `𝒞(𝒮)`
(`splitClusters`).

Source: derived here. -/
theorem empty_notMem_splitClusters {𝒮 : Finset (Sym2 (Finset X))} (h𝒮 : IsSplitSystem 𝒮) :
    ∅ ∉ splitClusters 𝒮 := by
  intro h
  obtain ⟨S, hS, hC⟩ := (mem_splitClusters_iff h𝒮).1 h
  obtain ⟨A, hA, hAc, rfl⟩ := h𝒮 S hS
  rcases Sym2.mem_iff.1 hC with h' | h'
  · exact hA.ne_empty h'.symm
  · exact hAc.ne_empty h'.symm

-- The clusters of `𝒞(𝒮)` with split `S = s(A, Aᶜ) ∈ 𝒮` are `A` and `Aᶜ`.
private theorem filter_splitClusters_eq {𝒮 : Finset (Sym2 (Finset X))}
    {S : Sym2 (Finset X)} {A : Finset X} (hS : S ∈ 𝒮) (hSA : S = s(A, Aᶜ)) :
    (splitClusters 𝒮).filter (fun C => s(C, Cᶜ) = S) = {A, Aᶜ} := by
  have hAc : s(Aᶜ, Aᶜᶜ) = S := by rw [compl_compl, Sym2.eq_swap, hSA]
  ext C
  simp only [splitClusters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    rw [hSA, Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact ⟨hSA ▸ hS, hSA.symm⟩
    · exact ⟨hAc ▸ hS, hAc⟩

-- Sums over `𝒞(𝒮)`, gathered by split.
private theorem sum_splitClusters (𝒮 : Finset (Sym2 (Finset X))) (f : Finset X → ℝ) :
    ∑ C ∈ splitClusters 𝒮, f C =
      ∑ S ∈ 𝒮, ∑ C ∈ splitClusters 𝒮 with s(C, Cᶜ) = S, f C :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hC => (Finset.mem_filter.1 hC).2) f).symm

-- A sum over `𝒞(𝒮)` of a function of the split, counted on the side containing `x`.
private theorem sum_splitClusters_ite_mem {𝒮 : Finset (Sym2 (Finset X))}
    (h𝒮 : IsSplitSystem 𝒮) (g : Sym2 (Finset X) → ℝ) (x : X) :
    ∑ C ∈ splitClusters 𝒮, (if x ∈ C then g s(C, Cᶜ) else 0) = ∑ S ∈ 𝒮, g S := by
  rw [sum_splitClusters]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨A, hA, -, hSA⟩ := h𝒮 S hS
  have hne : A ≠ Aᶜ := by
    have : Nonempty X := ⟨hA.choose⟩
    exact ne_compl_self
  rw [filter_splitClusters_eq hS hSA, Finset.sum_pair hne, compl_compl, Sym2.eq_swap (a := Aᶜ),
    ← hSA]
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, Finset.mem_compl.2 hx]

open Classical in
/-- **Split-based phylogenetic diversity game.** For a finite set $\mathcal{S}$ of unordered
pairs of subsets of $X$ and a weighting $\lambda$ of these pairs, the game $PD_\lambda$ whose
worth $PD_\lambda(M)$ at a coalition $M \subseteq X$ is the sum of $\lambda(A|B)$ over the pairs
$A|B \in \mathcal{S}$ with $A \cap M \neq \emptyset$ and $B \cap M \neq \emptyset$, the pairs in
$\mathcal{S}$ both of whose parts meet $M$.

Source: introduced here, for the phylogenetic diversity of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 5, Eq. (12), which is stated there for a split system
$\mathcal{S}$ and the weightings of the splits of $X$ vanishing outside $\mathcal{S}$. -/
noncomputable def splitPDGame (𝒮 : Finset (Sym2 (Finset X))) :
    (Sym2 (Finset X) → ℝ) →ₗ[ℝ] CoopGame X where
  toFun lam := ⟨fun M => ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, lam S, by
    refine Finset.sum_eq_zero fun S hS => ?_
    exact absurd ((Finset.mem_filter.1 hS).2 _ (Sym2.out_fst_mem S)) (by simp)⟩
  map_add' lam lam' := by
    ext M
    change ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, (lam S + lam' S) =
      (∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, lam S) +
        ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, lam' S
    exact Finset.sum_add_distrib
  map_smul' a lam := by
    ext M
    change ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, a * lam S =
      a * ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, lam S
    exact (Finset.mul_sum _ _ _).symm

open Classical in
theorem splitPDGame_charFun (𝒮 : Finset (Sym2 (Finset X))) (lam : Sym2 (Finset X) → ℝ)
    (M : Set X) :
    (splitPDGame 𝒮 lam).charFun M = ∑ S ∈ 𝒮 with ∀ C ∈ S, (↑C ∩ M).Nonempty, lam S :=
  rfl

/-- **The equal-share map $\tau_1$.** For a weighting $\lambda$ of the unordered pairs of subsets
of $X$, the weighting $\tau_1(\lambda)$ of the subsets of $X$ with
$\tau_1(\lambda)(C) = \lambda(C|(X \setminus C)) / 2$.

Source: introduced here, for the map $\tau$ of V. Moulton, A. Spillner and K. Wicke, "Phylogenetic
Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical Biology 86
(2024), 103, Section 6, Eq. (17), which is stated there for a split system $\mathcal{S}$ and the
clusters $C \in \mathcal{C}(\mathcal{S})$. -/
noncomputable def splitEqualShare : (Sym2 (Finset X) → ℝ) →ₗ[ℝ] (Finset X → ℝ) where
  toFun lam C := lam s(C, Cᶜ) / 2
  map_add' lam lam' := by
    funext C
    simp only [Pi.add_apply, add_div]
  map_smul' a lam := by
    funext C
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]

/-- **The proportional map $\tau_2$.** For a weighting $\lambda$ of the unordered pairs of subsets
of $X$, the weighting $\tau_2(\lambda)$ of the subsets of $X$ with
$\tau_2(\lambda)(C) = (|X \setminus C| / |X|) \lambda(C|(X \setminus C))$, with the quotient read as
$0$ when $X$ is empty.

Source: introduced here, for the map $\tau$ of V. Moulton, A. Spillner and K. Wicke, "Phylogenetic
Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical Biology 86
(2024), 103, Section 5, Eq. (15), which is stated there for a split system $\mathcal{S}$ as
$\tau(\lambda)(A) = (|B| / |X|) \lambda(A|B)$ and $\tau(\lambda)(B) = (|A| / |X|) \lambda(A|B)$ for
every split $A|B \in \mathcal{S}$. -/
noncomputable def splitProportionalShare : (Sym2 (Finset X) → ℝ) →ₗ[ℝ] (Finset X → ℝ) where
  toFun lam C := ((Cᶜ.card : ℝ) / Fintype.card X) * lam s(C, Cᶜ)
  map_add' lam lam' := by
    funext C
    simp only [Pi.add_apply, mul_add]
  map_smul' a lam := by
    funext C
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Transported fair proportion index.** For a finite set $\mathcal{S}$ of unordered pairs of
subsets of $X$ and a linear map $\tau$ from the weightings of these pairs to the weightings of the
subsets of $X$, the index $\Psi_\tau(FP)(\lambda) = FP(\tau(\lambda))$, where $FP$ is the fair
proportion index (`fairProportion`) on the induced cluster system $\mathcal{C}(\mathcal{S})$
(`splitClusters`).

Source: introduced here, for the index $\Psi_\tau(\Phi)$ of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 6, before Theorem 6.1, which is stated there for a split system
$\mathcal{S}$, a map $\tau$ from $\mathbb{L}(\mathcal{S})$ to $\mathbb{L}(\mathcal{C}(\mathcal{S}))$
and an index $\Phi$ on $\mathbb{L}(\mathcal{C}(\mathcal{S}))$. -/
noncomputable def transportedFairProportion (𝒮 : Finset (Sym2 (Finset X)))
    (τ : (Sym2 (Finset X) → ℝ) →ₗ[ℝ] (Finset X → ℝ)) : (Sym2 (Finset X) → ℝ) →ₗ[ℝ] (X → ℝ) :=
  (fairProportion (splitClusters 𝒮)).comp τ

/-- **The fair proportion index transported by `τ₁` is complete.** For a split system `𝒮`
(`IsSplitSystem`) and every weighting `λ`, the fair proportion index transported by the
equal-share map `τ₁` (`transportedFairProportion`, `splitEqualShare`) satisfies
`∑_{x ∈ X} Ψ_{τ₁}(FP)(λ)(x) = ∑_{S ∈ 𝒮} λ(S)` and
`Ψ_{τ₁}(FP)(λ)(x) = ∑_{A ∈ 𝒞(𝒮), x ∈ A} λ(A|(X \ A)) / (2 |A|)` for every `x ∈ X`, where `𝒞(𝒮)`
is the induced cluster system (`splitClusters`).

Source's version: for a split system `𝒮`, a nonempty set of splits of a nonempty finite set `X`, and
the fair proportion index `Φ` on the weightings of `𝒞(𝒮)`, `Ψ_{τ₁}(Φ)` is a complete linear index
on the weightings of `𝒮` with `Ψ_{τ₁}(Φ)(λ)(x) = ∑_{A|B ∈ 𝒮, x ∈ A} λ(A|B) / (2 |A|)`.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Theorem 6.1 and Corollary
6.2, Eqs. (17) and (18). -/
theorem transportedFairProportion_splitEqualShare {𝒮 : Finset (Sym2 (Finset X))}
    (h𝒮 : IsSplitSystem 𝒮) (lam : Sym2 (Finset X) → ℝ) :
    (∑ x, transportedFairProportion 𝒮 splitEqualShare lam x = ∑ S ∈ 𝒮, lam S) ∧
      ∀ x, transportedFairProportion 𝒮 splitEqualShare lam x =
        ∑ A ∈ splitClusters 𝒮 with x ∈ A, lam s(A, Aᶜ) / (2 * (A.card : ℝ)) := by
  refine ⟨?_, fun x => ?_⟩
  · change ∑ x, fairProportion (splitClusters 𝒮) (splitEqualShare lam) x = _
    rw [sum_fairProportion (empty_notMem_splitClusters h𝒮), sum_splitClusters]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨A, hA, -, hSA⟩ := h𝒮 S hS
    have hfib : ∀ C ∈ (splitClusters 𝒮).filter (fun C => s(C, Cᶜ) = S),
        splitEqualShare lam C = lam S / 2 := fun C hC => by
      change lam s(C, Cᶜ) / 2 = lam S / 2
      rw [(Finset.mem_filter.1 hC).2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, filter_splitClusters_eq hS hSA,
      Finset.card_pair (by have : Nonempty X := ⟨hA.choose⟩; exact ne_compl_self), nsmul_eq_mul]
    push_cast
    ring
  · change fairProportion (splitClusters 𝒮) (splitEqualShare lam) x = _
    rw [fairProportion_apply]
    refine Finset.sum_congr rfl fun A _ => ?_
    change lam s(A, Aᶜ) / 2 / (A.card : ℝ) = _
    rw [div_div]

open Classical in
-- The split game of `s(A, Aᶜ)` is `g_A + g_{Aᶜ} - g_X`.
private theorem ite_forall_mem_split (A : Finset X) (M : Set X) :
    (if ∀ C ∈ s(A, Aᶜ), (↑C ∩ M).Nonempty then (1 : ℝ) else 0) =
      (intersectionGame A).charFun M + (intersectionGame Aᶜ).charFun M -
        (intersectionGame (Finset.univ : Finset X)).charFun M := by
  simp only [intersectionGame_charFun, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    Finset.coe_univ, Set.univ_inter]
  have hcov : M.Nonempty ↔ ((↑A ∩ M).Nonempty ∨ (↑Aᶜ ∩ M).Nonempty) := by
    constructor
    · rintro ⟨m, hm⟩
      by_cases hmA : m ∈ A
      · exact Or.inl ⟨m, hmA, hm⟩
      · exact Or.inr ⟨m, by simpa using hmA, hm⟩
    · rintro (⟨m, -, hm⟩ | ⟨m, -, hm⟩) <;> exact ⟨m, hm⟩
  simp only [hcov]
  by_cases h1 : (↑A ∩ M).Nonempty
  · simp [h1]
  · simp [h1]

/-- **The split-based game in terms of the cluster games.** For a split system `𝒮`
(`IsSplitSystem`) and a weighting `λ`, the split-based phylogenetic diversity game `PD_λ`
(`splitPDGame`) is `∑_{C ∈ 𝒞(𝒮)} λ(C|(X \ C)) g_C - (∑_{S ∈ 𝒮} λ(S)) g_X`, where `𝒞(𝒮)` is the
induced cluster system (`splitClusters`) and `g_C` the game of the coalitions meeting `C`
(`intersectionGame`).

Source: derived here. -/
theorem splitPDGame_eq {𝒮 : Finset (Sym2 (Finset X))} (h𝒮 : IsSplitSystem 𝒮)
    (lam : Sym2 (Finset X) → ℝ) :
    splitPDGame 𝒮 lam = ∑ C ∈ splitClusters 𝒮, lam s(C, Cᶜ) • intersectionGame C -
      (∑ S ∈ 𝒮, lam S) • intersectionGame (Finset.univ : Finset X) := by
  classical
  ext M
  rw [splitPDGame_charFun, Finset.sum_filter]
  change _ = (∑ C ∈ splitClusters 𝒮, lam s(C, Cᶜ) • intersectionGame C).charFun M -
    (∑ S ∈ 𝒮, lam S) * (intersectionGame (Finset.univ : Finset X)).charFun M
  rw [charFun_sum, Finset.sum_mul]
  simp only [charFun_smul]
  rw [sum_splitClusters, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨A, hA, -, hSA⟩ := h𝒮 S hS
  have hfib : ∀ C ∈ (splitClusters 𝒮).filter (fun C => s(C, Cᶜ) = S),
      lam s(C, Cᶜ) * (intersectionGame C).charFun M =
        lam S * (intersectionGame C).charFun M := fun C hC => by
    rw [(Finset.mem_filter.1 hC).2]
  rw [Finset.sum_congr rfl hfib, filter_splitClusters_eq hS hSA,
    Finset.sum_pair (by have : Nonempty X := ⟨hA.choose⟩; exact ne_compl_self)]
  have h := ite_forall_mem_split A M
  rw [← hSA] at h
  rw [show (if ∀ C ∈ S, (↑C ∩ M).Nonempty then lam S else 0) =
      lam S * (if ∀ C ∈ S, (↑C ∩ M).Nonempty then (1 : ℝ) else 0) by split_ifs <;> ring, h]
  ring

/-- **The index transported by `τ₂` is the Shapley value of the split-based game.** For a split
system `𝒮` (`IsSplitSystem`) and every weighting `λ`, the fair proportion index transported by the
proportional map `τ₂` (`transportedFairProportion`, `splitProportionalShare`) is Shapley's formula
(`shapleyFormula`) at the split-based phylogenetic diversity game `PD_λ` (`splitPDGame`), and
`SV(PD_λ)(x) = ∑_{A ∈ 𝒞(𝒮), x ∈ A} (|X \ A| / (|X| |A|)) λ(A|(X \ A))` for every `x ∈ X`, where
`𝒞(𝒮)` is the induced cluster system (`splitClusters`).

Source's version: for a split system `𝒮`, a nonempty set of splits of a nonempty finite set `X`,
`Φ(τ(λ)) = Ψ'(PD_λ)` for the fair proportion index `Φ` on the weightings of `𝒞(𝒮)` and the Shapley
value `Ψ'` on `𝕻𝔻(𝒮)` (Theorem 5.1), and
`SV(PD_λ)(x) = ∑_{A|B ∈ 𝒮, x ∈ A} (|B| / (|X| |A|)) λ(A|B)` (Eq. (14)).

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Section 5, Eq. (14), which
they credit to Haake et al. (2008) for trees and to Volkmann et al. (2014) for split systems, and
Theorem 5.1, Eq. (16). -/
theorem transportedFairProportion_splitProportionalShare {𝒮 : Finset (Sym2 (Finset X))}
    (h𝒮 : IsSplitSystem 𝒮) (lam : Sym2 (Finset X) → ℝ) :
    transportedFairProportion 𝒮 splitProportionalShare lam = shapleyFormula (splitPDGame 𝒮 lam) ∧
      ∀ x, shapleyFormula (splitPDGame 𝒮 lam) x =
        ∑ A ∈ splitClusters 𝒮 with x ∈ A,
          (Aᶜ.card : ℝ) / (Fintype.card X * A.card) * lam s(A, Aᶜ) := by
  have hformula : ∀ x, shapleyFormula (splitPDGame 𝒮 lam) x =
      ∑ A ∈ splitClusters 𝒮 with x ∈ A,
        (Aᶜ.card : ℝ) / (Fintype.card X * A.card) * lam s(A, Aᶜ) := by
    intro x
    have hX : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
    have hXr : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
    have huniv : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.2 ⟨x⟩
    rw [splitPDGame_eq h𝒮, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, shapleyFormula_intersectionGame huniv, smul_eq_mul, Finset.card_univ,
      ite_eq_left (Finset.mem_univ x), ← sum_splitClusters_ite_mem h𝒮 lam x,
      Finset.sum_filter, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAne : A.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => empty_notMem_splitClusters h𝒮 (h ▸ hA)
    have hAr : (A.card : ℝ) ≠ 0 := by exact_mod_cast hAne.card_pos.ne'
    rw [map_smul, Pi.smul_apply, shapleyFormula_intersectionGame hAne, smul_eq_mul]
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]
      field_simp
    · simp only [hx, ↓reduceIte]
      ring
  refine ⟨funext fun x => ?_, hformula⟩
  rw [hformula]
  change fairProportion (splitClusters 𝒮) (splitProportionalShare lam) x = _
  rw [fairProportion_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  change (Aᶜ.card : ℝ) / Fintype.card X * lam s(A, Aᶜ) / A.card = _
  ring

/-- **The two transported indices differ.** For `X = {a, b, c}`, here `Fin 3` with `a = 0`, and
the split system with the single split `{a}|{b, c}` of weight `1`, the fair proportion index
transported by the equal-share map `τ₁` (`transportedFairProportion`, `splitEqualShare`) is
`(1/2, 1/4, 1/4)`, and the one transported by the proportional map `τ₂`
(`splitProportionalShare`) is `(2/3, 1/6, 1/6)`.

Source: derived here. -/
theorem transportedFairProportion_fin_three :
    transportedFairProportion {s({0}, {0}ᶜ)} splitEqualShare (fun _ => 1) =
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∧
      transportedFairProportion {s({0}, {0}ᶜ)} splitProportionalShare (fun _ => 1) =
        (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) := by
  have hC : splitClusters ({s({0}, {0}ᶜ)} : Finset (Sym2 (Finset (Fin 3)))) = {{0}, {1, 2}} := by
    decide
  have hc : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hc' : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
  · change fairProportion (splitClusters _) _ x = _
    rw [fairProportion_apply, hC]
    fin_cases x <;>
      simp [splitEqualShare, splitProportionalShare, hc, hc', Finset.filter_insert,
        Finset.filter_singleton] <;> norm_num

end Splits

end Domains.Biology.Phylogenetics.FairProportionShapley
