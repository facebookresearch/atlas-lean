/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Action
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Group.Pointwise

/-!
# Free subgroups, subgroups and a volume-counting criterion for polynomial growth

This file adds three results on the growth of groups, in terms of the growth function
`Group.Generators.growth` and the predicate `Group.Generators.HasPolynomialGrowth`.

* A group containing a free subgroup of rank two has no generating family of polynomial growth
  (`Group.Generators.not_hasPolynomialGrowth_of_injective_freeGroup`); in particular a free group
  on at least two generators does not have polynomial growth
  (`FreeGroup.not_hasPolynomialGrowth`). The proof counts the `2 ^ n` reduced positive words of
  length `n` in two letters (`Group.Generators.two_pow_le_growth_mul_of_injective_freeGroup`).
* Polynomial growth, with its degree, passes along injective homomorphisms from finitely generated
  groups, in particular to finitely generated subgroups
  (`Group.Generators.exists_growth_le_of_injective`,
  `Group.Generators.HasPolynomialGrowth.of_injective`,
  `Group.Generators.HasPolynomialGrowth.subgroup`).
* A volume-counting criterion: let `G` act on a measurable space by measurable maps preserving a
  measure, and let `P` be a generating family of `G`. If a measurable set `B` of positive measure
  has pairwise disjoint translates, and the union of its translates by the elements of word length
  at most `n` has measure at most `C (n + 1) ^ d` for every `n`, then `P` has polynomial growth of
  degree at most `d` (`Group.Generators.exists_growth_le_of_disjoint_smul`,
  `Group.Generators.hasPolynomialGrowth_of_disjoint_smul`). This is the counting step in Milnor's
  theorem that every finitely generated subgroup of the fundamental group of a complete
  `n`-dimensional Riemannian manifold of nonnegative Ricci curvature has polynomial growth of
  degree at most `n`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Exercise 12.31 (free groups of rank
  two do not have polynomial growth) and the counting step of Problem 12-11, used in the proof of
  Milnor's theorem (Theorem 12.29).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Pointwise

namespace Group.Generators

variable {G ι κ : Type*} [Group G]

/-! ### Free subgroups of rank two -/

/-- The generating family of `FreeGroup (Fin 2)` by its two free generators. -/
private def freeGroupFinTwoGenerators : Generators (FreeGroup (Fin 2)) (Fin 2) :=
  ofFreeGroupHom (MonoidHom.id _) Function.surjective_id

/-- Let `P` be a generating family of a group `G` and `f : F₂ → G` an injective homomorphism from
the free group on two generators. Then there is `L : ℕ` such that `2 ^ n` is at most the number of
elements of `G` of word length at most `L n` with respect to `P`, for every `n`, provided these
balls are finite. -/
theorem two_pow_le_growth_mul_of_injective_freeGroup (P : Generators G ι)
    {f : FreeGroup (Fin 2) →* G} (hf : Function.Injective f) : ∃ L : ℕ, ∀ n,
      Finite {g : G // P.wordLength g ≤ L * n} → 2 ^ n ≤ P.growth (L * n) := by
  set Q := freeGroupFinTwoGenerators
  have wordProd_eq (w : List (Fin 2 × Bool)) : Q.wordProd w = FreeGroup.mk w := by
    simp [Q, freeGroupFinTwoGenerators, Group.Generators.wordProd]
  set L := max (P.wordLength (f (Q.val 0))) (P.wordLength (f (Q.val 1)))
  have hgen (i : Fin 2) : P.wordLength (f (Q.val i)) ≤ L := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨L, fun n hfin => ?_⟩
  let word (v : List.Vector (Fin 2) n) : List (Fin 2 × Bool) := v.1.map fun i => (i, true)
  have reduced (v : List.Vector (Fin 2) n) : FreeGroup.IsReduced (word v) := by
    simp only [FreeGroup.IsReduced, word, List.isChain_map]
    exact List.isChain_iff_forall_rel_of_append_cons_cons.mpr (by intros; trivial)
  let intoBall (v : List.Vector (Fin 2) n) : {g : G // P.wordLength g ≤ L * n} :=
    ⟨f (Q.wordProd (word v)), by
      simpa [word] using wordLength_map_wordProd_le_mul P Q f L hgen (word v)⟩
  have hinj : Function.Injective intoBall := by
    intro u v huv
    have he : Q.wordProd (word u) = Q.wordProd (word v) := hf (congrArg Subtype.val huv)
    rw [wordProd_eq, wordProd_eq] at he
    have hw : word u = word v := by
      simpa only [FreeGroup.toWord_mk, (reduced u).reduce_eq, (reduced v).reduce_eq] using
        congrArg FreeGroup.toWord he
    apply Subtype.ext
    simpa [word, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hw
  calc 2 ^ n = Nat.card (List.Vector (Fin 2) n) := by simp [Nat.card_eq_fintype_card]
    _ ≤ P.growth (L * n) := Nat.card_le_card_of_injective intoBall hinj

/-- An exponential sequence is not bounded by a polynomial: there are no `C L d : ℕ` with
`2 ^ n ≤ C (L n + 1) ^ d` for every `n`. -/
private theorem not_two_pow_le (C L d : ℕ) : ¬ ∀ n : ℕ, 2 ^ n ≤ C * (L * n + 1) ^ d := by
  intro h
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  set K : ℝ := C * (L + 1) ^ d * 2 ^ d
  have hK : 0 < K + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d / 2 ^ n < 1 / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
  have h1 : (2 : ℝ) ^ n ≤ C * (L * n + 1) ^ d := by exact_mod_cast h n
  have h2 : (L * n + 1 : ℝ) ≤ (L + 1) * 2 * n := by nlinarith
  have h3 : (C : ℝ) * (L * n + 1) ^ d ≤ K * (n : ℝ) ^ d := by
    calc (C : ℝ) * (L * n + 1) ^ d ≤ C * ((L + 1) * 2 * n) ^ d := by gcongr
      _ = K * (n : ℝ) ^ d := by simp only [K]; rw [mul_pow, mul_pow]; ring
  have h4 : (2 : ℝ) ^ n ≤ K * (n : ℝ) ^ d := h1.trans h3
  have h5 := hn.1
  rw [div_lt_div_iff₀ (by positivity) hK, one_mul] at h5
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n, pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) d]

/-- **Groups with a free subgroup of rank two do not have polynomial growth.** Let `G` be a group
admitting an injective homomorphism from the free group on two generators. Then no generating
family of `G` has polynomial growth. -/
theorem not_hasPolynomialGrowth_of_injective_freeGroup (P : Generators G ι)
    {f : FreeGroup (Fin 2) →* G} (hf : Function.Injective f) : ¬ P.HasPolynomialGrowth := by
  rintro ⟨hfin, C, d, hCd⟩
  obtain ⟨L, hL⟩ := two_pow_le_growth_mul_of_injective_freeGroup P hf
  exact not_two_pow_le C L d fun n => (hL n (hfin _)).trans (hCd _)

end Group.Generators

/-- **Free groups of rank at least two do not have polynomial growth.** If `α` has two distinct
elements, then no generating family of the free group on `α` has polynomial growth. -/
theorem FreeGroup.not_hasPolynomialGrowth {α ι : Type*} {a b : α} (hab : a ≠ b)
    (P : Group.Generators (FreeGroup α) ι) : ¬ P.HasPolynomialGrowth := by
  let e : Fin 2 → α := ![a, b]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, eq_comm]
  exact P.not_hasPolynomialGrowth_of_injective_freeGroup (FreeGroup.map_injective he)

namespace Group.Generators

variable {G ι κ : Type*} [Group G]

/-! ### Subgroups -/

/-- **Growth along injective homomorphisms.** Let `φ : H → G` be an injective homomorphism, `Q` a
finite generating family of `H` and `P` a generating family of `G` whose word balls are finite. If
the growth function of `P` satisfies `γ_P(n) ≤ C (n + 1) ^ d` for every `n`, then there is a
constant `C'` with `γ_Q(n) ≤ C' (n + 1) ^ d` for every `n`: the bound of degree `d` passes to
`Q`. -/
theorem exists_growth_le_of_injective {H : Type*} [Group H] [Finite κ] (P : Generators G ι)
    (Q : Generators H κ) {φ : H →* G} (hφ : Function.Injective φ)
    (hfin : ∀ n, Finite {g : G // P.wordLength g ≤ n}) {C d : ℕ}
    (hCd : ∀ n, P.growth n ≤ C * (n + 1) ^ d) : ∃ C' : ℕ, ∀ n, Q.growth n ≤ C' * (n + 1) ^ d := by
  obtain ⟨K, hK⟩ := exists_wordLength_le_mul_of_monoidHom P Q φ
  have hinj : ∀ n, Function.Injective fun h : {h : H // Q.wordLength h ≤ n} =>
      (⟨φ h.1, (hK h.1).trans (Nat.mul_le_mul_left K h.2)⟩ : {g : G // P.wordLength g ≤ K * n}) :=
    fun n a b hab => Subtype.ext (hφ (congrArg Subtype.val hab))
  refine ⟨C * (K + 1) ^ d, fun n => ?_⟩
  have := hfin (K * n)
  have h2 : K * n + 1 ≤ (K + 1) * (n + 1) := by nlinarith
  calc Q.growth n ≤ P.growth (K * n) := Nat.card_le_card_of_injective _ (hinj n)
    _ ≤ C * (K * n + 1) ^ d := hCd _
    _ ≤ C * ((K + 1) * (n + 1)) ^ d := by gcongr
    _ = C * (K + 1) ^ d * (n + 1) ^ d := by rw [mul_pow]; ring

/-- **Polynomial growth passes along injective homomorphisms.** Let `φ : H → G` be an injective
homomorphism and `Q` a finite generating family of `H`. If some generating family `P` of `G` has
polynomial growth, then `Q` has polynomial growth. -/
theorem HasPolynomialGrowth.of_injective {H : Type*} [Group H] [Finite κ] {P : Generators G ι}
    (Q : Generators H κ) {φ : H →* G} (hφ : Function.Injective φ) (hP : P.HasPolynomialGrowth) :
    Q.HasPolynomialGrowth := by
  obtain ⟨hfin, C, d, hCd⟩ := hP
  obtain ⟨C', hC'⟩ := exists_growth_le_of_injective P Q hφ hfin hCd
  exact ⟨finite_wordLength_le Q, C', d, hC'⟩

/-- **Polynomial growth passes to finitely generated subgroups.** Let `H` be a subgroup of `G`
and `Q` a finite generating family of `H`. If some generating family `P` of `G` has polynomial
growth, then `Q` has polynomial growth. -/
theorem HasPolynomialGrowth.subgroup [Finite κ] {P : Generators G ι} {H : Subgroup G}
    (Q : Generators H κ) (hP : P.HasPolynomialGrowth) : Q.HasPolynomialGrowth :=
  hP.of_injective Q H.subtype_injective

/-! ### A volume-counting criterion -/

variable {X : Type*} [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- Under the hypotheses of the volume-counting criterion, every finite set `s` of elements of
word length at most `n` satisfies `|s| μ(B) ≤ C (n + 1) ^ d`. -/
private theorem card_mul_measure_le (P : Generators G ι) {μ : Measure X}
    [SMulInvariantMeasure G X μ] {B : Set X} (hB : MeasurableSet B) {C : ℝ≥0} {d : ℕ}
    (hdisj : Pairwise (Disjoint on fun g : G => g • B))
    (hbound : ∀ n : ℕ, μ (⋃ g ∈ {g : G | P.wordLength g ≤ n}, g • B) ≤ C * (n + 1) ^ d)
    (n : ℕ) (s : Finset G) (hs : ∀ g ∈ s, P.wordLength g ≤ n) :
    (s.card : ℝ≥0∞) * μ B ≤ C * (n + 1) ^ d := by
  have hsum : (s.card : ℝ≥0∞) * μ B = μ (⋃ g ∈ s, g • B) := by
    rw [measure_biUnion_finset (hdisj.set_pairwise _) (fun g _ => hB.const_smul g)]
    simp [measure_smul]
  rw [hsum]
  refine (measure_mono fun x hx => ?_).trans (hbound n)
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨g, hg, hx⟩ := hx
  exact ⟨g, hs g hg, hx⟩

/-- **Volume counting bounds the growth function.** Let `G` act on a measurable space `X` by
measurable maps preserving a measure `μ`, and let `P` be a generating family of `G`. Let `B ⊆ X` be
a measurable set of positive measure whose translates `g • B`, `g ∈ G`, are pairwise disjoint, and
suppose that for every `n` the union of the translates `g • B` with `g` of word length at most `n`
has measure at most `C (n + 1) ^ d`, for some `C : ℝ≥0` and `d : ℕ`. Then every word ball of `P` is
finite, and there is a natural number `K` with `γ_P(n) ≤ K (n + 1) ^ d` for every `n`. -/
theorem exists_growth_le_of_disjoint_smul (P : Generators G ι) {μ : Measure X}
    [SMulInvariantMeasure G X μ] {B : Set X} (hB : MeasurableSet B) (hB0 : μ B ≠ 0) {C : ℝ≥0}
    {d : ℕ} (hdisj : Pairwise (Disjoint on fun g : G => g • B))
    (hbound : ∀ n : ℕ, μ (⋃ g ∈ {g : G | P.wordLength g ≤ n}, g • B) ≤ C * (n + 1) ^ d) :
    (∀ n, Finite {g : G // P.wordLength g ≤ n}) ∧ ∃ K : ℕ, ∀ n, P.growth n ≤ K * (n + 1) ^ d := by
  classical
  have hcount := card_mul_measure_le P hB hdisj hbound
  -- `μ B` is finite
  have hBtop : μ B ≠ ∞ := by
    have h := hcount 0 {1} (by simp)
    refine ne_top_of_le_ne_top ?_ (by simpa using h)
    simp
  set m : ℝ≥0 := (μ B).toNNReal with hm
  have hm0 : (m : ℝ≥0∞) = μ B := ENNReal.coe_toNNReal hBtop
  have hmpos : 0 < m := by
    rw [hm]; exact ENNReal.toNNReal_pos hB0 hBtop
  have hcard : ∀ n (s : Finset G), (∀ g ∈ s, P.wordLength g ≤ n) →
      (s.card : ℝ≥0) ≤ C / m * (n + 1) ^ d := fun n s hs => by
    have h := hcount n s hs
    rw [← hm0] at h
    have h' : (s.card : ℝ≥0) * m ≤ C * (n + 1) ^ d := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
    exact h'
  -- the word balls are finite
  have hfin : ∀ n, {g : G | P.wordLength g ≤ n}.Finite := by
    intro n
    by_contra hinf
    obtain ⟨s, hs, hsc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈C / m * (n + 1) ^ d⌉₊ + 1)
    have h := hcard n s fun g hg => hs hg
    rw [hsc] at h
    push_cast at h
    exact (lt_add_one _).not_ge (h.trans (Nat.le_ceil (C / m * ((n : ℝ≥0) + 1) ^ d)))
  refine ⟨fun n => (hfin n).to_subtype, ⌈(C / m : ℝ≥0)⌉₊, fun n => ?_⟩
  set s := (hfin n).toFinset
  have hgrowth : P.growth n = s.card := by
    change Nat.card {g : G | P.wordLength g ≤ n} = s.card
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin n)]
  have hs := hcard n s fun g hg => by simpa [s] using hg
  rw [hgrowth]
  have : (s.card : ℝ≥0) ≤ (⌈(C / m : ℝ≥0)⌉₊ * (n + 1) ^ d : ℕ) := by
    push_cast
    exact hs.trans (by gcongr; exact Nat.le_ceil _)
  exact_mod_cast this

/-- **A volume-counting criterion for polynomial growth.** Let `G` act on a measurable space `X`
by measurable maps preserving a measure `μ`, and let `P` be a generating family of `G`. Let
`B ⊆ X` be a measurable set of positive measure whose translates `g • B`, `g ∈ G`, are pairwise
disjoint, and suppose that for every `n` the union of the translates `g • B` with `g` of word length
at most `n` has measure at most `C (n + 1) ^ d`, for some `C : ℝ≥0` and `d : ℕ`. Then `P` has
polynomial growth. -/
theorem hasPolynomialGrowth_of_disjoint_smul (P : Generators G ι) {μ : Measure X}
    [SMulInvariantMeasure G X μ] {B : Set X} (hB : MeasurableSet B) (hB0 : μ B ≠ 0) {C : ℝ≥0}
    {d : ℕ} (hdisj : Pairwise (Disjoint on fun g : G => g • B))
    (hbound : ∀ n : ℕ, μ (⋃ g ∈ {g : G | P.wordLength g ≤ n}, g • B) ≤ C * (n + 1) ^ d) :
    P.HasPolynomialGrowth :=
  let ⟨hfin, K, hK⟩ := exists_growth_le_of_disjoint_smul P hB hB0 hdisj hbound
  ⟨hfin, K, d, hK⟩

end Group.Generators
