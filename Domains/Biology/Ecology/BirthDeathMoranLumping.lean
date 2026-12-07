/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Lumping the birth-death Moran process along a partition of the vertices

Let the vertices of a finite simple graph `G` be sorted into classes by a map `cls : V → C`, so
that two distinct vertices are adjacent exactly when their classes are related by `A`, and every
vertex of class `c` has degree `d c`. Under the birth-death Moran process of `BirthDeathMoran`,
with fitness `α c` for a mutant and `β c` for a resident at a vertex of class `c`, a function of
the mutant set that depends only on the number `m c` of mutants in each class solves the
first-step equations exactly when it solves the equations of a chain on these class counts. On a
connected graph it is then the fixation probability.

## Main results

* `sum_cut_eq_lumpedCut`: the weighted change of a function of the class counts along the edges
  leaving a mutant set is the sum, over ordered pairs of related classes `(c, c')`, of
  `m c (s c' - m c')` times the change along one such edge, where `s c'` is the size of `c'`.
* `fixationProbFrom_eq_of_lumpedCut`: on a connected graph, with positive fitness values, a
  function of the class counts that is `0` with no mutant, `1` with no resident, and solves the
  equations on the class counts at every other vector of class counts is the fixation
  probability.

## Implementation notes

`classCount cls S` counts the mutants of `S` in each class, and `lumpedCut A s d α β ψ m` is the
weighted change of `ψ` at the class counts `m`, the sum over ordered pairs of classes `(c, c')`
with `A c c'` of `m c (s c' - m c') (α c / d c (ψ (m + e_{c'}) - ψ m) + β c' / d c'
(ψ (m - e_c) - ψ m))`. Adding a mutant in class `c'` or removing one in class `c` changes the
class counts by the unit vector `e_{c'}` or `e_c`; the subtraction is in `ℕ`, and it is exact
wherever the factor `m c` is nonzero. The proof of `sum_cut_eq_lumpedCut` evaluates the dispersal
weights of `BirthDeathMoran` on an edge leaving the mutant set from the classes of its two ends,
with the degrees computed from the adjacency of the classes and their sizes, and sums over the
vertices class by class with `Finset.sum_fiberwise`; `fixationProbFrom_eq_of_lumpedCut` combines
it with `BirthDeathMoran.sum_transitionMatrix_mul_eq_of_sum_cut` and
`BirthDeathMoran.fixationProbFrom_eq_of_harmonic`.

`classCount` and `lumpedCut` are undocumented parts of the statements. Supporting public lemmas:
`fixationProb_eq_of_lumpedCut`, the fixation probability of a single mutant at a uniformly random
vertex; `lumpedCut_comp_equiv`, the invariance of the equations under a permutation of the classes
that preserves `A`, the sizes, the degrees and the fitness values; and `lumpedCut_const_mul`, their
linearity in `ψ`.

## References

The birth-death Moran process and its first-step equations are those of `BirthDeathMoran`
(K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, *The Moran process on 2-chromatic graphs*,
PLoS Comput. Biol. 16 (2020) e1008402); the lumping is derived here.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.BirthDeathMoranLumping

open Domains.Biology.Ecology.BirthDeathMoran

variable {V C : Type*}

-- The number of vertices of `S` in each class.
def classCount [DecidableEq C] (cls : V → C) (S : Finset V) (c : C) : ℕ := #{v ∈ S | cls v = c}

-- The weighted change of `ψ` at the class counts `m` along the edges leaving a mutant set.
noncomputable def lumpedCut [Fintype C] [DecidableEq C] (A : C → C → Prop) [DecidableRel A]
    (s d : C → ℕ) (α β : C → ℝ)
    (ψ : (C → ℕ) → ℝ) (m : C → ℕ) : ℝ :=
  ∑ c, ∑ c', if A c c' then (m c : ℝ) * ((s c' : ℝ) - m c') *
    (α c / d c * (ψ (m + Pi.single c' 1) - ψ m) + β c' / d c' * (ψ (m - Pi.single c 1) - ψ m))
    else 0

section ClassCount

variable (cls : V → C)

private theorem classCount_insert [DecidableEq V] [DecidableEq C] {S : Finset V} {v : V}
    (hv : v ∉ S) :
    classCount cls (insert v S) = classCount cls S + Pi.single (cls v) 1 := by
  funext c
  simp only [classCount, filter_insert, Pi.add_apply, Pi.single_apply]
  by_cases h : cls v = c
  · simp only [h, ↓reduceIte]
    rw [card_insert_of_notMem (fun hm => hv (mem_filter.1 hm).1)]
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]

private theorem classCount_erase [DecidableEq V] [DecidableEq C] {S : Finset V} {u : V}
    (hu : u ∈ S) :
    classCount cls (S.erase u) = classCount cls S - Pi.single (cls u) 1 := by
  funext c
  simp only [classCount, filter_erase, Pi.sub_apply, Pi.single_apply]
  by_cases h : cls u = c
  · rw [card_erase_of_mem (mem_filter.2 ⟨hu, h⟩)]
    simp [h]
  · rw [erase_eq_of_notMem (show u ∉ ({v ∈ S | cls v = c} : Finset V) by simp [h])]
    simp only [Ne.symm h, ↓reduceIte, Nat.sub_zero]

private theorem classCount_singleton [DecidableEq C] (v : V) :
    classCount cls {v} = Pi.single (cls v) 1 := by
  classical
  rw [← insert_empty_eq v, classCount_insert cls (notMem_empty v)]
  funext c
  simp [classCount]

private theorem classCount_le [Fintype V] [DecidableEq C] (S : Finset V) (c : C) :
    classCount cls S c ≤ classCount cls univ c :=
  card_le_card (filter_subset_filter _ (subset_univ S))

private theorem eq_empty_of_classCount_eq_zero [DecidableEq C] {S : Finset V}
    (h : classCount cls S = 0) : S = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  have h1 := congrFun h (cls v)
  simp only [classCount, Pi.zero_apply, card_eq_zero, filter_eq_empty_iff] at h1
  exact h1 hv rfl

private theorem eq_univ_of_classCount_eq [Fintype V] [DecidableEq C] {S : Finset V}
    (h : classCount cls S = classCount cls univ) : S = univ := by
  refine eq_univ_of_forall fun v => ?_
  have hc := congrFun h (cls v)
  have hsub : ({w ∈ S | cls w = cls v} : Finset V) ⊆ ({w ∈ univ | cls w = cls v} : Finset V) :=
    filter_subset_filter _ (subset_univ S)
  have heq := eq_of_subset_of_card_le hsub hc.ge
  have hv : v ∈ ({w ∈ univ | cls w = cls v} : Finset V) := by simp
  rw [← heq] at hv
  exact (mem_filter.1 hv).1

private theorem sum_comp_eq_sum_classCount [Fintype C] [DecidableEq C] (T : Finset V) (f : C → ℝ) :
    ∑ v ∈ T, f (cls v) = ∑ c, (classCount cls T c : ℝ) * f c := by
  rw [← sum_fiberwise T cls (fun v => f (cls v))]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
  rfl

-- The vertices of class `c` outside `S` number `classCount cls univ c - classCount cls S c`.
private theorem card_sdiff_filter [Fintype V] [DecidableEq V] [DecidableEq C] (S : Finset V)
    (c : C) :
    (#{v ∈ univ \ S | cls v = c} : ℝ) = classCount cls univ c - classCount cls S c := by
  have hsub : ({v ∈ S | cls v = c} : Finset V) ⊆ ({v ∈ univ | cls v = c} : Finset V) :=
    filter_subset_filter _ (subset_univ S)
  have hset : ({v ∈ univ \ S | cls v = c} : Finset V) =
      ({v ∈ univ | cls v = c} : Finset V) \ {v ∈ S | cls v = c} := by
    ext v
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [hset, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rfl

end ClassCount

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (cls : V → C) (A : C → C → Prop) [DecidableRel A]

omit [DecidableEq V] in
-- The degree of a vertex from the adjacency of the classes and their sizes.
private theorem degree_eq_sum_classCount (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ A (cls u) (cls v)))
    (u : V) : G.degree u = ∑ c, if A (cls u) c then
      classCount cls univ c - (if cls u = c then 1 else 0) else 0 := by
  classical
  rw [← G.card_neighborFinset_eq_degree u, G.neighborFinset_eq_filter,
    card_eq_sum_card_fiberwise (f := cls) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun c _ => ?_
  rw [filter_filter]
  by_cases hA : A (cls u) c
  · simp only [hA, ↓reduceIte]
    have hset : ({v ∈ univ | G.Adj u v ∧ cls v = c} : Finset V) =
        ({v ∈ univ | cls v = c} : Finset V).erase u := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hv, rfl⟩
        exact ⟨(G.ne_of_adj hv).symm, rfl⟩
      · rintro ⟨hvu, rfl⟩
        exact ⟨(hadj u v (Ne.symm hvu)).2 hA, rfl⟩
    rw [hset]
    by_cases hu : cls u = c
    · rw [card_erase_of_mem (by simp [hu])]
      simp only [hu, ↓reduceIte]
      rfl
    · rw [erase_eq_of_notMem (by simp [hu])]
      simp only [hu, ↓reduceIte, Nat.sub_zero]
      rfl
  · simp only [hA, ↓reduceIte]
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro v - ⟨hv, rfl⟩
    exact hA ((hadj u v (G.ne_of_adj hv)).1 hv)

variable (d : C → ℕ) (α β : C → ℝ)

omit [Fintype C] [DecidableEq C] in
-- On an edge from a mutant at `u` to a resident at `v`, the dispersal weight is read off the
-- classes of `u` and `v`.
private theorem dispersal_eq_ite (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ A (cls u) (cls v)))
    (hdeg : ∀ u, G.degree u = d (cls u)) {u v : V} (huv : u ≠ v) :
    dispersal G u v = if A (cls u) (cls v) then ((d (cls u) : ℕ) : ℝ)⁻¹ else 0 := by
  by_cases hA : A (cls u) (cls v)
  · simp only [hA, ↓reduceIte]
    rw [dispersal_of_adj ((hadj u v huv).2 hA), hdeg]
  · simp only [hA, ↓reduceIte]
    rw [dispersal_eq_zero huv (fun h => hA ((hadj u v huv).1 h))]

/-- **Lumping the birth-death Moran process along classes of vertices.** Let the vertices of a
finite simple graph `G` be sorted into classes by `cls : V → C`, with `s c` vertices in class `c`,
so that two distinct vertices `u` and `v` are adjacent exactly when `A (cls u) (cls v)`; then every
vertex of class `c` has `d c = ∑_{c'} [A c c'] (s c' - [c' = c])` neighbours. Let a mutant at a
vertex of class `c` have fitness `α c` and a resident `β c`, and let `ψ` be a function of the
numbers `m c` of mutants of `S` in each class `c`. Then the sum, over the mutants `u ∈ S` and
residents `v ∉ S`, of `α (cls u)` times the dispersal weight from `u` to `v` times the change of
`ψ` when `v` becomes a mutant, plus `β (cls v)` times the dispersal weight from `v` to `u` times
the change of `ψ` when `u` becomes a resident, is the sum over the ordered pairs of classes
`(c, c')` with `A c c'` of
`m c (s c' - m c') (α c / d c (ψ (m + e_{c'}) - ψ m) + β c' / d c' (ψ (m - e_c) - ψ m))`, where
`e_c` is the count vector of one vertex in class `c`.

Source: derived here, for the birth-death Moran process of K. Kaveh, A. McAvoy, K. Chatterjee
and M. A. Nowak, PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eq. (22). -/
theorem sum_cut_eq_lumpedCut (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ A (cls u) (cls v)))
    (hd : ∀ c, d c = ∑ c', if A c c' then classCount cls univ c' - (if c = c' then 1 else 0) else 0)
    (ψ : (C → ℕ) → ℝ) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ univ \ S, (α (cls u) * dispersal G u v *
        (ψ (classCount cls (insert v S)) - ψ (classCount cls S)) +
      β (cls v) * dispersal G v u * (ψ (classCount cls (S.erase u)) - ψ (classCount cls S))) =
    lumpedCut A (classCount cls univ) d α β ψ (classCount cls S) := by
  have hdeg : ∀ u, G.degree u = d (cls u) := fun u => by
    rw [degree_eq_sum_classCount G cls A hadj u, hd]
  set m := classCount cls S with hm
  -- the contribution of an edge depends only on the classes of its two ends
  let F : C → C → ℝ := fun c c' => if A c c' then
    α c / d c * (ψ (m + Pi.single c' 1) - ψ m) + β c' / d c' * (ψ (m - Pi.single c 1) - ψ m)
    else 0
  have key : ∀ u ∈ S, ∀ v ∈ univ \ S, (α (cls u) * dispersal G u v *
        (ψ (classCount cls (insert v S)) - ψ m) +
      β (cls v) * dispersal G v u * (ψ (classCount cls (S.erase u)) - ψ m)) =
      F (cls u) (cls v) := by
    intro u hu v hv
    have hvS : v ∉ S := (mem_sdiff.1 hv).2
    have huv : u ≠ v := fun h => hvS (h ▸ hu)
    have hadj' : ∀ x y, x ≠ y → (G.Adj x y ↔ A (cls y) (cls x)) := fun x y hxy => by
      rw [G.adj_comm, hadj y x (Ne.symm hxy)]
    rw [classCount_insert cls hvS, classCount_erase cls hu,
      dispersal_eq_ite G cls A d hadj hdeg huv]
    have h2 : dispersal G v u = if A (cls u) (cls v) then ((d (cls v) : ℕ) : ℝ)⁻¹ else 0 := by
      by_cases hA : A (cls u) (cls v)
      · simp only [hA, ↓reduceIte]
        rw [dispersal_of_adj ((hadj' v u (Ne.symm huv)).2 hA), hdeg]
      · simp only [hA, ↓reduceIte]
        rw [dispersal_eq_zero (Ne.symm huv) (fun h => hA ((hadj' v u (Ne.symm huv)).1 h))]
    rw [h2]
    simp only [F]
    split_ifs <;> ring
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => key u hu v hv]
  -- sum class by class
  simp_rw [sum_comp_eq_sum_classCount cls (univ \ S) (F _),
    sum_comp_eq_sum_classCount cls S (fun c => ∑ c', (classCount cls (univ \ S) c' : ℝ) * F c c')]
  unfold lumpedCut
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  have hc' : (classCount cls (univ \ S) c' : ℝ) = classCount cls univ c' - m c' :=
    card_sdiff_filter cls S c'
  rw [hc']
  simp only [F]
  split_ifs <;> ring

omit [DecidableRel A] in
variable {G cls A d α β} [DecidableRel A] in
/-- **The fixation probability from equations on class counts.** Let the vertices of a connected
finite simple graph `G` be sorted into classes by `cls : V → C`, with `s c` vertices in class `c`,
so that two distinct vertices `u` and `v` are adjacent exactly when `A (cls u) (cls v)`, and let
`d c = ∑_{c'} [A c c'] (s c' - [c' = c])` be the degree of the vertices of class `c`. Let a mutant
at a vertex of class `c` have fitness `α c > 0` and a resident `β c > 0`. Let `ψ` be a function of
the class counts `m` with `ψ 0 = 0` and `ψ s = 1` such that, at every `m ≤ s` other than `0` and
`s`, the sum over the ordered pairs of classes `(c, c')` with `A c c'` of
`m c (s c' - m c') (α c / d c (ψ (m + e_{c'}) - ψ m) + β c' / d c' (ψ (m - e_c) - ψ m))` vanishes,
where `e_c` is the count vector of one vertex in class `c`. Then the fixation probability of the
birth-death Moran process from every mutant set `S` is `ψ` at the class counts of `S`.

Source: derived here, for the fixation probability of K. Kaveh, A. McAvoy, K. Chatterjee and
M. A. Nowak, PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eqs. (15)–(16). -/
theorem fixationProbFrom_eq_of_lumpedCut (hG : G.Connected)
    (hα : ∀ c, 0 < α c) (hβ : ∀ c, 0 < β c)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ A (cls u) (cls v)))
    (hd : ∀ c, d c = ∑ c', if A c c' then classCount cls univ c' - (if c = c' then 1 else 0) else 0)
    {ψ : (C → ℕ) → ℝ} (h0 : ψ 0 = 0) (h1 : ψ (classCount cls univ) = 1)
    (hψ : ∀ m, m ≤ classCount cls univ → m ≠ 0 → m ≠ classCount cls univ →
      lumpedCut A (classCount cls univ) d α β ψ m = 0)
    (S : Finset V) :
    BirthDeathMoran.fixationProbFrom G (fun u => α (cls u)) (fun u => β (cls u)) S =
      ψ (classCount cls S) := by
  have : Nonempty V := hG.nonempty
  have h0' : ψ (classCount cls ∅) = 0 := by
    have : classCount cls (∅ : Finset V) = 0 := by funext c; simp [classCount]
    rw [this, h0]
  refine fixationProbFrom_eq_of_harmonic hG (fun v => hα _) (fun v => hβ _)
    (φ := fun T => ψ (classCount cls T)) h0' h1 (fun T hT0 hTU => ?_) S
  have hT := hψ (classCount cls T) (fun c => classCount_le cls T c)
    (fun h => hT0 (eq_empty_of_classCount_eq_zero cls h))
    (fun h => hTU (eq_univ_of_classCount_eq cls h))
  have hcut := (sum_cut_eq_lumpedCut G cls A d α β hadj hd ψ T).trans hT
  exact (sum_transitionMatrix_mul_eq_of_sum_cut (G := G) (a := fun u => α (cls u))
    (b := fun u => β (cls u)) (fun v => hα (cls v)) (fun v => hβ (cls v)) T
    (fun T => ψ (classCount cls T)) hcut).symm

omit [DecidableRel A] in
variable {G cls A d α β} [DecidableRel A] in
-- The fixation probability of a single mutant at a uniformly random vertex, under the hypotheses
-- of `fixationProbFrom_eq_of_lumpedCut`.
theorem fixationProb_eq_of_lumpedCut (hG : G.Connected)
    (hα : ∀ c, 0 < α c) (hβ : ∀ c, 0 < β c)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ A (cls u) (cls v)))
    (hd : ∀ c, d c = ∑ c', if A c c' then classCount cls univ c' - (if c = c' then 1 else 0) else 0)
    {ψ : (C → ℕ) → ℝ} (h0 : ψ 0 = 0) (h1 : ψ (classCount cls univ) = 1)
    (hψ : ∀ m, m ≤ classCount cls univ → m ≠ 0 → m ≠ classCount cls univ →
      lumpedCut A (classCount cls univ) d α β ψ m = 0) :
    BirthDeathMoran.fixationProb G (fun u => α (cls u)) (fun u => β (cls u)) =
      (∑ c, (classCount cls univ c : ℝ) * ψ (Pi.single c 1)) / Fintype.card V := by
  rw [BirthDeathMoran.fixationProb]
  simp_rw [fixationProbFrom_eq_of_lumpedCut hG hα hβ hadj hd h0 h1 hψ, classCount_singleton]
  rw [sum_comp_eq_sum_classCount cls univ (fun c => ψ (Pi.single c 1))]

omit [Fintype V] [DecidableEq V] in
variable {A d α β} in
-- The equations on class counts are invariant under a permutation `σ` of the classes that
-- preserves `A`, `s`, `d`, `α` and `β`, for a function `ψ` of the class counts invariant under it.
theorem lumpedCut_comp_equiv {s : C → ℕ} {ψ : (C → ℕ) → ℝ} (σ : C ≃ C)
    (hA : ∀ c c', A (σ c) (σ c') ↔ A c c') (hs : ∀ c, s (σ c) = s c)
    (hd : ∀ c, d (σ c) = d c) (hα : ∀ c, α (σ c) = α c) (hβ : ∀ c, β (σ c) = β c)
    (hψ : ∀ m, ψ (m ∘ σ) = ψ m) (m : C → ℕ) :
    lumpedCut A s d α β ψ (m ∘ σ) = lumpedCut A s d α β ψ m := by
  have hadd : ∀ c', m ∘ σ + Pi.single c' 1 = (m + Pi.single (σ c') 1) ∘ σ := fun c' => by
    funext x
    simp [Pi.single_apply, σ.apply_eq_iff_eq]
  have hsub : ∀ c, m ∘ σ - Pi.single c 1 = (m - Pi.single (σ c) 1) ∘ σ := fun c => by
    funext x
    simp [Pi.single_apply, σ.apply_eq_iff_eq]
  unfold lumpedCut
  conv_rhs => rw [← σ.sum_comp]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← σ.sum_comp]
  refine sum_congr rfl fun c' _ => ?_
  simp only [Function.comp_apply, hadd, hsub, hψ, hA, hs, hd, hα, hβ]

omit [Fintype V] [DecidableEq V] in
variable {A d α β} in
-- The equations on class counts are linear in `ψ`.
theorem lumpedCut_const_mul {s : C → ℕ} (κ : ℝ) (ψ : (C → ℕ) → ℝ) (m : C → ℕ) :
    lumpedCut A s d α β (fun m => κ * ψ m) m = κ * lumpedCut A s d α β ψ m := by
  unfold lumpedCut
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  split_ifs <;> ring

end Domains.Biology.Ecology.BirthDeathMoranLumping
