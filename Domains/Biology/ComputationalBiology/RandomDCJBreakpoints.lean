/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Expected breakpoints after random DCJ operations

The mechanistic DCJ model of Biller, Guéguen and Tannier. A genome on `2g` gene extremities, with
`a` observed adjacencies between consecutive genes, is completed to an augmented genome by a
telomeric vertex and a telomeric adjacency for each telomere and by fictional vertices matched two
by two. The augmented genome is a perfect matching of its vertices (`AugmentedGenome`, given by the
map sending each vertex to the vertex adjacent to it); on `2n` vertices it has `n` adjacencies
(`AugmentedGenome.card_adjacencies`). A double cut and join (DCJ, `AugmentedGenome.IsDCJ`) replaces
two distinct adjacencies `{A, B}` and `{C, D}` by `{A, C}` and `{B, D}` or by `{A, D}` and
`{B, C}`. Each augmented genome on `2n` vertices is one DCJ away from exactly `n (n - 1)` augmented
genomes (`AugmentedGenome.card_filter_isDCJ`), and each step of the model picks one of them
uniformly at random (`AugmentedGenome.dcjStep`), so that the genomes form a Markov chain on perfect
matchings (`AugmentedGenome.randomDCJLaw`). A breakpoint of `G` with respect to `H` is an observed
adjacency `{A, B}` of `G` such that `A` and `B` are not adjacent in `H` (`numBreakpoints`). The
binary-sequence coding uses sequences evolving by random single-site flips (`randomFlips`).

`expected_breakpoints_random_dcj` states Theorem 1 of the source,
`E[B_k] = a (2n - 2)/(2n - 1) (1 - (1 - 1/(n - 1) - 1/n)^k)`, the distance estimator obtained by
inverting it, and the Proposition on the binary-sequence coding. The proof follows the source: one
DCJ cuts a given adjacency with probability `2/n` and creates a given absent one with probability
`1/(n (n - 1))`, so the probability that an adjacency of `G` is absent after `k` DCJs satisfies a
linear recurrence, and linearity of expectation sums it over the `a` observed adjacencies. The DCJs
are counted through the ordered pairs `(a, c)` of vertices with `c` neither `a` nor its partner,
four for each DCJ (`AugmentedGenome.card_filter_dcj_eq`).

The approximations `N ≈ 4a` and `k_s ≈ 4ka/n` of the Proposition, and its remark that coding all
absent adjacencies as sites, or none, biases the distance (supported in the source by
simulations), are not stated.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, doi:10.1186/1471-2105-16-S14-S7,
sections "Genomes and DCJ", "Closed formula for the expected number of breakpoints" (Theorem 1,
Eqs. 1–3, and the distance estimator) and "A link with sequence evolution" (Eq. 4 and the
Proposition).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RandomDCJBreakpoints

open Finset

section Expect

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]

private theorem expect_pure (a : α) (f : α → ℝ) : (PMF.pure a).expect f = f a := by
  classical
  have := Fintype.ofFinite α
  rw [PMF.expect_eq_sum, sum_eq_single a]
  · simp
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

private theorem expect_bind [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
    (p : PMF α) (g : α → PMF β) (f : β → ℝ) :
    (p.bind g).expect f = p.expect fun a => (g a).expect f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [PMF.expect_eq_sum, PMF.toReal_bind_apply_of_fintype, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private theorem expect_uniformFinset (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (PMF.uniformFinset s hs).expect f = (∑ a ∈ s, f a) / s.card := by
  classical
  have := Fintype.ofFinite α
  rw [PMF.expect_eq_sum, ← sum_subset (subset_univ s), sum_div]
  · refine sum_congr rfl fun a ha => ?_
    rw [PMF.uniformFinset_apply_of_mem hs ha, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div]
  · intro a _ ha
    rw [PMF.uniformFinset_apply, ite_eq_right ha, ENNReal.toReal_zero, zero_mul]

private theorem expect_add_mul (p : PMF α) (x y : ℝ) (f : α → ℝ) :
    p.expect (fun a => x + y * f a) = x + y * p.expect f := by
  have := Fintype.ofFinite α
  rw [show (fun a => x + y * f a) = (fun _ => x) + fun a => y * f a from rfl, PMF.expect_add,
    PMF.expect_const, PMF.expect_const_mul]

end Expect

-- The solution of `A (k + 1) = p + r A k` with `A 0 = 0`.
private theorem linear_recurrence {p r c : ℝ} (hp : p = c * (1 - r)) {A : ℕ → ℝ} (h0 : A 0 = 0)
    (hs : ∀ k, A (k + 1) = p + r * A k) (k : ℕ) : A k = c * (1 - r ^ k) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, hp, pow_succ]
    ring

/-- **Augmented genome in the mechanistic DCJ model.** An augmented genome on the vertex set `V`
(gene extremities, telomeric vertices and fictional vertices) is a perfect matching of `V`, its
adjacencies. It is given by the map `partner` that sends each vertex to the vertex adjacent to it:
`partner (partner v) = v` and `partner v ≠ v` for every vertex `v`. Its adjacencies are the pairs
`{v, partner v}`.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Genomes and DCJ". -/
@[ext]
structure AugmentedGenome (V : Type*) where
  /-- `partner v` is the vertex adjacent to `v`. -/
  partner : V → V
  /-- The vertex adjacent to `partner v` is `v`. -/
  partner_partner : ∀ v, partner (partner v) = v
  /-- No vertex is adjacent to itself. -/
  partner_ne : ∀ v, partner v ≠ v

namespace AugmentedGenome

variable {V : Type*}

-- Augmented genomes on `V` are the involutions of `V` without fixed points.
def equivSubtype :
    AugmentedGenome V ≃ {f : V → V // (∀ v, f (f v) = v) ∧ ∀ v, f v ≠ v} where
  toFun G := ⟨G.partner, G.partner_partner, G.partner_ne⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype V] [DecidableEq V] : Fintype (AugmentedGenome V) :=
  Fintype.ofEquiv _ equivSubtype.symm

instance [Fintype V] [DecidableEq V] : DecidableEq (AugmentedGenome V) := fun G H =>
  decidable_of_iff (G.partner = H.partner) AugmentedGenome.ext_iff.symm

-- Every set of augmented genomes is an event.
instance : MeasurableSpace (AugmentedGenome V) := ⊤

instance : DiscreteMeasurableSpace (AugmentedGenome V) := ⟨fun _ => trivial⟩

variable (G : AugmentedGenome V)

theorem partner_injective : Function.Injective G.partner := fun x y h => by
  rw [← G.partner_partner x, h, G.partner_partner]

theorem partner_eq_comm {u v : V} : G.partner u = v ↔ G.partner v = u := by
  constructor <;> rintro rfl <;> exact G.partner_partner _

variable {G} in
theorem partner_ne_of_ne_partner {a c : V} (h : c ≠ G.partner a) : G.partner c ≠ a := fun e =>
  h (by rw [← e, G.partner_partner])

section Adjacencies

variable [Fintype V] [DecidableEq V]

-- The adjacencies of `G`: the pairs `{v, partner v}`.
def adjacencies : Finset (Sym2 V) :=
  univ.image fun v => s(v, G.partner v)

theorem mk_mem_adjacencies {u v : V} : s(u, v) ∈ G.adjacencies ↔ G.partner u = v := by
  simp only [adjacencies, mem_image, mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact G.partner_partner w
  · intro h
    exact ⟨u, Or.inl ⟨rfl, h⟩⟩

-- On `2n` vertices, an augmented genome has `n` adjacencies.
theorem card_adjacencies {n : ℕ} (hV : Fintype.card V = 2 * n) : G.adjacencies.card = n := by
  have h := card_eq_sum_card_image (fun v => s(v, G.partner v)) (univ : Finset V)
  have hfib : ∀ e ∈ univ.image (fun v => s(v, G.partner v)),
      (univ.filter fun v => s(v, G.partner v) = e).card = 2 := by
    intro e he
    obtain ⟨u, -, rfl⟩ := mem_image.1 he
    have e2 : (univ.filter fun v => s(v, G.partner v) = s(u, G.partner u)) = {u, G.partner u} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, G.partner_partner _⟩
    rw [e2, card_pair_eq_two_iff.2 (G.partner_ne u).symm]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ, hV] at h
  rw [adjacencies]
  omega

end Adjacencies

section DCJ

variable [DecidableEq V]

-- The vertex adjacent to `v` after the DCJ on `G` that joins `a` to `c` and the partner of `a`
-- to the partner of `c`.
def dcjPartner (a c v : V) : V :=
  if v = a then c
  else if v = c then a
  else if v = G.partner a then G.partner c
  else if v = G.partner c then G.partner a
  else G.partner v

variable {G} {a c : V}

theorem dcjPartner_left : G.dcjPartner a c a = c := by
  simp [dcjPartner]

theorem dcjPartner_right (h : c ≠ a) : G.dcjPartner a c c = a := by
  simp [dcjPartner, h]

theorem dcjPartner_partner_left (h : c ≠ a ∧ c ≠ G.partner a) :
    G.dcjPartner a c (G.partner a) = G.partner c := by
  simp [dcjPartner, G.partner_ne a, Ne.symm h.2]

theorem dcjPartner_partner_right (h : c ≠ a ∧ c ≠ G.partner a) :
    G.dcjPartner a c (G.partner c) = G.partner a := by
  simp [dcjPartner, partner_ne_of_ne_partner h.2, G.partner_ne c,
    G.partner_injective.ne h.1]

theorem dcjPartner_of_ne {v : V} (ha : v ≠ a) (hc : v ≠ c) (ha' : v ≠ G.partner a)
    (hc' : v ≠ G.partner c) : G.dcjPartner a c v = G.partner v := by
  simp [dcjPartner, ha, hc, ha', hc']

theorem dcjPartner_dcjPartner (h : c ≠ a ∧ c ≠ G.partner a) (v : V) :
    G.dcjPartner a c (G.dcjPartner a c v) = v := by
  by_cases ha : v = a
  · rw [ha, dcjPartner_left, dcjPartner_right h.1]
  by_cases hc : v = c
  · rw [hc, dcjPartner_right h.1, dcjPartner_left]
  by_cases ha' : v = G.partner a
  · rw [ha', dcjPartner_partner_left h, dcjPartner_partner_right h]
  by_cases hc' : v = G.partner c
  · rw [hc', dcjPartner_partner_right h, dcjPartner_partner_left h]
  rw [dcjPartner_of_ne ha hc ha' hc', dcjPartner_of_ne, G.partner_partner]
  · exact fun e => ha' (by rw [← e, G.partner_partner])
  · exact fun e => hc' (by rw [← e, G.partner_partner])
  · exact fun e => ha (G.partner_injective e)
  · exact fun e => hc (G.partner_injective e)

theorem dcjPartner_ne (h : c ≠ a ∧ c ≠ G.partner a) (v : V) : G.dcjPartner a c v ≠ v := by
  by_cases ha : v = a
  · rw [ha, dcjPartner_left]
    exact h.1
  by_cases hc : v = c
  · rw [hc, dcjPartner_right h.1]
    exact Ne.symm h.1
  by_cases ha' : v = G.partner a
  · rw [ha', dcjPartner_partner_left h]
    exact G.partner_injective.ne h.1
  by_cases hc' : v = G.partner c
  · rw [hc', dcjPartner_partner_right h]
    exact (G.partner_injective.ne h.1).symm
  rw [dcjPartner_of_ne ha hc ha' hc']
  exact G.partner_ne v

variable (G) in
-- The augmented genome after the DCJ on `G` that cuts the adjacencies `{a, a'}` and `{c, c'}`
-- (`a'` and `c'` the partners of `a` and `c`) and joins `a` to `c` and `a'` to `c'`. It is `G`
-- itself unless `c` is neither `a` nor `a'`.
def dcj (a c : V) : AugmentedGenome V :=
  if h : c ≠ a ∧ c ≠ G.partner a then
    ⟨G.dcjPartner a c, dcjPartner_dcjPartner h, dcjPartner_ne h⟩
  else G

theorem dcj_partner (h : c ≠ a ∧ c ≠ G.partner a) : (G.dcj a c).partner = G.dcjPartner a c := by
  unfold dcj
  split_ifs
  rfl

end DCJ

/-- **DCJ in the mechanistic DCJ model.** The augmented genome `H` is obtained from the augmented
genome `G` by a double cut and join (DCJ): there are two distinct adjacencies `{a, a'}` and
`{c, c'}` of `G`, where `a'` and `c'` are the partners of `a` and `c` in `G`, such that `H` joins
`a` to `c` and `a'` to `c'` and keeps the partner of every other vertex. Taking `c'` in place of `c`
gives the other way to rejoin the four vertices, by `{a, c'}` and `{a', c}`.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Genomes and DCJ". -/
def IsDCJ (G H : AugmentedGenome V) : Prop :=
  ∃ a c, c ≠ a ∧ c ≠ G.partner a ∧ H.partner a = c ∧ H.partner (G.partner a) = G.partner c ∧
    ∀ v, v ≠ a → v ≠ c → v ≠ G.partner a → v ≠ G.partner c → H.partner v = G.partner v

instance [Fintype V] [DecidableEq V] : DecidableRel (IsDCJ (V := V)) := fun G H => by
  unfold IsDCJ
  infer_instance

section DCJ

variable [DecidableEq V] {G}

theorem dcj_eq_of {H : AugmentedGenome V} {a c : V} (h : c ≠ a ∧ c ≠ G.partner a)
    (hac : H.partner a = c) (hac' : H.partner (G.partner a) = G.partner c)
    (hrest : ∀ v, v ≠ a → v ≠ c → v ≠ G.partner a → v ≠ G.partner c →
      H.partner v = G.partner v) : G.dcj a c = H := by
  ext v
  rw [dcj_partner h]
  by_cases ha : v = a
  · rw [ha, dcjPartner_left, hac]
  by_cases hc : v = c
  · rw [hc, dcjPartner_right h.1, ← hac, H.partner_partner]
  by_cases ha' : v = G.partner a
  · rw [ha', dcjPartner_partner_left h, hac']
  by_cases hc' : v = G.partner c
  · rw [hc', dcjPartner_partner_right h, ← hac', H.partner_partner]
  rw [dcjPartner_of_ne ha hc ha' hc', hrest v ha hc ha' hc']

theorem isDCJ_iff {H : AugmentedGenome V} :
    IsDCJ G H ↔ ∃ a c, c ≠ a ∧ c ≠ G.partner a ∧ G.dcj a c = H := by
  constructor
  · rintro ⟨a, c, h1, h2, hac, hac', hrest⟩
    exact ⟨a, c, h1, h2, dcj_eq_of ⟨h1, h2⟩ hac hac' hrest⟩
  · rintro ⟨a, c, h1, h2, rfl⟩
    refine ⟨a, c, h1, h2, ?_, ?_, fun v ha hc ha' hc' => ?_⟩
    · rw [dcj_partner ⟨h1, h2⟩, dcjPartner_left]
    · rw [dcj_partner ⟨h1, h2⟩, dcjPartner_partner_left ⟨h1, h2⟩]
    · rw [dcj_partner ⟨h1, h2⟩, dcjPartner_of_ne ha hc ha' hc']

theorem dcj_swap {a c : V} (h : c ≠ a ∧ c ≠ G.partner a) : G.dcj c a = G.dcj a c := by
  have h' : a ≠ c ∧ a ≠ G.partner c := ⟨Ne.symm h.1, Ne.symm (partner_ne_of_ne_partner h.2)⟩
  refine (dcj_eq_of h ?_ ?_ fun v ha hc ha' hc' => ?_).symm
  · rw [dcj_partner h', dcjPartner_right h'.1]
  · rw [dcj_partner h', dcjPartner_partner_right h']
  · rw [dcj_partner h', dcjPartner_of_ne hc ha hc' ha']

theorem dcj_partner_partner {a c : V} (h : c ≠ a ∧ c ≠ G.partner a) :
    G.dcj (G.partner a) (G.partner c) = G.dcj a c := by
  have h' : G.partner c ≠ G.partner a ∧ G.partner c ≠ G.partner (G.partner a) :=
    ⟨G.partner_injective.ne h.1, by rw [G.partner_partner]; exact partner_ne_of_ne_partner h.2⟩
  refine (dcj_eq_of h ?_ ?_ fun v ha hc ha' hc' => ?_).symm
  · have := dcjPartner_partner_left (G := G) h'
    rw [G.partner_partner, G.partner_partner] at this
    rw [dcj_partner h', this]
  · rw [dcj_partner h', dcjPartner_left]
  · rw [dcj_partner h', dcjPartner_of_ne ha' hc' (by rwa [G.partner_partner])
      (by rwa [G.partner_partner])]

theorem dcj_partner_swap {a c : V} (h : c ≠ a ∧ c ≠ G.partner a) :
    G.dcj (G.partner c) (G.partner a) = G.dcj a c :=
  (dcj_partner_partner ⟨Ne.symm h.1, Ne.symm (partner_ne_of_ne_partner h.2)⟩).trans (dcj_swap h)

-- The four ordered pairs that give the same DCJ.
theorem dcj_eq_dcj_iff {a c x y : V} (h : c ≠ a ∧ c ≠ G.partner a)
    (hxy : y ≠ x ∧ y ≠ G.partner x) :
    G.dcj x y = G.dcj a c ↔ (x, y) = (a, c) ∨ (x, y) = (c, a) ∨
      (x, y) = (G.partner a, G.partner c) ∨ (x, y) = (G.partner c, G.partner a) := by
  have h3 := partner_ne_of_ne_partner h.2
  have h4 : G.partner c ≠ G.partner a := G.partner_injective.ne h.1
  constructor
  · intro he
    have hy : (G.dcj a c).partner x = y := by
      rw [← he, dcj_partner hxy, dcjPartner_left]
    rw [dcj_partner h] at hy
    simp only [Prod.mk.injEq]
    by_cases ha : x = a
    · rw [ha, dcjPartner_left] at hy
      exact Or.inl ⟨ha, hy.symm⟩
    by_cases hc : x = c
    · rw [hc, dcjPartner_right h.1] at hy
      exact Or.inr (Or.inl ⟨hc, hy.symm⟩)
    by_cases ha' : x = G.partner a
    · rw [ha', dcjPartner_partner_left h] at hy
      exact Or.inr (Or.inr (Or.inl ⟨ha', hy.symm⟩))
    by_cases hc' : x = G.partner c
    · rw [hc', dcjPartner_partner_right h] at hy
      exact Or.inr (Or.inr (Or.inr ⟨hc', hy.symm⟩))
    rw [dcjPartner_of_ne ha hc ha' hc'] at hy
    exact absurd hy.symm hxy.2
  · simp only [Prod.mk.injEq]
    rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · exact dcj_swap h
    · exact dcj_partner_partner h
    · exact dcj_partner_swap h

end DCJ

section Moves

variable [Fintype V] [DecidableEq V]

-- The ordered pairs `(a, c)` with `c` neither `a` nor its partner: each gives a DCJ.
def moves : Finset (V × V) :=
  univ.filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ G.partner p.1

variable {G}

theorem mem_moves {p : V × V} : p ∈ G.moves ↔ p.2 ≠ p.1 ∧ p.2 ≠ G.partner p.1 := by
  simp [moves]

variable (G) in
theorem filter_isDCJ_eq_image :
    univ.filter (IsDCJ G) = G.moves.image fun p => G.dcj p.1 p.2 := by
  ext H
  simp only [mem_filter, mem_univ, true_and, isDCJ_iff, mem_image, mem_moves, Prod.exists]
  constructor
  · rintro ⟨a, c, h1, h2, h⟩
    exact ⟨a, c, ⟨h1, h2⟩, h⟩
  · rintro ⟨a, c, ⟨h1, h2⟩, h⟩
    exact ⟨a, c, h1, h2, h⟩

theorem card_filter_dcj_eq {p : V × V} (hp : p ∈ G.moves) :
    (G.moves.filter fun q => G.dcj q.1 q.2 = G.dcj p.1 p.2).card = 4 := by
  obtain ⟨a, c⟩ := p
  rw [mem_moves] at hp
  have h3 := partner_ne_of_ne_partner hp.2
  have h4 : G.partner c ≠ G.partner a := G.partner_injective.ne hp.1
  have e : (G.moves.filter fun q => G.dcj q.1 q.2 = G.dcj a c) =
      {(a, c), (c, a), (G.partner a, G.partner c), (G.partner c, G.partner a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_moves, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxy, he⟩
      exact (dcj_eq_dcj_iff hp hxy).1 he
    · intro hq
      have hxy : y ≠ x ∧ y ≠ G.partner x := by
        simp only [Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp
        · exact ⟨Ne.symm hp.1, Ne.symm h3⟩
        · exact ⟨h4, by rw [G.partner_partner]; exact h3⟩
        · exact ⟨Ne.symm h4, by rw [G.partner_partner]; exact Ne.symm hp.2⟩
      exact ⟨hxy, (dcj_eq_dcj_iff hp hxy).2 hq⟩
  rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton, Prod.mk.injEq, not_and]
    exact fun h _ => h4 h.symm
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => hp.2 h, fun h _ => (G.partner_ne c) h.symm⟩
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => hp.1 h.symm, fun h _ => (G.partner_ne a) h.symm,
      fun h _ => h3 h.symm⟩

variable (G) in
theorem sum_moves {M : Type*} [AddCommMonoid M] (f : AugmentedGenome V → M) :
    ∑ p ∈ G.moves, f (G.dcj p.1 p.2) = ∑ H ∈ univ.filter (IsDCJ G), 4 • f H := by
  rw [filter_isDCJ_eq_image]
  symm
  refine sum_image' _ fun p hp => ?_
  rw [sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2], sum_const,
    card_filter_dcj_eq hp]

variable (G) in
theorem card_moves {n : ℕ} (hV : Fintype.card V = 2 * n) :
    G.moves.card = 2 * n * (2 * n - 2) := by
  have hrow : ∀ a : V, (univ.filter fun c => c ≠ a ∧ c ≠ G.partner a).card = 2 * n - 2 := by
    intro a
    have e : (univ.filter fun c => c ≠ a ∧ c ≠ G.partner a) = univ \ {a, G.partner a} := by
      ext c
      simp
    rw [e, card_sdiff_of_subset (subset_univ _), card_univ, hV,
      card_pair_eq_two_iff.2 (G.partner_ne a).symm]
  rw [moves, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, hrow, sum_const, card_univ, hV, smul_eq_mul]

variable (G) in
theorem card_filter_isDCJ {n : ℕ} (hV : Fintype.card V = 2 * n) :
    (univ.filter (IsDCJ G)).card = n * (n - 1) := by
  have h := sum_moves G (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_moves G hV] at h
  have e : 2 * n * (2 * n - 2) = 4 * (n * (n - 1)) := by
    rcases n with _ | n
    · rfl
    · rw [show 2 * (n + 1) - 2 = 2 * n by omega, Nat.add_sub_cancel]
      ring
  rw [e, mul_comm] at h
  omega

end Moves

section Counts

variable [DecidableEq V] {G}

-- A DCJ keeps an adjacency `{u, v}` of `G` exactly when it cuts neither `u` nor `v`.
theorem dcj_partner_eq_iff_of_adj {u v a c : V} (huv : G.partner u = v)
    (h : c ≠ a ∧ c ≠ G.partner a) :
    (G.dcj a c).partner u = v ↔ a ≠ u ∧ a ≠ v ∧ c ≠ u ∧ c ≠ v := by
  have h3 := partner_ne_of_ne_partner h.2
  rw [dcj_partner h]
  constructor
  · intro he
    refine ⟨fun hau => ?_, fun hav => ?_, fun hcu => ?_, fun hcv => ?_⟩
    · rw [← hau, dcjPartner_left] at he
      exact h.2 (by rw [he, hau, huv])
    · have hu : u = G.partner a := by rw [hav, ← huv, G.partner_partner]
      rw [hu, dcjPartner_partner_left h] at he
      exact h3 (he.trans hav.symm)
    · rw [← hcu, dcjPartner_right h.1] at he
      exact h3 (by rw [hcu, huv, ← he])
    · have hu : u = G.partner c := by rw [hcv, ← huv, G.partner_partner]
      rw [hu, dcjPartner_partner_right h] at he
      exact h.2 (hcv.trans he.symm)
  · rintro ⟨hau, hav, hcu, hcv⟩
    rw [dcjPartner_of_ne (Ne.symm hau) (Ne.symm hcu), huv]
    · intro e
      exact hav (by rw [← huv, e, G.partner_partner])
    · intro e
      exact hcv (by rw [← huv, e, G.partner_partner])

-- A DCJ creates a pair `{u, v}` that is not an adjacency of `G` from exactly four ordered pairs.
theorem dcj_partner_eq_iff_of_not_adj {u v a c : V} (huv : u ≠ v) (hnot : G.partner u ≠ v)
    (h : c ≠ a ∧ c ≠ G.partner a) :
    (G.dcj a c).partner u = v ↔ (a, c) = (u, v) ∨ (a, c) = (v, u) ∨
      (a, c) = (G.partner u, G.partner v) ∨ (a, c) = (G.partner v, G.partner u) := by
  rw [dcj_partner h]
  simp only [Prod.mk.injEq]
  constructor
  · intro he
    by_cases ha : u = a
    · rw [← ha, dcjPartner_left] at he
      exact Or.inl ⟨ha.symm, he⟩
    by_cases hc : u = c
    · rw [← hc, dcjPartner_right ha] at he
      exact Or.inr (Or.inl ⟨he, hc.symm⟩)
    by_cases ha' : u = G.partner a
    · rw [ha', dcjPartner_partner_left h] at he
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [ha', G.partner_partner]
      · rw [← he, G.partner_partner]
    by_cases hc' : u = G.partner c
    · rw [hc', dcjPartner_partner_right h] at he
      refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rw [← he, G.partner_partner]
      · rw [hc', G.partner_partner]
    rw [dcjPartner_of_ne ha hc ha' hc'] at he
    exact absurd he hnot
  · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩)
    · rw [ha, hc, dcjPartner_left]
    · rw [ha, hc, dcjPartner_right huv]
    · rw [ha, hc] at h ⊢
      have := dcjPartner_partner_left h
      rwa [G.partner_partner, G.partner_partner] at this
    · rw [ha, hc] at h ⊢
      have := dcjPartner_partner_right h
      rwa [G.partner_partner, G.partner_partner] at this

variable [Fintype V]

variable (G) in
theorem card_filter_moves_adj {n : ℕ} (hV : Fintype.card V = 2 * n) {u v : V}
    (huv : G.partner u = v) :
    (G.moves.filter fun p => (G.dcj p.1 p.2).partner u = v).card = (2 * n - 2) * (2 * n - 4) := by
  have hvu : G.partner v = u := (G.partner_eq_comm).1 huv
  have huv' : u ≠ v := fun e => G.partner_ne u (huv.trans e.symm)
  have e : (G.moves.filter fun p => (G.dcj p.1 p.2).partner u = v) =
      univ.filter fun p : V × V =>
        (p.2 ≠ p.1 ∧ p.2 ≠ G.partner p.1) ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v := by
    ext ⟨a, c⟩
    simp only [mem_filter, mem_moves, mem_univ, true_and]
    constructor
    · rintro ⟨h, he⟩
      exact ⟨h, (dcj_partner_eq_iff_of_adj huv h).1 he⟩
    · rintro ⟨h, hk⟩
      exact ⟨h, (dcj_partner_eq_iff_of_adj huv h).2 hk⟩
  have hrow : ∀ a : V, (univ.filter fun c =>
      (c ≠ a ∧ c ≠ G.partner a) ∧ a ≠ u ∧ a ≠ v ∧ c ≠ u ∧ c ≠ v).card =
        if a ≠ u ∧ a ≠ v then 2 * n - 4 else 0 := by
    intro a
    split_ifs with ha
    · have e2 : (univ.filter fun c =>
          (c ≠ a ∧ c ≠ G.partner a) ∧ a ≠ u ∧ a ≠ v ∧ c ≠ u ∧ c ≠ v) =
            univ \ {a, G.partner a, u, v} := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        tauto
      have h4 : ({a, G.partner a, u, v} : Finset V).card = 4 := by
        have hau : G.partner a ≠ u := fun e' => ha.2 (by
          rw [← e', G.partner_partner] at huv
          exact huv)
        have hav : G.partner a ≠ v := fun e' => ha.1 (by
          rw [← e', G.partner_partner] at hvu
          exact hvu)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair_eq_two_iff.2 huv']
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hau, hav⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(G.partner_ne a).symm, ha.1, ha.2⟩
      rw [e2, card_sdiff_of_subset (subset_univ _), card_univ, hV, h4]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro c _ hc
      exact ha ⟨hc.2.1, hc.2.2.1⟩
  have hcol : (univ.filter fun a : V => a ≠ u ∧ a ≠ v).card = 2 * n - 2 := by
    have e3 : (univ.filter fun a : V => a ≠ u ∧ a ≠ v) = univ \ {u, v} := by
      ext a
      simp
    rw [e3, card_sdiff_of_subset (subset_univ _), card_univ, hV, card_pair_eq_two_iff.2 huv']
  rw [e, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, hrow]
  rw [← sum_filter, sum_const, hcol, smul_eq_mul]

variable (G) in
theorem card_filter_moves_not_adj {u v : V} (huv : u ≠ v) (hnot : G.partner u ≠ v) :
    (G.moves.filter fun p => (G.dcj p.1 p.2).partner u = v).card = 4 := by
  have hvu : G.partner v ≠ u := fun e' => hnot ((G.partner_eq_comm).1 e')
  have hinj : G.partner u ≠ G.partner v := G.partner_injective.ne huv
  have e : (G.moves.filter fun p => (G.dcj p.1 p.2).partner u = v) =
      {(u, v), (v, u), (G.partner u, G.partner v), (G.partner v, G.partner u)} := by
    ext ⟨a, c⟩
    simp only [mem_filter, mem_moves, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, he⟩
      exact (dcj_partner_eq_iff_of_not_adj huv hnot h).1 he
    · intro hq
      have h : c ≠ a ∧ c ≠ G.partner a := by
        simp only [Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Ne.symm huv, Ne.symm hnot⟩
        · exact ⟨huv, Ne.symm hvu⟩
        · exact ⟨Ne.symm hinj, by rw [G.partner_partner]; exact hvu⟩
        · exact ⟨hinj, by rw [G.partner_partner]; exact hnot⟩
      exact ⟨h, (dcj_partner_eq_iff_of_not_adj huv hnot h).2 hq⟩
  rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton, Prod.mk.injEq, not_and]
    exact fun h _ => hinj h
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => hnot h.symm, fun h _ => (G.partner_ne v) h.symm⟩
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => huv h, fun h _ => (G.partner_ne u) h.symm,
      fun h _ => hvu h.symm⟩

end Counts

section Random

variable [Fintype V] [DecidableEq V]

/-- **One random DCJ in the mechanistic DCJ model.** The law of the augmented genome obtained from
`G` by one random DCJ: the uniform distribution on the augmented genomes obtained from `G` by a DCJ
(`IsDCJ`), or the point mass at `G` if there is none.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Genomes and DCJ". -/
noncomputable def dcjStep (G : AugmentedGenome V) : PMF (AugmentedGenome V) :=
  if h : (univ.filter (IsDCJ G)).Nonempty then PMF.uniformFinset _ h else PMF.pure G

/-- **Random DCJs in the mechanistic DCJ model.** The law of the augmented genome `G_k` obtained
from `G` by `k` successive random DCJs: `G_0 = G`, and `G_{k+1}` is obtained from `G_k` by one
random DCJ (`dcjStep`), so that `G_0, G_1, …` is a Markov chain on augmented genomes with transition
law `dcjStep`.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Genomes and DCJ". -/
noncomputable def randomDCJLaw (G : AugmentedGenome V) : ℕ → PMF (AugmentedGenome V)
  | 0 => PMF.pure G
  | k + 1 => (randomDCJLaw G k).bind dcjStep

variable {G}

theorem expect_dcjStep {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n)
    (f : AugmentedGenome V → ℝ) :
    G.dcjStep.expect f = (∑ p ∈ G.moves, f (G.dcj p.1 p.2)) / (4 * (n * ((n : ℝ) - 1))) := by
  have hcard := card_filter_isDCJ G hV
  have hne : (univ.filter (IsDCJ G)).Nonempty := by
    rw [← card_pos, hcard]
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [dcjStep, dite_eq_left hne, expect_uniformFinset, sum_moves, hcard]
  simp only [nsmul_eq_mul, ← mul_sum]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  field_simp

theorem expect_dcjStep_adj {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n) {u v : V}
    (huv : u ≠ v) :
    G.dcjStep.expect (fun H => if H.partner u = v then 1 else 0) =
      if G.partner u = v then ((n : ℝ) - 2) / n else 1 / (n * ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  rw [expect_dcjStep hV hn, sum_boole]
  split_ifs with hadj
  · rw [card_filter_moves_adj G hV hadj]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_sub (by omega : 4 ≤ 2 * n)]
    field_simp
    ring
  · rw [card_filter_moves_not_adj G huv hadj]
    field_simp
    ring

theorem expect_randomDCJLaw_absent {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n)
    {u v : V} (huv : G.partner u = v) (k : ℕ) :
    (G.randomDCJLaw k).expect (fun H => if H.partner u = v then 0 else 1) =
      (2 * n - 2) / (2 * n - 1) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k) := by
  have huv' : u ≠ v := fun e => G.partner_ne u (huv.trans e.symm)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have habs : ∀ H : AugmentedGenome V,
      (if H.partner u = v then (0 : ℝ) else 1) = 1 + (-1) * if H.partner u = v then 1 else 0 := by
    intro H
    split_ifs <;> ring
  refine linear_recurrence (p := 2 / (n : ℝ)) (r := 1 - 1 / ((n : ℝ) - 1) - 1 / n)
    (c := (2 * n - 2) / (2 * n - 1))
    (A := fun k => (G.randomDCJLaw k).expect fun H => if H.partner u = v then 0 else 1)
    (by field_simp; ring) ?_ (fun k => ?_) k
  · simp [randomDCJLaw, expect_pure, huv]
  · rw [randomDCJLaw, expect_bind]
    have hstep : (fun M : AugmentedGenome V =>
        M.dcjStep.expect fun H => if H.partner u = v then 0 else 1) =
          fun M => 2 / n + (1 - 1 / ((n : ℝ) - 1) - 1 / n) *
            if M.partner u = v then 0 else 1 := by
      funext M
      simp only [habs, expect_add_mul, expect_dcjStep_adj hV hn huv']
      split_ifs
      · field_simp
        ring
      · field_simp
        ring
    rw [hstep, expect_add_mul]

end Random

end AugmentedGenome

open AugmentedGenome

/-- **Breakpoints in the mechanistic DCJ model.** The number of breakpoints with respect to the
augmented genome `H` of a genome whose observed adjacencies are the pairs in `O`: the pairs `{x, y}`
in `O` such that `x` and `y` are not adjacent in `H`.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Closed formula for the
expected number of breakpoints". -/
def numBreakpoints {V : Type*} [Fintype V] [DecidableEq V] (O : Finset (Sym2 V))
    (H : AugmentedGenome V) : ℕ :=
  (O.filter fun e => e ∉ H.adjacencies).card

theorem expect_numBreakpoints {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n) {G : AugmentedGenome V} {O : Finset (Sym2 V)}
    (hO : O ⊆ G.adjacencies) (k : ℕ) :
    (G.randomDCJLaw k).expect (fun H => (numBreakpoints O H : ℝ)) =
      O.card * ((2 * n - 2) / (2 * n - 1)) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k) := by
  have hB : (fun H : AugmentedGenome V => (numBreakpoints O H : ℝ)) =
      fun H => ∑ e ∈ O, if e ∈ H.adjacencies then 0 else 1 := by
    funext H
    rw [numBreakpoints, card_filter]
    push_cast
    exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
  have hterm : ∀ e ∈ O, (G.randomDCJLaw k).expect (fun H => if e ∈ H.adjacencies then 0 else 1) =
      (2 * n - 2) / (2 * n - 1) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k) := by
    intro e he
    obtain ⟨u, -, rfl⟩ := mem_image.1 (hO he)
    simp only [mk_mem_adjacencies]
    exact expect_randomDCJLaw_absent hV hn rfl k
  rw [hB, PMF.expect_sum, sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  ring

/-- **Binary sequence evolving by random single-site flips.** The law of a binary sequence on the
finite nonempty set `ι` of sites, started at `S`, after `k` random flips: each flip changes the
value at one site chosen uniformly at random.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "A link with sequence
evolution". -/
noncomputable def randomFlips {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (S : ι → Bool) : ℕ → PMF (ι → Bool)
  | 0 => PMF.pure S
  | k + 1 => (randomFlips S k).bind fun T =>
      (PMF.uniformFintype ι).map fun i => Function.update T i (!T i)

section Flips

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem expect_randomFlips_site (S : ι → Bool) (i : ι) (k : ℕ) :
    (randomFlips S k).expect (fun T => if T i = S i then 0 else 1) =
      1 / 2 * (1 - (1 - 2 / (Fintype.card ι : ℝ)) ^ k) := by
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card ι : ℝ) ≠ 0 := hpos.ne'
  refine linear_recurrence (p := 1 / (Fintype.card ι : ℝ))
    (r := 1 - 2 / (Fintype.card ι : ℝ)) (c := 1 / 2)
    (A := fun k => (randomFlips S k).expect fun T => if T i = S i then 0 else 1)
    (by field_simp; ring) ?_ (fun k => ?_) k
  · simp [randomFlips, expect_pure]
  · rw [randomFlips, expect_bind]
    have hstep : ∀ T : ι → Bool, ((PMF.uniformFintype ι).map fun j =>
        Function.update T j (!T j)).expect (fun T' => if T' i = S i then 0 else 1) =
          1 / (Fintype.card ι : ℝ) + (1 - 2 / (Fintype.card ι : ℝ)) *
            if T i = S i then 0 else 1 := by
      intro T
      let _ : MeasurableSpace ι := ⊤
      have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
      rw [PMF.expect_map, PMF.expect_uniformOfFintype, ← add_sum_erase _ _ (mem_univ i)]
      have herase : ∀ j ∈ univ.erase i,
          ((fun T' : ι → Bool => if T' i = S i then (0 : ℝ) else 1) ∘
            fun j => Function.update T j (!T j)) j = if T i = S i then 0 else 1 := by
        intro j hj
        simp only [Function.comp_apply, Function.update_of_ne (ne_of_mem_erase hj).symm]
      rw [sum_congr rfl herase, sum_const, card_erase_of_mem (mem_univ i), card_univ]
      simp only [Function.comp_apply, Function.update_self, nsmul_eq_mul]
      push_cast [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card ι)]
      by_cases h : T i = S i
      · simp only [h, Bool.not_eq_eq_eq_not, ite_true]
        field_simp
        cases hS : S i <;> simp
      · have h' : (!T i) = S i := by
          cases hT : T i <;> cases hS : S i <;> simp_all
        simp only [h, h', ite_true, ite_false]
        field_simp
        ring
    simp only [hstep]
    rw [expect_add_mul]

theorem expect_randomFlips_hammingDist (S : ι → Bool) (k : ℕ) :
    (randomFlips S k).expect (fun T => (hammingDist S T : ℝ)) =
      (Fintype.card ι : ℝ) / 2 * (1 - (1 - 2 / (Fintype.card ι : ℝ)) ^ k) := by
  have hD : (fun T : ι → Bool => (hammingDist S T : ℝ)) =
      fun T => ∑ i, if T i = S i then 0 else 1 := by
    funext T
    simp only [hammingDist, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    by_cases h : T i = S i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hD, PMF.expect_sum]
  simp only [expect_randomFlips_site, sum_const, card_univ, nsmul_eq_mul]
  ring

end Flips

section Estimator

-- The rate `1 - 1 / (n - 1) - 1 / n` lies in `(0, 1)` for `n ≥ 3`.
theorem rate_pos {n : ℕ} (hn : 3 ≤ n) : 0 < 1 - 1 / ((n : ℝ) - 1) - 1 / n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 1 / ((n : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  linarith

theorem rate_lt_one {n : ℕ} (hn : 2 ≤ n) : 1 - 1 / ((n : ℝ) - 1) - 1 / n < 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < 1 / ((n : ℝ) - 1) := one_div_pos.2 (by linarith)
  have hb : 0 < 1 / (n : ℝ) := one_div_pos.2 (by linarith)
  linarith

-- The estimator gives back `k` at the expected number of breakpoints after `k` DCJs.
theorem log_estimator_eq {n a : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (k : ℕ) :
    Real.log (1 - a * ((2 * n - 2) / (2 * n - 1)) *
        (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k) * (2 * n - 1) / (a * (2 * n - 2))) /
      Real.log (1 - 1 / ((n : ℝ) - 1) - 1 / n) = k := by
  have hr0 := rate_pos hn
  set r : ℝ := 1 - 1 / ((n : ℝ) - 1) - 1 / n with hr
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr0 (rate_lt_one (by omega))).ne
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have e : 1 - a * ((2 * n - 2) / (2 * n - 1)) * (1 - r ^ k) * (2 * n - 1) / (a * (2 * n - 2)) =
      r ^ k := by
    generalize r ^ k = P
    have : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (a : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [e, Real.log_pow, mul_div_assoc, div_self hlog, mul_one]

-- The estimator inverts the expected number of breakpoints, extended to real times.
theorem estimator_inverts {n a : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) {B : ℝ}
    (hB : B < a * ((2 * n - 2) / (2 * n - 1))) :
    a * ((2 * n - 2) / (2 * n - 1)) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^
      (Real.log (1 - B * (2 * n - 1) / (a * (2 * n - 2))) /
        Real.log (1 - 1 / ((n : ℝ) - 1) - 1 / n))) = B := by
  have hr0 := rate_pos hn
  set r : ℝ := 1 - 1 / ((n : ℝ) - 1) - 1 / n with hr
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr0 (rate_lt_one (by omega))).ne
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (n : ℝ) - 2 := by linarith
  have hX : 0 < 1 - B * (2 * n - 1) / (a * (2 * n - 2)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    have := mul_lt_mul_of_pos_right hB h1
    rwa [mul_assoc, div_mul_cancel₀ _ h1.ne'] at this
  set X : ℝ := 1 - B * (2 * n - 1) / (a * (2 * n - 2)) with hXdef
  rw [Real.rpow_def_of_pos hr0, mul_comm (Real.log r), div_mul_cancel₀ _ hlog, Real.exp_log hX,
    hXdef]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  have : (a : ℝ) ≠ 0 := by linarith
  field_simp
  ring

-- Equation (4) at the length `N = 4 a (2n - 2) / (2n - 1)` and the time
-- `k_s = k log(1 - 1/n - 1/(n - 1)) / log(1 - 2/N)` is twice the expected number of breakpoints.
theorem sequence_identity {n a : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (k : ℕ) {N ks : ℝ}
    (hN : N = 4 * a * ((2 * n - 2) / (2 * n - 1)))
    (hks : ks = k * Real.log (1 - 1 / n - 1 / ((n : ℝ) - 1)) / Real.log (1 - 2 / N)) :
    N / 2 * (1 - (1 - 2 / N) ^ ks) =
      2 * (a * ((2 * n - 2) / (2 * n - 1)) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k)) := by
  have hr0 := rate_pos hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hswap : 1 - 1 / (n : ℝ) - 1 / ((n : ℝ) - 1) = 1 - 1 / ((n : ℝ) - 1) - 1 / n := by ring
  rw [hswap] at hks
  set r : ℝ := 1 - 1 / ((n : ℝ) - 1) - 1 / n with hr
  have hc : 1 / 2 < (2 * (n : ℝ) - 2) / (2 * n - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hN2 : 2 < N := by
    rw [hN]
    nlinarith
  have hq0 : 0 < 1 - 2 / N := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hN2
  have hq1 : 1 - 2 / N < 1 := by
    have : 0 < 2 / N := div_pos (by norm_num) (by linarith)
    linarith
  have hlogq : Real.log (1 - 2 / N) ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hpow : (1 - 2 / N) ^ ks = r ^ k := by
    rw [Real.rpow_def_of_pos hq0, hks, mul_comm, div_mul_cancel₀ _ hlogq, Real.exp_nat_mul,
      Real.exp_log hr0]
  rw [hpow, hN]
  ring

end Estimator

/-- **Expected breakpoints after random DCJ operations.** Let `V` be a set of `2n` vertices, with
`n ≥ 2`, `G` an augmented genome on `V` and `O` a set of `a` adjacencies of `G`, its observed
adjacencies. Let `G_k` be the augmented genome obtained from `G` by `k` random DCJs
(`randomDCJLaw`) and `B_k` the number of breakpoints of `G` with respect to `G_k`
(`numBreakpoints`). Then:

* every augmented genome on `V` is one DCJ away from exactly `n (n - 1)` augmented genomes, among
  which a random DCJ chooses uniformly;
* (Theorem 1) for every `k`, `E[B_k] = a (2n - 2)/(2n - 1) (1 - (1 - 1/(n - 1) - 1/n)^k)`;
* (distance estimator) if `n ≥ 3` and `a ≥ 1`, the estimator
  `log(1 - B (2n - 1)/(a (2n - 2))) / log(1 - 1/(n - 1) - 1/n)` inverts this expectation: at
  `B = E[B_k]` it equals `k`, and for every real `B < a (2n - 2)/(2n - 1)` its value `t` satisfies
  `a (2n - 2)/(2n - 1) (1 - (1 - 1/(n - 1) - 1/n)^t) = B`;
* (binary-sequence coding) a binary sequence on `N ≥ 1` sites evolving by random single-site flips
  (`randomFlips`) differs from its start at `N/2 (1 - (1 - 2/N)^{k_s})` sites on average after
  `k_s` flips;
* (Proposition) if `n ≥ 3` and `a ≥ 1`, the value of `N/2 (1 - (1 - 2/N)^{k_s})` at the real length
  `N = 4a (2n - 2)/(2n - 1)` and the real number of flips
  `k_s = k log(1 - 1/n - 1/(n - 1)) / log(1 - 2/N)` is `2 E[B_k]`.

Source: P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double
Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, Theorem 1 (Eqs. 1–3), the distance
estimator, Eq. (4) and the Proposition, with the count of `n (n - 1)` DCJs from section "Genomes
and DCJ". The statement of the Proposition equates Eq. (4) with the expected number of breakpoints;
its proof equates it with twice that number, as here. -/
theorem expected_breakpoints_random_dcj {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n) (G : AugmentedGenome V) (O : Finset (Sym2 V))
    (hO : O ⊆ G.adjacencies) :
    (∀ H : AugmentedGenome V, (univ.filter (IsDCJ H)).card = n * (n - 1)) ∧
    (∀ k : ℕ, (G.randomDCJLaw k).expect (fun H => (numBreakpoints O H : ℝ)) =
      O.card * ((2 * n - 2) / (2 * n - 1)) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^ k)) ∧
    (3 ≤ n → 1 ≤ O.card →
      (∀ k : ℕ, Real.log (1 - (G.randomDCJLaw k).expect (fun H => (numBreakpoints O H : ℝ)) *
          (2 * n - 1) / (O.card * (2 * n - 2))) / Real.log (1 - 1 / ((n : ℝ) - 1) - 1 / n) =
        k) ∧
      ∀ B : ℝ, B < O.card * ((2 * n - 2) / (2 * n - 1)) →
        O.card * ((2 * n - 2) / (2 * n - 1)) * (1 - (1 - 1 / ((n : ℝ) - 1) - 1 / n) ^
          (Real.log (1 - B * (2 * n - 1) / (O.card * (2 * n - 2))) /
            Real.log (1 - 1 / ((n : ℝ) - 1) - 1 / n))) = B) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : ι → Bool) (ks : ℕ),
      (randomFlips S ks).expect (fun T => (hammingDist S T : ℝ)) =
        (Fintype.card ι : ℝ) / 2 * (1 - (1 - 2 / (Fintype.card ι : ℝ)) ^ ks)) ∧
    (3 ≤ n → 1 ≤ O.card → ∀ (k : ℕ) (N ks : ℝ),
      N = 4 * O.card * ((2 * n - 2) / (2 * n - 1)) →
      ks = k * Real.log (1 - 1 / n - 1 / ((n : ℝ) - 1)) / Real.log (1 - 2 / N) →
      N / 2 * (1 - (1 - 2 / N) ^ ks) =
        2 * (G.randomDCJLaw k).expect (fun H => (numBreakpoints O H : ℝ))) := by
  refine ⟨fun H => card_filter_isDCJ H hV, expect_numBreakpoints hV hn hO,
    fun h3 ha => ⟨fun k => ?_, fun B hB => estimator_inverts h3 ha hB⟩,
    fun ι _ _ _ S ks => expect_randomFlips_hammingDist S ks, fun h3 ha k N ks hN hks => ?_⟩
  · rw [expect_numBreakpoints hV hn hO k]
    exact log_estimator_eq h3 ha k
  · rw [expect_numBreakpoints hV hn hO k]
    exact sequence_identity h3 ha k hN hks

end Domains.Biology.ComputationalBiology.RandomDCJBreakpoints
