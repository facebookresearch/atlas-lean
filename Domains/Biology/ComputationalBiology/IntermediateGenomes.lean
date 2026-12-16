/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import MathlibExt.Combinatorics.NoncrossingPartition.Pairing
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank

/-!
# Intermediate genomes are non-crossing chord diagrams in the breakpoint graph

The model is the circular breakpoint graph of Feijão. Following Braga and Stoye, who close each
path of the adjacency graph into a cycle by adding telomere vertices, telomere vertices are added
to the breakpoint graph of two genomes `A` and `B` so that every connected component is an
alternating cycle of adjacencies of `A` and of `B`, an `AB`-cycle. Its vertices form a finite type
`V`, the gene extremities and the added telomeres, with `|V| = 2n`. A genome on `V` is an
involution `X : V → V`: `v` and `X v` form an adjacency when `X v ≠ v`, and the adjacencies cover
all vertices when `X` has no fixed point, as those of `A` and `B` do. A double cut and join
(`IsDCJ`, the operation of Yancopoulos, Attie and Friedberg) removes two adjacencies and joins
their four extremities the other way (`dcj`), and the DCJ distance (`dcjDist`) is the least
number of DCJs from one genome to another.
`breakpointGraph X Y` is the union graph of two genomes, whose connected components `numCycles`
counts.

An intermediate genome of `A` and `B` in an independent component scenario
(`IsICSIntermediate`) occurs in a sorting scenario of `d(A, B)` DCJs from `A` to `B` in which
every DCJ acts within one `AB`-cycle (`IsDCJIn`). The chords of a genome `M` do not cross
(`NoncrossingChords`) when, for any two adjacencies of `M` on one `AB`-cycle, deleting the
extremities of one of them leaves those of the other connected. Read along a cycle, a chord
diagram with this property is a noncrossing perfect matching of the positions
(`NoncrossingPartition.IsNCMatching`): see `isNCMatching_of_isChordDiagramOn` and
`isChordDiagramOn_of_isNCMatching`.

## Main results

* `intermediate_genomes_noncrossing`: `d(A, B) = n - c`, where `c` is the number of `AB`-cycles;
  a genome covering all vertices lies on a sorting scenario of `d(A, B)` DCJs exactly when
  `d(A, M) + d(M, B) = d(A, B)`; Feijão's Theorem 1, that the intermediate genomes in independent
  component scenarios are the genomes whose adjacencies are non-crossing chords of the
  `AB`-cycles covering all vertices; each `AB`-cycle with `2m` vertices carries `C_m` perfect
  non-crossing chord diagrams; and there are `∏_K C_{|K|/2}` such intermediate genomes, the
  product over the `AB`-cycles `K` (Feijão's Eq. (2)).

## Proof

`dcjDist_eq` proves the distance formula `d = n - c`, the case without paths of the formula
`d = N - (C + I/2)` of Bergeron, Mixtacki and Stoye: one DCJ changes the number of cycles by at
most one (`numCycles_dcj_le`), and a DCJ that creates an adjacency of the target genome splits a
cycle in two (`numCycles_dcj_split`). `cycle_inequality` proves
`c(A, M) + c(M, B) ≤ n + c(A, B)` for a genome `M` covering all vertices whose adjacencies lie
within `AB`-cycles, with equality exactly when its chords do not cross (Feijão's Lemmas 2 and 3).
A chord of `M` that is an adjacency of `A` but not of `B` is contracted by a DCJ on `B`, which
keeps both sides of the inequality balanced and keeps the chords non-crossing or crossing
(`noncrossingChords_dcj_iff`), and the same holds with `A` and `B` exchanged. When no chord of
`M` joins two consecutive vertices of an `AB`-cycle with four or more vertices, the chords cross
(`exists_short_chord`) and the inequality is strict (`numCycles_bounds`). The intermediate
genomes are then the genomes with equality, and scenarios through them are built one cycle at a
time (`exists_chain`). The count reads each chord diagram along its cycle (`card_chordDiagramOn`)
and uses the count of noncrossing perfect matchings, `NoncrossingPartition.card_ncMatching`.

In this model a DCJ applied to a genome `X` that cuts two adjacencies on different cycles of `X ∪ B`
does not raise the number of cycles (`numCycles_dcj_le_of_not_reachable`), so every DCJ of an
optimal scenario from `A` to `B` acts within one cycle of the current genome and `B`, hence within
one `AB`-cycle, and every optimal scenario is an independent component scenario
(`isICSIntermediate_iff_mem_optimal`). The restriction matters for genomes with linear chromosomes,
where a DCJ acting on an `AA`-path and a `BB`-path of the adjacency graph can be optimal (Braga and
Stoye; not formalized here); Feijão leaves such scenarios out.

The circular breakpoint graph is taken as given here; adding its telomere vertices to genomes
with linear chromosomes, and the DCJ distance formula of Bergeron, Mixtacki and Stoye for such
genomes (`WantedExt.Biology.ComputationalBiology.DCJDistanceWanted.dcj_distance`), are outside
this file.

## References

* P. Feijão, "Reconstruction of ancestral gene orders using intermediate genomes",
  BMC Bioinformatics 16 (Suppl. 14) (2015) S3: Preliminaries (circular breakpoint graph, DCJ,
  Eq. (1) on the circular breakpoint graph) and Intermediate genomes (Properties of intermediate
  genomes: Theorem 1, Lemmas 1–4; Counting intermediate genomes: Eq. (2)).
* S. Yancopoulos, O. Attie and R. Friedberg, "Efficient sorting of genomic permutations by
  translocation, inversion and block interchange", Bioinformatics 21(16) (2005) 3340–3346: the
  double cut and join operation.
* A. Bergeron, J. Mixtacki and J. Stoye, "A unifying view of genome rearrangements", WABI 2006,
  LNBI 4175, Springer (2006) 163–173: the DCJ distance formula `d = N - (C + I/2)`, where `C` and
  `I` are the numbers of cycles and odd paths of the adjacency graph.
* M. D. V. Braga and J. Stoye, "The solution space of sorting by DCJ", J. Comput. Biol. 17(9)
  (2010) 1145–1165: each path of the adjacency graph closes into a cycle with the same DCJ distance
  by added telomere vertices; a DCJ acting on two different components of the adjacency graph is
  optimal exactly when they are an `AA`-path and a `BB`-path.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.IntermediateGenomes

open SimpleGraph

variable {V : Type*}

/-! ### The model -/

/-- **Circular breakpoint graph of two genomes.** For genomes `X` and `Y` on the vertex set `V`
(involutions of `V`, an adjacency being a pair `{v, X v}` with `X v ≠ v`), the simple graph on `V`
in which distinct vertices `u` and `v` are adjacent when `X u = v` or `Y u = v`. For genomes `A`
and `B` on the vertices of their circular breakpoint graph `BP(A, B)` it is `BP(A, B)`, an
adjacency common to `A` and `B` giving one edge.

Source: P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries
(the circular breakpoint graph, built on the idea of M. D. V. Braga and J. Stoye,
J. Comput. Biol. 17(9) (2010) 1145–1165, of closing paths into cycles by telomere vertices). -/
def breakpointGraph (X Y : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => X u = v ∨ Y u = v

-- The union graph with the vertices in `W` deleted.
def delGraph (X Y : V → V) (W : V → Prop) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ¬ W u ∧ ¬ W v ∧ (X u = v ∨ Y u = v)

-- The number of connected components of the union graph (its cycles, for genomes covering all
-- vertices).
noncomputable def numCycles (X Y : V → V) : ℕ := Nat.card (breakpointGraph X Y).ConnectedComponent

section Basic

variable {X Y : V → V}

theorem breakpointGraph_adj (hX : Function.Involutive X) (hY : Function.Involutive Y) {u v : V} :
    (breakpointGraph X Y).Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y u = v) := by
  simp only [breakpointGraph, fromRel_adj]
  constructor
  · rintro ⟨h, (h1 | h1) | (h1 | h1)⟩
    · exact ⟨h, Or.inl h1⟩
    · exact ⟨h, Or.inr h1⟩
    · exact ⟨h, Or.inl (by rw [← h1, hX])⟩
    · exact ⟨h, Or.inr (by rw [← h1, hY])⟩
  · rintro ⟨h, h1⟩
    exact ⟨h, Or.inl h1⟩

theorem breakpointGraph_comm (X Y : V → V) : breakpointGraph X Y = breakpointGraph Y X := by
  ext u v
  simp only [breakpointGraph, fromRel_adj]
  tauto

theorem numCycles_comm (X Y : V → V) : numCycles X Y = numCycles Y X := by
  rw [numCycles, numCycles, breakpointGraph_comm]

theorem adj_self_left {u : V} (hu : X u ≠ u) :
    (breakpointGraph X Y).Adj u (X u) := by
  simp only [breakpointGraph, fromRel_adj]
  exact ⟨hu.symm, by simp⟩

theorem adj_self_right {u : V} (hu : Y u ≠ u) :
    (breakpointGraph X Y).Adj u (Y u) := by
  simp only [breakpointGraph, fromRel_adj]
  exact ⟨hu.symm, by simp⟩

theorem reachable_left (u : V) : (breakpointGraph X Y).Reachable u (X u) := by
  by_cases hu : X u = u
  · rw [hu]
  · exact (adj_self_left (Y := Y) hu).reachable

theorem reachable_right (u : V) : (breakpointGraph X Y).Reachable u (Y u) := by
  by_cases hu : Y u = u
  · rw [hu]
  · exact (adj_self_right (X := X) hu).reachable

end Basic

/-- **Non-crossing chords in the circular breakpoint graph.** The adjacencies of the genome `M`
(an involution of the vertices), drawn as chords of the cycles of the breakpoint graph of `A`
and `B`, do not cross: for any two different adjacencies `{x, M x}` and `{y, M y}` with `x` and
`y` on one cycle, `y` and `M y` stay connected once `x` and `M x` are deleted from the breakpoint
graph, that is, they lie on the same side of the chord `{x, M x}`.

Source: P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Intermediate genomes,
Properties of intermediate genomes (Theorem 1: non-crossing chords in the `AB`-cycles). -/
def NoncrossingChords (A B M : V → V) : Prop :=
  ∀ x y, M x ≠ x → M y ≠ y → y ≠ x → y ≠ M x → (breakpointGraph A B).Reachable x y →
    (delGraph A B fun u => u = x ∨ u = M x).Reachable y (M y)

/-- **Non-crossing chord diagram on a cycle of the circular breakpoint graph.** For a connected
component `K` of the breakpoint graph of `A` and `B`, the involution `N` of the vertices pairs up
the vertices of `K` among themselves, fixes every other vertex, and its chords do not cross
(`NoncrossingChords`): a perfect non-crossing chord diagram on `K`.

Source: P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Intermediate genomes,
Counting intermediate genomes (non-crossing chords of a cycle). -/
def IsChordDiagramOn (A B : V → V) (K : (breakpointGraph A B).ConnectedComponent) (N : V → V) :
    Prop :=
  Function.Involutive N ∧
    (∀ u, (breakpointGraph A B).connectedComponentMk u = K →
      N u ≠ u ∧ (breakpointGraph A B).connectedComponentMk (N u) = K) ∧
    (∀ u, (breakpointGraph A B).connectedComponentMk u ≠ K → N u = u) ∧ NoncrossingChords A B N

section DCJDefs

variable [DecidableEq V]

instance (X Y : V → V) : DecidableRel (breakpointGraph X Y).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

instance (X Y : V → V) (W : V → Prop) [DecidablePred W] : DecidableRel (delGraph X Y W).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

-- Replace the adjacencies `{p, X p}` and `{r, X r}` by `{p, r}` and `{X p, X r}`.
def dcj (X : V → V) (p r : V) : V → V := fun v =>
  if v = p then r else if v = r then p else if v = X p then X r else if v = X r then X p
  else X v

/-- **Double cut and join on the circular breakpoint graph.** `Y` is obtained from the genome
`X` (an involution of the vertices: `v` and `X v` are adjacent when `X v ≠ v`) by one DCJ: two
distinct adjacencies `{p, X p}` and `{r, X r}` are removed and their four extremities are joined
the other way, as `{p, r}` and `{X p, X r}`.

Source: S. Yancopoulos, O. Attie and R. Friedberg, Bioinformatics 21(16) (2005) 3340–3346 (the
double cut and join operation); P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3,
Preliminaries (DCJ on the circular breakpoint graph). -/
def IsDCJ (X Y : V → V) : Prop :=
  ∃ p r, X p ≠ p ∧ X r ≠ r ∧ p ≠ r ∧ X p ≠ r ∧ Y = dcj X p r

-- A DCJ whose four extremities lie in one connected component of `H`.
def IsDCJIn (H : SimpleGraph V) (X Y : V → V) : Prop :=
  ∃ p r, X p ≠ p ∧ X r ≠ r ∧ p ≠ r ∧ X p ≠ r ∧ Y = dcj X p r ∧
    H.Reachable p (X p) ∧ H.Reachable p r ∧ H.Reachable p (X r)

theorem IsDCJIn.isDCJ {H : SimpleGraph V} {X Y : V → V} (h : IsDCJIn H X Y) : IsDCJ X Y := by
  obtain ⟨p, r, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨p, r, h1, h2, h3, h4, h5⟩

end DCJDefs

section DCJ

variable [DecidableEq V]

variable {X : V → V} {p r : V}

theorem dcj_apply_left (X : V → V) (p r : V) : dcj X p r p = r := by simp [dcj]

theorem dcj_apply_right (hpr : p ≠ r) : dcj X p r r = p := by
  simp [dcj, Ne.symm hpr]

theorem dcj_apply_left_partner (hX : X p ≠ p) (hr : X p ≠ r) :
    dcj X p r (X p) = X r := by
  simp [dcj, hX, hr]

theorem dcj_apply_right_partner (hX : Function.Involutive X) (hXr : X r ≠ r) (hpr : p ≠ r)
    (hr : X p ≠ r) : dcj X p r (X r) = X p := by
  have h1 : X r ≠ p := fun h => hr (by rw [← h, hX])
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  simp [dcj, h1, hXr, h2]

theorem dcj_apply_of_ne {v : V} (h1 : v ≠ p) (h2 : v ≠ r) (h3 : v ≠ X p) (h4 : v ≠ X r) :
    dcj X p r v = X v := by
  simp [dcj, h1, h2, h3, h4]

end DCJ

section DCJProps

variable [DecidableEq V]

variable {X : V → V} {p r : V}

theorem dcj_involutive (hX : Function.Involutive X) (hp : X p ≠ p) (hr : X r ≠ r) (hpr : p ≠ r)
    (hXpr : X p ≠ r) : Function.Involutive (dcj X p r) := by
  have h1 : X r ≠ p := fun h => hXpr (by rw [← h, hX])
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  intro v
  by_cases hvp : v = p
  · subst hvp; rw [dcj_apply_left, dcj_apply_right hpr]
  by_cases hvr : v = r
  · subst hvr; rw [dcj_apply_right hpr, dcj_apply_left]
  by_cases hvq : v = X p
  · subst hvq; rw [dcj_apply_left_partner hp hXpr, dcj_apply_right_partner hX hr hpr hXpr]
  by_cases hvs : v = X r
  · subst hvs; rw [dcj_apply_right_partner hX hr hpr hXpr, dcj_apply_left_partner hp hXpr]
  rw [dcj_apply_of_ne hvp hvr hvq hvs]
  have e1 : X v ≠ p := fun h => hvq (by rw [← h, hX])
  have e2 : X v ≠ r := fun h => hvs (by rw [← h, hX])
  have e3 : X v ≠ X p := fun h => hvp (hX.injective h)
  have e4 : X v ≠ X r := fun h => hvr (hX.injective h)
  rw [dcj_apply_of_ne e1 e2 e3 e4, hX]

theorem dcj_ne_self (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) (hpr : p ≠ r)
    (hXpr : X p ≠ r) (v : V) : dcj X p r v ≠ v := by
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  by_cases hvp : v = p
  · subst hvp; rw [dcj_apply_left]; exact Ne.symm hpr
  by_cases hvr : v = r
  · subst hvr; rw [dcj_apply_right hpr]; exact hpr
  by_cases hvq : v = X p
  · subst hvq; rw [dcj_apply_left_partner (hXf p) hXpr]; exact h2
  by_cases hvs : v = X r
  · subst hvs; rw [dcj_apply_right_partner hX (hXf r) hpr hXpr]; exact h2.symm
  rw [dcj_apply_of_ne hvp hvr hvq hvs]; exact hXf v

-- After a DCJ joining `p` to `r` in one component of `H`, the adjacencies stay within components
-- of `H`.
theorem reachable_dcj (H : SimpleGraph V) (hX : Function.Involutive X) (hp : X p ≠ p)
    (hr : X r ≠ r) (hpr : p ≠ r) (hXpr : X p ≠ r) (hXH : ∀ v, H.Reachable v (X v))
    (hHpr : H.Reachable p r) (v : V) : H.Reachable v (dcj X p r v) := by
  by_cases hv1 : v = p
  · subst hv1; rw [dcj_apply_left]; exact hHpr
  by_cases hv2 : v = r
  · subst hv2; rw [dcj_apply_right hpr]; exact hHpr.symm
  by_cases hv3 : v = X p
  · subst hv3; rw [dcj_apply_left_partner hp hXpr]
    exact (hXH p).symm.trans (hHpr.trans (hXH r))
  by_cases hv4 : v = X r
  · subst hv4; rw [dcj_apply_right_partner hX hr hpr hXpr]
    exact (hXH r).symm.trans (hHpr.symm.trans (hXH p))
  rw [dcj_apply_of_ne hv1 hv2 hv3 hv4]; exact hXH v

end DCJProps

/-! ### How one DCJ changes the number of cycles -/

private theorem card_le_card_sup_edge_add_one [Finite V] (G : SimpleGraph V) (a b : V) :
    Nat.card G.ConnectedComponent ≤ Nat.card (G ⊔ edge a b).ConnectedComponent + 1 := by
  by_cases h : G.Reachable a b
  · rw [StatMech.Lattice.card_components_sup_edge_of_reachable G a b h]; omega
  · rw [← StatMech.Lattice.card_components_sup_edge_of_not_reachable G a b h]

-- A set of vertices closed under adjacency contains everything reachable from it.
private theorem mem_of_reachable_of_closed {G : SimpleGraph V} {S : V → Prop}
    (hS : ∀ a b, G.Adj a b → S a → S b) {u w : V} (h : G.Reachable u w) (hu : S u) : S w := by
  obtain ⟨wk⟩ := h
  induction wk with
  | nil => exact hu
  | cons hab _ ih => exact ih (hS _ _ hab hu)

section Pair

variable [DecidableEq V] {A B : V → V} {p : V}

-- For genomes `A` and `B` covering all vertices, `{p, A p}` is a whole cycle of
-- `A ∪ dcj B p (A p)`.
theorem mem_pair_of_reachable_dcj (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (hp : A p ≠ B p) {u w : V}
    (h : (breakpointGraph A (dcj B p (A p))).Reachable u w) (hu : u = p ∨ u = A p) :
    w = p ∨ w = A p := by
  have hpq : p ≠ A p := (hAf p).symm
  have hB'inv := dcj_involutive hB (hBf p) (hBf (A p)) hpq hp.symm
  refine mem_of_reachable_of_closed (S := fun w => w = p ∨ w = A p) ?_ h hu
  intro a b hab ha
  rw [breakpointGraph_adj hA hB'inv] at hab
  obtain ⟨-, h⟩ := hab
  rcases ha with rfl | rfl <;> rcases h with h | h
  · exact Or.inr h.symm
  · exact Or.inr ((dcj_apply_left B a (A a)).symm.trans h).symm
  · exact Or.inl (by rw [← h, hA])
  · exact Or.inl ((dcj_apply_right hpq).symm.trans h).symm

end Pair

section Count

variable [DecidableEq V]

variable [Finite V] {X Y : V → V} {p r : V}

-- After one DCJ on `X`, adding back the edge `{p, X p}` to `dcj X p r ∪ Y` leaves at most as
-- many components as `X ∪ Y` has.
theorem card_dcj_sup_edge_le (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hp : X p ≠ p) (hr : X r ≠ r) (hpr : p ≠ r) (hXpr : X p ≠ r) :
    Nat.card (breakpointGraph (dcj X p r) Y ⊔ edge p (X p)).ConnectedComponent ≤
      numCycles X Y := by
  have hX' := dcj_involutive hX hp hr hpr hXpr
  set G := breakpointGraph X Y
  set G' := breakpointGraph (dcj X p r) Y
  have hle : G ≤ G' ⊔ edge p (X p) ⊔ edge r (X r) := by
    intro u v huv
    rw [breakpointGraph_adj hX hY] at huv
    obtain ⟨hne, h | h⟩ := huv
    · by_cases hu1 : u = p
      · subst hu1; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
      by_cases hu2 : u = X p
      · subst hu2; rw [hX] at h; subst h
        exact Or.inl (Or.inr (by simp [edge_adj, hne]))
      by_cases hu3 : u = r
      · subst hu3; subst h; exact Or.inr (by simp [edge_adj, hne])
      by_cases hu4 : u = X r
      · subst hu4; rw [hX] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
      refine Or.inl (Or.inl ?_)
      rw [breakpointGraph_adj hX' hY, dcj_apply_of_ne hu1 hu3 hu2 hu4]
      exact ⟨hne, Or.inl h⟩
    · refine Or.inl (Or.inl ?_)
      rw [breakpointGraph_adj hX' hY]
      exact ⟨hne, Or.inr h⟩
  have h1 : G'.Reachable p r := by
    have := reachable_left (X := dcj X p r) (Y := Y) p
    rwa [dcj_apply_left] at this
  have h2 : G'.Reachable (X p) (X r) := by
    have := reachable_left (X := dcj X p r) (Y := Y) (X p)
    rwa [dcj_apply_left_partner hp hXpr] at this
  have h3 : (G' ⊔ edge p (X p)).Reachable r (X r) := by
    have hm : G' ≤ G' ⊔ edge p (X p) := le_sup_left
    have he : (G' ⊔ edge p (X p)).Reachable p (X p) :=
      Adj.reachable (Or.inr (by simp [edge_adj, Ne.symm hp]))
    exact (h1.mono hm).symm.trans (he.trans (h2.mono hm))
  have c1 := ConnectedComponent.card_le_card_of_le hle
  rw [StatMech.Lattice.card_components_sup_edge_of_reachable _ _ _ h3] at c1
  exact c1

-- One DCJ on `X` raises the number of cycles of `X ∪ Y` by at most one.
theorem numCycles_dcj_le (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hp : X p ≠ p) (hr : X r ≠ r) (hpr : p ≠ r) (hXpr : X p ≠ r) :
    numCycles (dcj X p r) Y ≤ numCycles X Y + 1 := by
  have c1 := card_dcj_sup_edge_le hX hY hp hr hpr hXpr
  have c2 := card_le_card_sup_edge_add_one (breakpointGraph (dcj X p r) Y) p (X p)
  rw [numCycles]
  omega

-- For genomes `X` and `Y` covering all vertices: if `{p, X p}` is an adjacency of `X` but not of
-- `Y`, the DCJ on `Y` that creates it (cutting `{p, Y p}` and `{X p, Y (X p)}`) splits a cycle of
-- `X ∪ Y` in two.
theorem numCycles_dcj_split (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hXf : ∀ v, X v ≠ v) (hYf : ∀ v, Y v ≠ v) (hpq : Y p ≠ X p) :
    numCycles X (dcj Y p (X p)) = numCycles X Y + 1 := by
  set q := X p with hq
  set Y' := dcj Y p q with hY'
  have hpq' : p ≠ q := (hXf p).symm
  have hqp : X q = p := hX p
  have hsp : Y q ≠ p := fun h => hpq (by rw [← h, hY])
  have hrs : Y p ≠ Y q := fun h => hpq' (hY.injective h)
  have hY'inv := dcj_involutive hY (hYf p) (hYf q) hpq' hpq
  have e1 : Y' p = q := dcj_apply_left Y p q
  have e2 : Y' q = p := dcj_apply_right hpq'
  have e3 : Y' (Y p) = Y q := dcj_apply_left_partner (hYf p) hpq
  have e4 : Y' (Y q) = Y p := dcj_apply_right_partner hY (hYf q) hpq' hpq
  set G := breakpointGraph X Y
  set G' := breakpointGraph X Y'
  have hG : ∀ {u v}, G.Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y u = v) := breakpointGraph_adj hX hY
  have hG' : ∀ {u v}, G'.Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y' u = v) := breakpointGraph_adj hX hY'inv
  -- the two graphs agree once both new edges are added
  have heq : G ⊔ edge (Y p) (Y q) = G' ⊔ edge p (Y p) ⊔ edge q (Y q) := by
    apply le_antisymm
    · intro u v huv
      rcases huv with huv | huv
      · rw [hG] at huv
        obtain ⟨hne, h | h⟩ := huv
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inl h⟩))
        by_cases hu1 : u = p
        · subst hu1; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
        by_cases hu2 : u = Y p
        · subst hu2; rw [hY] at h; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
        by_cases hu3 : u = q
        · subst hu3; subst h; exact Or.inr (by simp [edge_adj, hne])
        by_cases hu4 : u = Y q
        · subst hu4; rw [hY] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        refine Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr ?_⟩))
        rw [hY', dcj_apply_of_ne hu1 hu3 hu2 hu4]; exact h
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr e3⟩))
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr e4⟩))
    · intro u v huv
      rcases huv with (huv | huv) | huv
      · rw [hG'] at huv
        obtain ⟨hne, h | h⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inl h⟩)
        by_cases hu1 : u = p
        · subst hu1; rw [e1] at h; subst h; exact Or.inl (hG.2 ⟨hne, Or.inl rfl⟩)
        by_cases hu3 : u = q
        · subst hu3; rw [e2] at h; subst h; exact Or.inl (hG.2 ⟨hne, Or.inl hqp⟩)
        by_cases hu2 : u = Y p
        · subst hu2; rw [e3] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        by_cases hu4 : u = Y q
        · subst hu4; rw [e4] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        rw [hY', dcj_apply_of_ne hu1 hu3 hu2 hu4] at h
        exact Or.inl (hG.2 ⟨hne, Or.inr h⟩)
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inr rfl⟩)
        · exact Or.inl (hG.2 ⟨hne, Or.inr (hY _)⟩)
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inr rfl⟩)
        · exact Or.inl (hG.2 ⟨hne, Or.inr (hY _)⟩)
  -- `Y p` and `Y q` lie on one cycle of `X ∪ Y`
  have hr1 : G.Reachable (Y p) (Y q) :=
    (reachable_right (X := X) (Y := Y) p).symm.trans
      ((reachable_left (X := X) (Y := Y) p).trans (reachable_right (X := X) (Y := Y) q))
  -- `{p, q}` is a whole cycle of `X ∪ Y'`
  have hclosed : ∀ w, G'.Reachable p w → w = p ∨ w = q := fun w hw =>
    mem_pair_of_reachable_dcj hX hXf hY hYf hpq.symm hw (Or.inl rfl)
  have hnr : ¬ G'.Reachable p (Y p) := by
    intro h
    rcases hclosed _ h with h1 | h1
    · exact hYf p h1
    · exact hpq h1
  have hr2 : (G' ⊔ edge p (Y p)).Reachable q (Y q) := by
    have hm : G' ≤ G' ⊔ edge p (Y p) := le_sup_left
    have hqp' : G'.Reachable q p := by
      have := reachable_left (X := X) (Y := Y') q
      rwa [hqp] at this
    have hrs' : G'.Reachable (Y p) (Y q) := by
      have := reachable_right (X := X) (Y := Y') (Y p)
      rwa [e3] at this
    have he : (G' ⊔ edge p (Y p)).Reachable p (Y p) :=
      Adj.reachable (Or.inr (by simp [edge_adj, (hYf p).symm]))
    exact (hqp'.mono hm).trans (he.trans (hrs'.mono hm))
  have c1 := StatMech.Lattice.card_components_sup_edge_of_reachable G _ _ hr1
  rw [heq, StatMech.Lattice.card_components_sup_edge_of_reachable _ _ _ hr2] at c1
  have c2 := StatMech.Lattice.card_components_sup_edge_of_not_reachable G' _ _ hnr
  change Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1
  omega

omit [DecidableEq V] in
theorem numCycles_le_numCycles_self (X Y : V → V) : numCycles X Y ≤ numCycles Y Y := by
  refine ConnectedComponent.card_le_card_of_le ?_
  intro u v huv
  simp only [breakpointGraph, fromRel_adj] at huv ⊢
  tauto

-- Along a chain of DCJs from `X` ending at `Y`, the number of cycles with `Y` rises by at most
-- one per DCJ.
theorem numCycles_self_le_of_chain (hY : Function.Involutive Y) :
    ∀ (l : List (V → V)) (X : V → V), Function.Involutive X → (X :: l).IsChain IsDCJ →
      (X :: l).getLast? = some Y → numCycles Y Y ≤ numCycles X Y + l.length := by
  intro l
  induction l with
  | nil =>
    intro X _ _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; simp
  | cons X' l ih =>
    intro X hX hc hl
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨p, r, h1, h2, h3, h4, rfl⟩, hc⟩ := hc
    have hX' := dcj_involutive hX h1 h2 h3 h4
    have := ih _ hX' hc (by simpa using hl)
    have := numCycles_dcj_le (Y := Y) hX hY h1 h2 h3 h4
    simp only [List.length_cons]
    omega

-- From a genome `X` covering all vertices to a genome `Y` covering all vertices,
-- `numCycles Y Y - numCycles X Y` DCJs suffice, each acting within one cycle of `X ∪ Y`; so within
-- one component of any `H` whose components contain the adjacencies of `X` and `Y`.
theorem exists_chain (H : SimpleGraph V) (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v)
    (hYH : ∀ v, H.Reachable v (Y v)) :
    ∀ (k : ℕ) (X : V → V), Function.Involutive X → (∀ v, X v ≠ v) → (∀ v, H.Reachable v (X v)) →
      numCycles Y Y = numCycles X Y + k →
      ∃ l : List (V → V), (X :: l).IsChain (IsDCJIn H) ∧ (X :: l).getLast? = some Y ∧
        l.length = k ∧ ∀ Z ∈ X :: l, Function.Involutive Z ∧ (∀ v, Z v ≠ v) ∧
          ∀ v, H.Reachable v (Z v) := by
  -- the step: a DCJ creating an adjacency `{p, Y p}` of `Y`
  have step : ∀ X : V → V, Function.Involutive X → (∀ v, X v ≠ v) → ∀ p, X p ≠ Y p →
      numCycles (dcj X p (Y p)) Y = numCycles X Y + 1 := by
    intro X hX hXf p hp
    rw [numCycles_comm, numCycles_dcj_split hY hX hYf hXf hp, numCycles_comm]
  intro k
  induction k with
  | zero =>
    intro X hX hXf hXH hk
    have hXY : X = Y := by
      funext p
      by_contra hp
      have h1 := step X hX hXf p hp
      have h2 := numCycles_le_numCycles_self (dcj X p (Y p)) Y
      omega
    subst hXY
    exact ⟨[], List.isChain_singleton _, rfl, rfl, fun Z hZ => by
      rw [List.mem_singleton] at hZ; subst hZ; exact ⟨hX, hXf, hXH⟩⟩
  | succ k ih =>
    intro X hX hXf hXH hk
    obtain ⟨p, hp⟩ : ∃ p, X p ≠ Y p := by
      by_contra hcon
      push Not at hcon
      have : X = Y := funext hcon
      subst this; omega
    have h1 : X p ≠ p := hXf p
    have h2 : X (Y p) ≠ Y p := hXf _
    have h3 : p ≠ Y p := (hYf p).symm
    have hX' := dcj_involutive hX h1 h2 h3 hp
    have hX'f := dcj_ne_self hX hXf h3 hp
    have hX'H := reachable_dcj H hX h1 h2 h3 hp hXH (hYH p)
    have hc := step X hX hXf p hp
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := ih _ hX' hX'f hX'H (by omega)
    refine ⟨dcj X p (Y p) :: l, ?_, by simpa using hl2, by simp [hl3], ?_⟩
    · refine List.IsChain.cons_cons ?_ hl1
      exact ⟨p, Y p, h1, h2, h3, hp, rfl, hXH p, hYH p, (hYH p).trans (hXH _)⟩
    · intro Z hZ
      rcases List.mem_cons.1 hZ with rfl | hZ
      · exact ⟨hX, hXf, hXH⟩
      · exact hl4 Z hZ

omit [DecidableEq V] in
-- For a genome `Y` covering all vertices, the cycles of `Y ∪ Y` are its adjacencies:
-- `2 c(Y, Y) = |V|`.
theorem two_mul_numCycles_self (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) :
    2 * numCycles Y Y = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G := breakpointGraph Y Y
  have hsupp : ∀ c : G.ConnectedComponent, c.supp.ncard = 2 := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v =>
      have hs : (G.connectedComponentMk v).supp = {v, Y v} := by
        ext w
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · intro h
          refine mem_of_reachable_of_closed (S := fun x => x = v ∨ x = Y v) ?_ h.symm
            (Or.inl rfl)
          intro a b hab ha
          rw [breakpointGraph_adj hY hY, or_self] at hab
          rcases ha with rfl | rfl
          · exact Or.inr hab.2.symm
          · exact Or.inl (by rw [← hab.2, hY])
        · rintro (rfl | rfl)
          · rfl
          · exact (reachable_left (X := Y) (Y := Y) v).symm
      rw [hs, Set.ncard_pair (hYf v).symm]
  have h := G.sum_connectedComponent_ncard_supp
  simp only [hsupp, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [numCycles, Nat.card_eq_fintype_card]
  linarith

/-- **DCJ distance on the circular breakpoint graph.** The least number `k` of DCJs (`IsDCJ`)
transforming the genome `X` into the genome `Y`: the least length of a list `l` with
`X :: l` a chain of DCJs ending at `Y`; it is `0` when no such chain exists.

Source: A. Bergeron, J. Mixtacki and J. Stoye, WABI 2006, LNBI 4175 (2006) 163–173 (the DCJ
distance); P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries (DCJ distance).
-/
noncomputable def dcjDist (X Y : V → V) : ℕ :=
  sInf {k | ∃ l : List (V → V), (X :: l).IsChain IsDCJ ∧ (X :: l).getLast? = some Y ∧
    l.length = k}

/-- **Intermediate genome in an independent component scenario on the circular breakpoint graph.**
For genomes `A` and `B` on the vertices of their circular breakpoint graph, `M` occurs in a
sorting scenario `A = M₀, M₁, …, M_k = B` of `k = d(A, B)` DCJs (an optimal one, `dcjDist`) in
which every DCJ acts within one cycle of the breakpoint graph: the four extremities of the two
adjacencies it cuts lie on one cycle (`IsDCJIn`).

Source: P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Intermediate genomes,
Properties of intermediate genomes (independent component scenarios). -/
def IsICSIntermediate (A B M : V → V) : Prop :=
  ∃ l : List (V → V), (A :: l).IsChain (IsDCJIn (breakpointGraph A B)) ∧
    (A :: l).getLast? = some B ∧ l.length = dcjDist A B ∧ M ∈ A :: l

/-- For a finite type `V` with decidable equality and fixed-point-free involutions `X` and `Y` on
`V`, a chain of `numCycles Y Y - numCycles X Y` DCJs leads from `X` to `Y`. -/
private theorem exists_chain_numCycles (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) :
    ∃ l : List (V → V), (X :: l).IsChain IsDCJ ∧ (X :: l).getLast? = some Y ∧
      l.length = numCycles Y Y - numCycles X Y := by
  have hle := numCycles_le_numCycles_self X Y
  obtain ⟨l, hc, hl, hlen, -⟩ := exists_chain ⊤ hY hYf (fun _ => reachable_top)
    (numCycles Y Y - numCycles X Y) X hX hXf (fun _ => reachable_top) (by omega)
  exact ⟨l, hc.imp fun _ _ h => h.isDCJ, hl, hlen⟩

-- For genomes `X` and `Y` covering all vertices, the DCJ distance formula on the circular
-- breakpoint graph, `d(X, Y) = n - c(X, Y)`: the case
-- without paths of the formula `d = N - (C + I/2)` of Bergeron, Mixtacki and Stoye (2006), as
-- Feijão (2015, Eq. (1)) uses it on the circular breakpoint graph.
theorem dcjDist_eq (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) :
    dcjDist X Y = Nat.card V / 2 - numCycles X Y := by
  have h2 := two_mul_numCycles_self hY hYf
  have hS : ∀ k ∈ {k | ∃ l : List (V → V), (X :: l).IsChain IsDCJ ∧ (X :: l).getLast? = some Y ∧
      l.length = k}, numCycles Y Y - numCycles X Y ≤ k := by
    rintro k ⟨l', h1, h2, rfl⟩
    have := numCycles_self_le_of_chain hY l' X hX h1 h2
    omega
  have hmem : numCycles Y Y - numCycles X Y ∈ {k | ∃ l : List (V → V),
      (X :: l).IsChain IsDCJ ∧ (X :: l).getLast? = some Y ∧ l.length = k} :=
    exists_chain_numCycles hX hXf hY hYf
  have : dcjDist X Y = numCycles Y Y - numCycles X Y :=
    le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hS)
  omega

end Count

/-! ### Walking around a cycle of the breakpoint graph -/

section Walk

-- `ρ = B ∘ A` moves two steps along the cycle.
def rho (A B : V → V) : V → V := fun w => B (A w)

-- The alternating walk from `v`, starting along the adjacency of `A`.
def walk (A B : V → V) (v : V) (k : ℕ) : V :=
  if k % 2 = 0 then (rho A B)^[k / 2] v else A ((rho A B)^[k / 2] v)

-- Half the length of the cycle through `v`, for genomes covering all vertices.
noncomputable def halfLen (A B : V → V) (v : V) : ℕ := Function.minimalPeriod (rho A B) v

variable {A B : V → V} {v : V}

theorem walk_zero : walk A B v 0 = v := by simp [walk]

theorem walk_succ_of_even {k : ℕ} (hk : k % 2 = 0) : walk A B v (k + 1) = A (walk A B v k) := by
  have h1 : (k + 1) % 2 = 1 := by omega
  have h2 : (k + 1) / 2 = k / 2 := by omega
  simp [walk, hk, h1, h2]

theorem walk_succ_of_odd {k : ℕ} (hk : k % 2 = 1) : walk A B v (k + 1) = B (walk A B v k) := by
  have h1 : (k + 1) % 2 = 0 := by omega
  have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
  simp only [walk, hk, h1, h2, Function.iterate_succ_apply', ite_true, one_ne_zero, ite_false]
  rfl

theorem rho_injective (hA : Function.Involutive A) (hB : Function.Involutive B) :
    Function.Injective (rho A B) :=
  fun _ _ h => hA.injective (hB.injective h)

theorem rho_A_rho (hA : Function.Involutive A) (hB : Function.Involutive B) (w : V) :
    rho A B (A (rho A B w)) = A w := by
  simp only [rho, hA (B (A w)), hB (A w)]

theorem iterate_rho_A_iterate_rho (hA : Function.Involutive A) (hB : Function.Involutive B)
    (j : ℕ) (w : V) : (rho A B)^[j] (A ((rho A B)^[j] w)) = A w := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', rho_A_rho hA hB, ih]

-- For genomes `A` and `B` covering all vertices, the two halves of the walk never meet: `A w` is
-- not of the form `ρ^k w`.
theorem iterate_rho_ne_A (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (k : ℕ) (w : V) :
    (rho A B)^[k] w ≠ A w := by
  intro hk
  have key : ∀ j ≤ k, A ((rho A B)^[j] w) = (rho A B)^[k - j] w := by
    intro j hj
    apply (rho_injective hA hB).iterate j
    rw [iterate_rho_A_iterate_rho hA hB, ← hk, ← Function.iterate_add_apply]
    congr 1; omega
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have := key j (by omega)
    rw [show k - j = j by omega] at this
    exact hAf _ this
  · have := key (j + 1) (by omega)
    rw [show k - (j + 1) = j by omega, Function.iterate_succ_apply'] at this
    apply hBf (A ((rho A B)^[j] w))
    have h2 := congrArg A this
    rw [hA] at h2
    exact h2

theorem halfLen_pos [Finite V] (hA : Function.Involutive A) (hB : Function.Involutive B) :
    0 < halfLen A B v :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((rho_injective hA hB).mem_periodicPts v)

theorem walk_add_period (k : ℕ) : walk A B v (k + 2 * halfLen A B v) = walk A B v k := by
  have h1 : (k + 2 * halfLen A B v) % 2 = k % 2 := by omega
  have h2 : (k + 2 * halfLen A B v) / 2 = k / 2 + halfLen A B v := by omega
  have h3 : (rho A B)^[k / 2 + halfLen A B v] v = (rho A B)^[k / 2] v := by
    rw [Function.iterate_add_apply, halfLen, Function.iterate_minimalPeriod]
  simp only [walk, h1, h2, h3]

theorem walk_injOn (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {i j : ℕ} (hi : i < 2 * halfLen A B v)
    (hj : j < 2 * halfLen A B v) (h : walk A B v i = walk A B v j) : i = j := by
  have inj := @Function.iterate_injOn_Iio_minimalPeriod _ (rho A B) v
  have hi' : i / 2 < halfLen A B v := by omega
  have hj' : j / 2 < halfLen A B v := by omega
  unfold walk at h
  split_ifs at h with h1 h2 h2
  · have := inj hi' hj' h; omega
  · exfalso
    apply iterate_rho_ne_A hA hAf hB hBf (j / 2 + i / 2) v
    rw [← iterate_rho_A_iterate_rho hA hB (j / 2) v, ← h, ← Function.iterate_add_apply]
  · exfalso
    apply iterate_rho_ne_A hA hAf hB hBf (i / 2 + j / 2) v
    rw [← iterate_rho_A_iterate_rho hA hB (i / 2) v, h, ← Function.iterate_add_apply]
  · have := inj hi' hj' (hA.injective h); omega

theorem walk_partners (hA : Function.Involutive A) (hB : Function.Involutive B) (k : ℕ) :
    (A (walk A B v (k + 1)) = walk A B v k ∧ B (walk A B v (k + 1)) = walk A B v (k + 2)) ∨
      (B (walk A B v (k + 1)) = walk A B v k ∧ A (walk A B v (k + 1)) = walk A B v (k + 2)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · left
    rw [walk_succ_of_even hk, hA, walk_succ_of_odd (k := k + 1) (by omega), walk_succ_of_even hk]
    exact ⟨rfl, rfl⟩
  · right
    rw [walk_succ_of_odd hk, hB, walk_succ_of_even (k := k + 1) (by omega), walk_succ_of_odd hk]
    exact ⟨rfl, rfl⟩

theorem B_walk_zero [Finite V] (hA : Function.Involutive A) (hB : Function.Involutive B) :
    B (walk A B v 0) = walk A B v (2 * halfLen A B v - 1) := by
  have hm := halfLen_pos (v := v) hA hB
  have h := walk_succ_of_odd (A := A) (B := B) (v := v) (k := 2 * halfLen A B v - 1) (by omega)
  rw [show 2 * halfLen A B v - 1 + 1 = 0 + 2 * halfLen A B v by omega, walk_add_period] at h
  rw [h, hB]

theorem adj_walk (hAf : ∀ v, A v ≠ v) (hBf : ∀ v, B v ≠ v) (k : ℕ) :
    (breakpointGraph A B).Adj (walk A B v k) (walk A B v (k + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [walk_succ_of_even hk]; exact adj_self_left (hAf _)
  · rw [walk_succ_of_odd hk]; exact adj_self_right (hBf _)

theorem reachable_walk (hAf : ∀ v, A v ≠ v) (hBf : ∀ v, B v ≠ v) (k : ℕ) :
    (breakpointGraph A B).Reachable v (walk A B v k) := by
  induction k with
  | zero => rw [walk_zero]
  | succ k ih => exact ih.trans (adj_walk hAf hBf k).reachable

-- Every vertex of the component of `v` in `A ∪ B` is on the first `2 halfLen` steps of the walk.
theorem exists_walk_of_reachable [Finite V] (hA : Function.Involutive A)
    (hB : Function.Involutive B) {u : V} (h : (breakpointGraph A B).Reachable v u) :
    ∃ k < 2 * halfLen A B v, walk A B v k = u := by
  have hm := halfLen_pos (v := v) hA hB
  refine mem_of_reachable_of_closed (S := fun u => ∃ k < 2 * halfLen A B v, walk A B v k = u)
    ?_ h ⟨0, by omega, walk_zero⟩
  rintro a b hab ⟨k, hk, rfl⟩
  rw [breakpointGraph_adj hA hB] at hab
  obtain ⟨-, hab⟩ := hab
  rcases k with _ | k
  · rcases hab with rfl | rfl
    · exact ⟨1, by omega, (walk_succ_of_even rfl).trans (by rw [walk_zero])⟩
    · exact ⟨2 * halfLen A B v - 1, by omega, (B_walk_zero hA hB).symm⟩
  · have hnext : walk A B v (k + 2) = walk A B v ((k + 2) % (2 * halfLen A B v)) := by
      by_cases hk2 : k + 2 < 2 * halfLen A B v
      · rw [Nat.mod_eq_of_lt hk2]
      · rw [show k + 2 = 0 + 2 * halfLen A B v by omega, walk_add_period]; simp
    rcases walk_partners (v := v) hA hB k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hab with rfl | rfl
    · exact ⟨k, by omega, h1.symm⟩
    · exact ⟨_, Nat.mod_lt _ (by omega), (h2.trans hnext).symm⟩
    · exact ⟨_, Nat.mod_lt _ (by omega), (h2.trans hnext).symm⟩
    · exact ⟨k, by omega, h1.symm⟩

-- A path along the walk avoiding the deleted vertices.
theorem delGraph_reachable_walk (hAf : ∀ v, A v ≠ v) (hBf : ∀ v, B v ≠ v) {W : V → Prop}
    {a b : ℕ} (hab : a ≤ b)
    (hW : ∀ i, a ≤ i → i ≤ b → ¬ W (walk A B v i)) :
    (delGraph A B W).Reachable (walk A B v a) (walk A B v b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    refine (ih fun i h1 h2 => hW i h1 (by omega)).trans (Adj.reachable ?_)
    have hadj := adj_walk (v := v) hAf hBf b
    simp only [breakpointGraph, delGraph, fromRel_adj] at hadj ⊢
    refine ⟨hadj.1, ?_⟩
    rcases hadj.2 with h | h
    · exact Or.inl ⟨hW b hab (by omega), hW (b + 1) (by omega) le_rfl, h⟩
    · exact Or.inr ⟨hW (b + 1) (by omega) le_rfl, hW b hab (by omega), h⟩

-- The open arc of the walk between steps `a` and `c` is closed in the graph with the walk's
-- vertices at `a` and `c` deleted.
theorem mem_arc_of_reachable (hA : Function.Involutive A) (hB : Function.Involutive B)
    {a c : ℕ} {u w : V}
    (h : (delGraph A B fun x => x = walk A B v a ∨ x = walk A B v c).Reachable u w)
    (hu : ∃ k, a < k ∧ k < c ∧ walk A B v k = u) : ∃ k, a < k ∧ k < c ∧ walk A B v k = w := by
  refine mem_of_reachable_of_closed (S := fun x => ∃ k, a < k ∧ k < c ∧ walk A B v k = x) ?_ h hu
  rintro x y hxy ⟨k, hk1, hk2, rfl⟩
  simp only [delGraph, fromRel_adj] at hxy
  obtain ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := hxy
  all_goals
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases walk_partners (v := v) hA hB k' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases h3 with h3 | h3
    · rw [e1] at h3; subst h3
      refine ⟨k', ?_, by omega, rfl⟩
      by_contra hk; exact h2 (Or.inl (by rw [show k' = a by omega]))
    · rw [e2] at h3; subst h3
      refine ⟨k' + 2, by omega, ?_, rfl⟩
      by_contra hk; exact h2 (Or.inr (by rw [show k' + 2 = c by omega]))
  · rcases h3 with h3 | h3
    · rw [e2] at h3; subst h3
      refine ⟨k' + 2, by omega, ?_, rfl⟩
      by_contra hk; exact h2 (Or.inr (by rw [show k' + 2 = c by omega]))
    · rw [e1] at h3; subst h3
      refine ⟨k', ?_, by omega, rfl⟩
      by_contra hk; exact h2 (Or.inl (by rw [show k' = a by omega]))
  · rcases h3 with h3 | h3
    · rw [← h3, hA] at e1; subst e1
      refine ⟨k', ?_, by omega, rfl⟩
      by_contra hk; exact h1 (Or.inl (by rw [show k' = a by omega]))
    · rw [← h3, hB] at e2; subst e2
      refine ⟨k' + 2, by omega, ?_, rfl⟩
      by_contra hk; exact h1 (Or.inr (by rw [show k' + 2 = c by omega]))
  · rcases h3 with h3 | h3
    · rw [← h3, hA] at e2; subst e2
      refine ⟨k' + 2, by omega, ?_, rfl⟩
      by_contra hk; exact h1 (Or.inr (by rw [show k' + 2 = c by omega]))
    · rw [← h3, hB] at e1; subst e1
      refine ⟨k', ?_, by omega, rfl⟩
      by_contra hk; exact h1 (Or.inl (by rw [show k' = a by omega]))

/-- For fixed-point-free involutions `A` and `B` and a map `M` with `NoncrossingChords A B M`, let
`a < b < c < 2 halfLen A B v` be steps of the walk from `v` with `M` moving the vertices at `a` and
`b`, and the vertex at `c` equal to `M` of the vertex at `a`. Then `M` of the vertex at `b` is the
vertex at some step strictly between `a` and `c`. -/
private theorem exists_mem_arc_of_noncrossingChords (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {M : V → V}
    (hNC : NoncrossingChords A B M) {a b c : ℕ} (hMa : M (walk A B v a) ≠ walk A B v a)
    (hMb : M (walk A B v b) ≠ walk A B v b) (hab : a < b) (hbc : b < c)
    (hc : c < 2 * halfLen A B v) (hw : walk A B v c = M (walk A B v a)) :
    ∃ j, a < j ∧ j < c ∧ walk A B v j = M (walk A B v b) := by
  have hyx : walk A B v b ≠ walk A B v a := fun h => by
    have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
  have hyMx : walk A B v b ≠ M (walk A B v a) := fun h => by
    rw [← hw] at h
    have := walk_injOn hA hAf hB hBf (by omega) hc h; omega
  have hxy : (breakpointGraph A B).Reachable (walk A B v a) (walk A B v b) :=
    (reachable_walk hAf hBf a).symm.trans (reachable_walk hAf hBf b)
  have h := hNC _ _ hMa hMb hyx hyMx hxy
  rw [← hw] at h
  exact mem_arc_of_reachable hA hB h ⟨b, hab, hbc, rfl⟩

-- For genomes `A` and `B` covering all vertices, deleting the two ends of an adjacency `{p, A p}`
-- that is not one of `B` leaves the rest of its cycle connected: `B p` and `B (A p)` stay
-- connected.
theorem reachable_delGraph_pair [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {p : V} (hp : A p ≠ B p) :
    (delGraph A B fun x => x = p ∨ x = A p).Reachable (B p) (B (A p)) := by
  set s := B (A p) with hs
  have hm := halfLen_pos (v := s) hA hB
  set L := 2 * halfLen A B s with hL
  have e1 : walk A B s (L - 1) = A p := by
    rw [hL, ← B_walk_zero hA hB, walk_zero, hs, hB]
  have e2 : walk A B s (L - 2) = p := by
    have h := walk_succ_of_even (A := A) (B := B) (v := s) (k := L - 2) (by omega)
    rw [show L - 2 + 1 = L - 1 by omega, e1] at h
    rw [← hA (walk A B s (L - 2)), ← h, hA]
  have hm2 : 2 ≤ halfLen A B s := by
    by_contra hcon
    have h1 : halfLen A B s = 1 := by omega
    have h := walk_succ_of_even (A := A) (B := B) (v := s) (k := 0) rfl
    rw [show (0 + 1 : ℕ) = L - 1 by omega, e1, walk_zero] at h
    have : s = p := hA.injective h.symm
    apply hp
    have h2 := congrArg B this
    rw [hs, hB] at h2
    exact h2
  have e3 : walk A B s (L - 3) = B p := by
    have h := walk_succ_of_odd (A := A) (B := B) (v := s) (k := L - 3) (by omega)
    rw [show L - 3 + 1 = L - 2 by omega, e2] at h
    rw [h, hB]
  have hpath := delGraph_reachable_walk (v := s) (W := fun x => x = p ∨ x = A p) hAf hBf
    (Nat.zero_le (L - 3)) ?_
  · rw [walk_zero, e3] at hpath
    exact hpath.symm
  intro i _ hi
  rintro (h | h)
  · rw [← e2] at h; have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
  · rw [← e1] at h; have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega

end Walk

-- Reachability is carried along a map sending adjacent vertices to connected ones.
private theorem reachable_map_of {G H : SimpleGraph V} (φ : V → V)
    (hφ : ∀ a b, G.Adj a b → H.Reachable (φ a) (φ b)) {u w : V} (h : G.Reachable u w) :
    H.Reachable (φ u) (φ w) := by
  rw [reachable_iff_reflTransGen] at h ⊢
  exact Relation.ReflTransGen.lift' φ (fun a b hab => (reachable_iff_reflTransGen _ _).1
    (hφ a b hab)) u w h

theorem delGraph_false (X Y : V → V) : delGraph X Y (fun _ => False) = breakpointGraph X Y := by
  ext u v
  simp [delGraph, breakpointGraph]

theorem delGraph_adj {X Y : V → V} (hX : Function.Involutive X) (hY : Function.Involutive Y)
    {W : V → Prop} {u v : V} :
    (delGraph X Y W).Adj u v ↔ u ≠ v ∧ ¬ W u ∧ ¬ W v ∧ (X u = v ∨ Y u = v) := by
  simp only [delGraph, fromRel_adj]
  constructor
  · rintro ⟨h, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact ⟨h, h1, h2, h3⟩
    · refine ⟨h, h2, h1, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl (by rw [← h3, hX])
      · exact Or.inr (by rw [← h3, hY])
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, Or.inl ⟨h1, h2, h3⟩⟩

/-! ### Contracting an adjacency shared by `A` and `M` -/

section Transfer

variable [DecidableEq V]

variable {A B : V → V} {p : V}

-- For genomes `A` and `B` covering all vertices: after the DCJ `B' = dcj B p (A p)` on `B`, which
-- makes `{p, A p}` an adjacency of `B` and joins `B p` to `B (A p)`, the graphs with the vertices
-- of `W` deleted connect the same vertices outside `{p, A p}`, as long as `p, A p ∉ W`.
theorem delGraph_dcj_reachable_iff (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (hp : A p ≠ B p) {W : V → Prop}
    (hWp : ¬ W p) (hWq : ¬ W (A p)) {x y : V} (hx1 : x ≠ p) (hx2 : x ≠ A p) (hy1 : y ≠ p)
    (hy2 : y ≠ A p) :
    (delGraph A (dcj B p (A p)) W).Reachable x y ↔ (delGraph A B W).Reachable x y := by
  set q := A p with hq
  set B' := dcj B p q with hB'
  have hpq : p ≠ q := (hAf p).symm
  have hqp : A q = p := hA p
  have hB'inv : Function.Involutive B' := dcj_involutive hB (hBf p) (hBf q) hpq hp.symm
  have e1 : B' p = q := dcj_apply_left B p q
  have e2 : B' q = p := dcj_apply_right hpq
  have e3 : B' (B p) = B q := dcj_apply_left_partner (hBf p) hp.symm
  have e4 : B' (B q) = B p := dcj_apply_right_partner hB (hBf q) hpq hp.symm
  have e5 : ∀ u, u ≠ p → u ≠ q → u ≠ B p → u ≠ B q → B' u = B u :=
    fun u h1 h2 h3 h4 => dcj_apply_of_ne h1 h2 h3 h4
  have hBpp : B p ≠ p := hBf p
  have hBpq : B p ≠ q := hp.symm
  have hBqq : B q ≠ q := hBf q
  have hBqp : B q ≠ p := fun h => hp (by rw [← h, hB])
  have hBpBq : B p ≠ B q := fun h => hpq (hB.injective h)
  have hG := fun {u v : V} => delGraph_adj (W := W) (u := u) (v := v) hA hB
  have hH := fun {u v : V} => delGraph_adj (W := W) (u := u) (v := v) hA hB'inv
  constructor
  · intro h
    have key := reachable_map_of (G := delGraph A B' W) (H := delGraph A B W)
      (fun u => if u = p ∨ u = q then x else u) ?_ h
    · simpa [hx1, hx2, hy1, hy2] using key
    intro a b hab
    obtain ⟨hne, hWa, hWb, h⟩ := hH.1 hab
    by_cases ha : a = p ∨ a = q
    · have hb : b = p ∨ b = q := by
        rcases ha with rfl | rfl <;> rcases h with h | h
        · exact Or.inr h.symm
        · exact Or.inr (e1.symm.trans h).symm
        · exact Or.inl (hqp.symm.trans h).symm
        · exact Or.inl (e2.symm.trans h).symm
      simp only [ha, hb, ite_true]; rfl
    · have hb : ¬ (b = p ∨ b = q) := by
        push Not at ha ⊢
        constructor
        · intro hb
          rcases h with h | h
          · exact ha.2 (by rw [hq, ← hb, ← h, hA])
          · exact ha.2 (by rw [← e1, ← hb, ← h, hB'inv])
        · intro hb
          rcases h with h | h
          · exact ha.1 (by rw [← hA a, h, hb, hqp])
          · exact ha.1 (by rw [← hB'inv a, h, hb, e2])
      simp only [ha, hb, ite_false]
      push Not at ha hb
      rcases h with h | h
      · exact (hG.2 ⟨hne, hWa, hWb, Or.inl h⟩).reachable
      by_cases har : a = B p
      · subst har
        rw [e3] at h; subst h
        exact (hG.2 ⟨hBpp, hWa, hWp, Or.inr (hB p)⟩).reachable.trans
          ((hG.2 ⟨hpq, hWp, hWq, Or.inl rfl⟩).reachable.trans
            (hG.2 ⟨hBqq.symm, hWq, hWb, Or.inr rfl⟩).reachable)
      by_cases has : a = B q
      · subst has
        rw [e4] at h; subst h
        exact (hG.2 ⟨hBqq, hWa, hWq, Or.inr (hB q)⟩).reachable.trans
          ((hG.2 ⟨hpq.symm, hWq, hWp, Or.inl hqp⟩).reachable.trans
            (hG.2 ⟨hBpp.symm, hWp, hWb, Or.inr rfl⟩).reachable)
      rw [e5 a ha.1 ha.2 har has] at h
      exact (hG.2 ⟨hne, hWa, hWb, Or.inr h⟩).reachable
  · intro h
    classical
    let φ : V → V := fun u =>
      if u = p then (if W (B p) then (if W (B q) then p else B q) else B p)
      else if u = q then (if W (B q) then (if W (B p) then p else B p) else B q) else u
    have hφp : φ p = if W (B p) then (if W (B q) then p else B q) else B p := by simp [φ]
    have hφq : φ q = if W (B q) then (if W (B p) then p else B p) else B q := by
      simp [φ, hpq.symm]
    have hφ : ∀ u, u ≠ p → u ≠ q → φ u = u := fun u h1 h2 => by simp [φ, h1, h2]
    have hpq' : (delGraph A B' W).Reachable (φ p) (φ q) := by
      rw [hφp, hφq]
      by_cases h1 : W (B p) <;> by_cases h2 : W (B q) <;>
        simp only [h1, h2, ite_true, ite_false] <;> try exact Reachable.rfl
      exact (hH.2 ⟨hBpBq, h1, h2, Or.inr e3⟩).reachable
    have key := reachable_map_of (G := delGraph A B W) (H := delGraph A B' W) φ ?_ h
    · rwa [hφ x hx1 hx2, hφ y hy1 hy2] at key
    -- adjacent vertices go to connected ones
    have half : ∀ a b, a ≠ b → ¬ W a → ¬ W b → (A a = b ∨ B a = b) →
        (delGraph A B' W).Reachable (φ a) (φ b) := by
      intro a b hne hWa hWb h
      by_cases ha1 : a = p
      · subst ha1
        rcases h with h | h
        · subst h; exact hpq'
        · subst h
          rw [hφp, hφ (B a) hBpp hBpq]
          simp only [hWb, ite_false]
          rfl
      by_cases ha2 : a = q
      · subst ha2
        rcases h with h | h
        · rw [hqp] at h; subst h; exact hpq'.symm
        · subst h
          rw [hφq, hφ (B q) hBqp hBqq]
          simp only [hWb, ite_false]
          rfl
      rw [hφ a ha1 ha2]
      rcases h with h | h
      · have hb1 : b ≠ p := fun hb => ha2 (by rw [hq, ← hb, ← h, hA])
        have hb2 : b ≠ q := fun hb => ha1 (by rw [← hA a, h, hb, hqp])
        rw [hφ b hb1 hb2]
        exact (hH.2 ⟨hne, hWa, hWb, Or.inl h⟩).reachable
      by_cases hb1 : b = p
      · subst hb1
        have : a = B b := by rw [← h, hB]
        subst this
        rw [hφp]
        simp only [hWa, ite_false]
        rfl
      by_cases hb2 : b = q
      · subst hb2
        have : a = B q := by rw [← h, hB]
        subst this
        rw [hφq]
        simp only [hWa, ite_false]
        rfl
      rw [hφ b hb1 hb2]
      have har : a ≠ B p := fun h' => hb1 (by rw [← h, h', hB])
      have has : a ≠ B q := fun h' => hb2 (by rw [← h, h', hB])
      exact (hH.2 ⟨hne, hWa, hWb, Or.inr ((e5 a ha1 ha2 har has).trans h)⟩).reachable
    intro a b hab
    obtain ⟨hne, hWa, hWb, h⟩ := hG.1 hab
    exact half a b hne hWa hWb h

end Transfer

section Contract

variable [DecidableEq V]

variable {A B M : V → V} {p : V}

omit [DecidableEq V] in
theorem delGraph_comm (X Y : V → V) (W : V → Prop) : delGraph X Y W = delGraph Y X W := by
  ext u v
  simp only [delGraph, fromRel_adj]
  tauto

omit [DecidableEq V] in
theorem noncrossingChords_comm : NoncrossingChords A B M ↔ NoncrossingChords B A M := by
  simp only [NoncrossingChords, breakpointGraph_comm A B, delGraph_comm A B]

-- For genomes `A` and `B` covering all vertices, contracting a chord `{p, A p} = {p, M p}` of `M`
-- that is not an adjacency of `B` keeps the adjacencies of `M` within cycles.
theorem reachable_dcj_of_reachable (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (hM : Function.Involutive M)
    (hMp : M p = A p) (hp : A p ≠ B p) (hin : ∀ v, (breakpointGraph A B).Reachable v (M v))
    (v : V) : (breakpointGraph A (dcj B p (A p))).Reachable v (M v) := by
  by_cases hv : v = p ∨ v = A p
  · rcases hv with hv | hv <;> subst hv
    · rw [hMp]; exact reachable_left _
    · have : M (A p) = p := by rw [← hMp, hM]
      rw [this]; exact (reachable_left p).symm
  push Not at hv
  have h1 : M v ≠ p := fun h => hv.2 (by rw [← hMp, ← h, hM])
  have h2 : M v ≠ A p := fun h => hv.1 (by rw [← hM v, h, ← hMp, hM])
  rw [← delGraph_false] at hin ⊢
  exact (delGraph_dcj_reachable_iff hA hAf hB hBf hp (W := fun _ => False) id id hv.1 hv.2 h1
    h2).2 (hin v)

-- For genomes `A` and `B` covering all vertices, and assuming every adjacency of `M` lies within a
-- component of `A ∪ B`, contracting a chord `{p, A p} = {p, M p}` of `M` that is not an adjacency
-- of `B` keeps the chords of `M` non-crossing, and back.
theorem noncrossingChords_dcj_iff [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (hM : Function.Involutive M)
    (hMp : M p = A p) (hp : A p ≠ B p) (hin : ∀ v, (breakpointGraph A B).Reachable v (M v)) :
    NoncrossingChords A (dcj B p (A p)) M ↔ NoncrossingChords A B M := by
  set q := A p with hq
  set B' := dcj B p q with hB'
  have hpq : p ≠ q := (hAf p).symm
  have hqp : A q = p := hA p
  have hMq : M q = p := by have := hM p; rwa [hMp] at this
  have hB'inv : Function.Involutive B' := dcj_involutive hB (hBf p) (hBf q) hpq hp.symm
  have hout : ∀ u, u ≠ p → u ≠ q → M u ≠ p ∧ M u ≠ q := fun u h1 h2 =>
    ⟨fun h => h2 (by rw [← hM u, h, hMp]), fun h => h1 (by rw [← hM u, h, hMq])⟩
  have hin' := reachable_dcj_of_reachable hA hAf hB hBf hM hMp hp hin
  have hpair := fun {u w : V} (h : (breakpointGraph A B').Reachable u w) =>
    mem_pair_of_reachable_dcj (u := u) (w := w) hA hAf hB hBf hp h
  -- the transfer lemma, with nothing or a chord deleted
  have hT0 : ∀ {x y : V}, x ≠ p → x ≠ q → y ≠ p → y ≠ q →
      ((breakpointGraph A B').Reachable x y ↔ (breakpointGraph A B).Reachable x y) := by
    intro x y hx1 hx2 hy1 hy2
    rw [← delGraph_false, ← delGraph_false]
    exact delGraph_dcj_reachable_iff hA hAf hB hBf hp id id hx1 hx2 hy1 hy2
  have hT : ∀ {x y z : V}, x ≠ p → x ≠ q → M x ≠ p → M x ≠ q → y ≠ p → y ≠ q → z ≠ p →
      z ≠ q → ((delGraph A B' fun u => u = x ∨ u = M x).Reachable y z ↔
        (delGraph A B fun u => u = x ∨ u = M x).Reachable y z) := by
    intro x y z hx1 hx2 hMx1 hMx2 hy1 hy2 hz1 hz2
    refine delGraph_dcj_reachable_iff hA hAf hB hBf hp ?_ ?_ hy1 hy2 hz1 hz2
    · rintro (h | h)
      · exact hx1 h.symm
      · exact hMx1 h.symm
    · rintro (h | h)
      · exact hx2 h.symm
      · exact hMx2 h.symm
  constructor
  · intro hNC x y hx hy hyx hyMx hxy
    by_cases hyp : y = p ∨ y = q
    · -- the chord `{y, M y}` is `{p, q}`: its ends are adjacent
      have hMy : M y = A y := by
        rcases hyp with h | h
        · rw [h, hMp]
        · rw [h, hMq, hqp]
      rw [hMy]
      refine Adj.reachable ((delGraph_adj hA hB).2 ⟨(hAf y).symm, ?_, ?_, Or.inl rfl⟩)
      · rintro (h | h)
        · exact hyx h
        · exact hyMx h
      · rintro (h | h)
        · exact hyMx (by rw [← h, ← hMy, hM])
        · exact hyx (by rw [← hM x, ← h, ← hMy, hM])
    push Not at hyp
    obtain ⟨hMy1, hMy2⟩ := hout y hyp.1 hyp.2
    by_cases hxp : x = p ∨ x = q
    · -- the chord `{x, M x}` is `{p, q}`
      have hW : (fun u => u = x ∨ u = M x) = (fun u => u = p ∨ u = q) := by
        funext u
        rcases hxp with rfl | rfl
        · rw [hMp]
        · rw [hMq, or_comm]
      rw [hW]
      have h2 : (delGraph A B' fun u => u = p ∨ u = q).Reachable y (M y) := by
        have key := reachable_map_of (G := breakpointGraph A B')
          (H := delGraph A B' fun u => u = p ∨ u = q)
          (fun u => if u = p ∨ u = q then y else u) ?_ (hin' y)
        · simpa [hyp.1, hyp.2, hMy1, hMy2] using key
        intro a b hab
        by_cases ha : a = p ∨ a = q
        · have hb := hpair hab.reachable ha
          rw [ite_eq_left ha, ite_eq_left hb]
        · have hb : ¬ (b = p ∨ b = q) := fun hb => ha (hpair hab.symm.reachable hb)
          rw [ite_eq_right ha, ite_eq_right hb]
          rw [breakpointGraph_adj hA hB'inv] at hab
          exact Adj.reachable ((delGraph_adj hA hB'inv).2 ⟨hab.1, ha, hb, hab.2⟩)
      refine reachable_map_of (G := delGraph A B' fun u => u = p ∨ u = q) id ?_ h2
      intro a b hab
      obtain ⟨hne, ha, hb, h⟩ := (delGraph_adj hA hB'inv).1 hab
      push Not at ha hb
      rcases h with h | h
      · exact Adj.reachable ((delGraph_adj hA hB).2 ⟨hne, by tauto, by tauto, Or.inl h⟩)
      have hRS := reachable_delGraph_pair hA hAf hB hBf hp
      by_cases ha1 : a = B p
      · subst ha1
        rw [hB', dcj_apply_left_partner (hBf p) hp.symm] at h
        subst h; exact hRS
      by_cases ha2 : a = B q
      · subst ha2
        rw [hB', dcj_apply_right_partner hB (hBf q) hpq hp.symm] at h
        subst h; exact hRS.symm
      rw [hB', dcj_apply_of_ne ha.1 ha.2 ha1 ha2] at h
      exact Adj.reachable ((delGraph_adj hA hB).2 ⟨hne, by tauto, by tauto, Or.inr h⟩)
    push Not at hxp
    obtain ⟨hMx1, hMx2⟩ := hout x hxp.1 hxp.2
    exact (hT hxp.1 hxp.2 hMx1 hMx2 hyp.1 hyp.2 hMy1 hMy2).1
      (hNC x y hx hy hyx hyMx ((hT0 hxp.1 hxp.2 hyp.1 hyp.2).2 hxy))
  · intro hNC x y hx hy hyx hyMx hxy
    have hxp : ¬ (x = p ∨ x = q) := by
      intro hxp
      rcases hpair hxy hxp with h | h <;> rcases hxp with h' | h'
      · exact hyx (h.trans h'.symm)
      · exact hyMx (by rw [h, h', hMq])
      · exact hyMx (by rw [h, h', hMp])
      · exact hyx (h.trans h'.symm)
    have hyp : ¬ (y = p ∨ y = q) := fun hyp => hxp (hpair hxy.symm hyp)
    push Not at hxp hyp
    obtain ⟨hMx1, hMx2⟩ := hout x hxp.1 hxp.2
    obtain ⟨hMy1, hMy2⟩ := hout y hyp.1 hyp.2
    exact (hT hxp.1 hxp.2 hMx1 hMx2 hyp.1 hyp.2 hMy1 hMy2).2
      (hNC x y hx hy hyx hyMx ((hT0 hxp.1 hxp.2 hyp.1 hyp.2).1 hxy))

end Contract

/-! ### Matchings without a chord along the cycle -/

section Small

variable {X Y : V → V}

-- A shared adjacency `{p, X p} = {p, Y p}` is a whole cycle of `X ∪ Y`.
theorem eq_or_eq_of_reachable_of_eq (hX : Function.Involutive X) (hY : Function.Involutive Y)
    {p u : V} (hp : X p = Y p) (h : (breakpointGraph X Y).Reachable p u) : u = p ∨ u = X p := by
  refine mem_of_reachable_of_closed (S := fun w => w = p ∨ w = X p) ?_ h (Or.inl rfl)
  intro a b hab ha
  rw [breakpointGraph_adj hX hY] at hab
  obtain ⟨-, h⟩ := hab
  rcases ha with ha | ha <;> rcases h with h | h
  · right; rw [← h, ha]
  · right; rw [← h, ha, hp]
  · left; rw [← h, ha, hX]
  · left; rw [← h, ha, hp, hY]

-- In a cycle of `X ∪ Y` that is not a shared adjacency no vertex has `X v = Y v`.
theorem ne_of_reachable_of_ne (hX : Function.Involutive X) (hY : Function.Involutive Y)
    {v w : V} (hv : X v ≠ Y v) (h : (breakpointGraph X Y).Reachable v w) : X w ≠ Y w := by
  intro hw
  rcases eq_or_eq_of_reachable_of_eq hX hY hw h.symm with h1 | h1
  · subst h1; exact hv hw
  · apply hv; rw [h1, hX, hw, hY]

-- Cycle counting for genomes `X` and `Y` covering all vertices:
-- `4 c(X, Y) ≤ |V| + |{v | X v = Y v}|`, as a cycle is a shared adjacency or has at least four
-- vertices; and `|{v | X v = Y v}| + 2 ≤ 2 c(X, Y)` when `X ≠ Y`.
theorem numCycles_bounds [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) :
    4 * numCycles X Y ≤ Nat.card V + Nat.card {v // X v = Y v} ∧
      ((∃ v, X v ≠ Y v) → Nat.card {v // X v = Y v} + 2 ≤ 2 * numCycles X Y) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set G := breakpointGraph X Y
  let S : G.ConnectedComponent → Finset V := fun c => Finset.univ.filter fun w =>
    G.connectedComponentMk w = c
  let T : G.ConnectedComponent → Finset V := fun c => Finset.univ.filter fun w =>
    X w = Y w ∧ G.connectedComponentMk w = c
  have hV : Nat.card V = ∑ c, (S c).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hE : Nat.card {v // X v = Y v} = ∑ c, (T c).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext w
    simp [T]
  have hc : ∀ c, ((S c).card = 2 ∧ (T c).card = 2) ∨ (4 ≤ (S c).card ∧ (T c).card = 0) := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v =>
      by_cases hv : X v = Y v
      · left
        have hS : S (G.connectedComponentMk v) = {v, X v} := by
          ext w
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.eq,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; exact eq_or_eq_of_reachable_of_eq hX hY hv h.symm
          · rintro (h | h)
            · rw [h]
            · rw [h]; exact (reachable_left v).symm
        have hT : T (G.connectedComponentMk v) = {v, X v} := by
          rw [← hS]
          ext w
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.eq]
          constructor
          · exact fun h => h.2
          · intro h
            refine ⟨?_, h⟩
            rcases eq_or_eq_of_reachable_of_eq hX hY hv h.symm with h1 | h1
            · rw [h1]; exact hv
            · rw [h1, hX, hv, hY]
        rw [hS, hT, Finset.card_pair (hXf v).symm]
        exact ⟨rfl, rfl⟩
      · right
        refine ⟨?_, ?_⟩
        · have hsub : ({v, X v, Y v, X (Y v)} : Finset V) ⊆ S (G.connectedComponentMk v) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.eq]
            rcases hw with rfl | rfl | rfl | rfl
            · rfl
            · exact (reachable_left v).symm
            · exact (reachable_right v).symm
            · exact ((reachable_right v).trans (reachable_left _)).symm
          refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
          have h1 : X (Y v) ≠ v := fun h => hv (by
            have := congrArg X h; rw [hX] at this; exact this.symm)
          have h2 : X (Y v) ≠ X v := fun h => hYf v (hX.injective h)
          have h3 : X (Y v) ≠ Y v := hXf _
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair h3.symm]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hv, h2.symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(hXf v).symm, (hYf v).symm, h1.symm⟩
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.eq] at hw
          exact ne_of_reachable_of_ne hX hY hv hw.2.symm hw.1
  have hnum : numCycles X Y = Fintype.card G.ConnectedComponent := by
    rw [numCycles, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hV, hE, hnum, ← Finset.sum_add_distrib, Finset.card_univ.symm, Finset.card_eq_sum_ones,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rcases hc c with h | h <;> omega
  · rintro ⟨v, hv⟩
    rw [hE, hnum, ← Finset.card_univ, Finset.card_eq_sum_ones, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (G.connectedComponentMk v)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (G.connectedComponentMk v))]
    have h0 : (T (G.connectedComponentMk v)).card = 0 := by
      rcases hc (G.connectedComponentMk v) with h | h
      · exfalso
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (T (G.connectedComponentMk v)).card)
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.eq] at hw
        exact ne_of_reachable_of_ne hX hY hv hw.2.symm hw.1
      · exact h.2
    have hle : ∑ c ∈ Finset.univ.erase (G.connectedComponentMk v), (T c).card ≤
        ∑ c ∈ Finset.univ.erase (G.connectedComponentMk v), 2 * 1 :=
      Finset.sum_le_sum fun c _ => by rcases hc c with h | h <;> omega
    omega

-- For genomes `A` and `B` covering all vertices and a genome `M` covering all vertices whose
-- adjacencies are non-crossing chords within the cycles of `A ∪ B`: if the cycle through `v` is not
-- a shared adjacency, it carries a chord of `M` joining two consecutive vertices of the cycle,
-- which is then an adjacency of `A` or of `B`.
theorem exists_short_chord [Finite V] {A B M : V → V} (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v)
    (hMf : ∀ v, M v ≠ v) (hin : ∀ v, (breakpointGraph A B).Reachable v (M v))
    (hNC : NoncrossingChords A B M) {v : V} (hv : A v ≠ B v) :
    ∃ p, (M p = A p ∨ M p = B p) ∧ A p ≠ B p ∧ (breakpointGraph A B).Reachable v p := by
  have key : ∀ g i j, i < j → j < 2 * halfLen A B v → j - i = g →
      walk A B v j = M (walk A B v i) →
      ∃ p, (M p = A p ∨ M p = B p) ∧ (breakpointGraph A B).Reachable v p := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro i j hij hj hg hw
      by_cases hj1 : j = i + 1
      · subst hj1
        refine ⟨walk A B v i, ?_, reachable_walk hAf hBf i⟩
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi
        · left; rw [← hw, walk_succ_of_even hi]
        · right; rw [← hw, walk_succ_of_odd hi]
      · obtain ⟨j', hj'1, hj'2, hj'3⟩ := exists_mem_arc_of_noncrossingChords hA hAf hB hBf hNC
          (hMf _) (hMf _) (Nat.lt_succ_self i) (by omega) hj hw
        have hj'b : j' ≠ i + 1 := fun h' => hMf (walk A B v (i + 1)) (by rw [← hj'3, h'])
        exact ih (j' - (i + 1)) (by omega) (i + 1) j' (by omega) (by omega) rfl hj'3
  obtain ⟨j, hj, hwj⟩ := exists_walk_of_reachable hA hB (hin v)
  have hj0 : j ≠ 0 := fun h => hMf v (by rw [← hwj, h, walk_zero])
  obtain ⟨p, hp, hvp⟩ := key j 0 j (by omega) hj (by omega) (by rw [hwj, walk_zero])
  exact ⟨p, hp, ne_of_reachable_of_ne hA hB hv hvp, hvp⟩

end Small

/-! ### The cycle inequality -/

-- For genomes `A` and `B` covering all vertices and a genome `M` covering all vertices whose
-- adjacencies lie within cycles of `A ∪ B`,
-- `c(A, M) + c(M, B) ≤ n + c(A, B)` (with `2n = |V|`), with equality exactly when the chords
-- of `M` do not cross (Feijão 2015, Lemmas 2 and 3). The proof contracts a chord of `M` that is
-- an adjacency of `A` or `B` by one DCJ on the other genome, which keeps both sides of the
-- inequality balanced; if there is none, `M` crosses and the inequality is strict.
private theorem cycle_inequality_aux [Finite V] : ∀ (m : ℕ) (A B M : V → V),
    Function.Involutive A → (∀ v, A v ≠ v) → Function.Involutive B → (∀ v, B v ≠ v) →
    Function.Involutive M → (∀ v, M v ≠ v) → (∀ v, (breakpointGraph A B).Reachable v (M v)) →
    Nat.card V - 2 * numCycles A B = m →
    2 * (numCycles A M + numCycles M B) ≤ Nat.card V + 2 * numCycles A B ∧
      (2 * (numCycles A M + numCycles M B) = Nat.card V + 2 * numCycles A B ↔
        NoncrossingChords A B M) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B M hA hAf hB hBf hM hMf hin hm
  have hBB := two_mul_numCycles_self hB hBf
  have hAB := numCycles_le_numCycles_self A B
  by_cases hne : ∃ v, A v ≠ B v
  swap
  · -- `A = B`, so `M = A`
    push Not at hne
    have hMA : ∀ v, M v = A v := by
      intro v
      rcases eq_or_eq_of_reachable_of_eq hA hB (hne v) (hin v) with h | h
      · exact absurd h (hMf v)
      · exact h
    have hBA : B = A := funext fun v => (hne v).symm
    have hMA' : M = A := funext hMA
    subst hBA hMA'
    refine ⟨by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
    intro x y _ _ hyx hyMx hxy
    rcases eq_or_eq_of_reachable_of_eq hM hM rfl hxy with h | h
    · exact absurd h hyx
    · exact absurd h hyMx
  by_cases hb : ∃ p, M p = A p ∧ A p ≠ B p
  · -- contract the chord `{p, A p}` by a DCJ on `B`
    obtain ⟨p, hMp, hp⟩ := hb
    have hB' := dcj_involutive hB (hBf p) (hBf (A p)) (hAf p).symm hp.symm
    have hB'f := dcj_ne_self hB hBf (hAf p).symm hp.symm
    have c1 : numCycles A (dcj B p (A p)) = numCycles A B + 1 :=
      numCycles_dcj_split hA hB hAf hBf hp.symm
    have c2 : numCycles M (dcj B p (A p)) = numCycles M B + 1 := by
      have := numCycles_dcj_split hM hB hMf hBf (p := p) (by rw [hMp]; exact hp.symm)
      rwa [hMp] at this
    have hB'B' := two_mul_numCycles_self hB' hB'f
    have hAB' := numCycles_le_numCycles_self A (dcj B p (A p))
    obtain ⟨h1, h2⟩ := ih (Nat.card V - 2 * numCycles A (dcj B p (A p))) (by omega) A
      (dcj B p (A p)) M hA hAf hB' hB'f hM hMf
      (reachable_dcj_of_reachable hA hAf hB hBf hM hMp hp hin) rfl
    rw [noncrossingChords_dcj_iff hA hAf hB hBf hM hMp hp hin, c1, c2] at h2
    rw [c1, c2] at h1
    exact ⟨by omega, by rw [← h2]; omega⟩
  by_cases hc : ∃ p, M p = B p ∧ A p ≠ B p
  · -- contract the chord `{p, B p}` by a DCJ on `A`, with the roles of `A` and `B` exchanged
    obtain ⟨p, hMp, hp⟩ := hc
    have hA' := dcj_involutive hA (hAf p) (hAf (B p)) (hBf p).symm hp
    have hA'f := dcj_ne_self hA hAf (hBf p).symm hp
    have hinBA : ∀ v, (breakpointGraph B A).Reachable v (M v) := by
      rw [breakpointGraph_comm]; exact hin
    have c1 : numCycles B (dcj A p (B p)) = numCycles B A + 1 :=
      numCycles_dcj_split hB hA hBf hAf hp
    have c2 : numCycles M (dcj A p (B p)) = numCycles M A + 1 := by
      have := numCycles_dcj_split hM hA hMf hAf (p := p) (by rw [hMp]; exact hp)
      rwa [hMp] at this
    have hA'A' := two_mul_numCycles_self hA' hA'f
    have hBA' := numCycles_le_numCycles_self B (dcj A p (B p))
    have hABc := numCycles_comm A B
    obtain ⟨h1, h2⟩ := ih (Nat.card V - 2 * numCycles B (dcj A p (B p))) (by omega) B
      (dcj A p (B p)) M hB hBf hA' hA'f hM hMf
      (reachable_dcj_of_reachable hB hBf hA hAf hM hMp hp.symm hinBA) rfl
    rw [noncrossingChords_dcj_iff hB hBf hA hAf hM hMp hp.symm hinBA, c1, c2,
      ← noncrossingChords_comm] at h2
    rw [c1, c2] at h1
    have e1 := numCycles_comm M A
    have e2 := numCycles_comm B M
    exact ⟨by omega, by rw [← h2]; omega⟩
  -- no chord of `M` along a cycle that is not a shared adjacency: the inequality is strict
  push Not at hb hc
  have hEA : ∀ v, A v = M v ↔ A v = B v := by
    intro v
    constructor
    · intro h; exact hb v h.symm
    · intro h
      rcases eq_or_eq_of_reachable_of_eq hA hB h (hin v) with h1 | h1
      · exact absurd h1 (hMf v)
      · exact h1.symm
  have hEB : ∀ v, M v = B v ↔ A v = B v := by
    intro v
    constructor
    · exact hc v
    · intro h; rw [← h]; exact ((hEA v).2 h).symm
  have hcardA : Nat.card {v // A v = M v} = Nat.card {v // A v = B v} :=
    Nat.card_congr (Equiv.subtypeEquivRight hEA)
  have hcardB : Nat.card {v // M v = B v} = Nat.card {v // A v = B v} :=
    Nat.card_congr (Equiv.subtypeEquivRight hEB)
  obtain ⟨b1, -⟩ := numCycles_bounds hA hAf hM hMf
  obtain ⟨b2, -⟩ := numCycles_bounds hM hMf hB hBf
  obtain ⟨-, b3⟩ := numCycles_bounds hA hAf hB hBf
  have b4 := b3 hne
  have hlt : 2 * (numCycles A M + numCycles M B) < Nat.card V + 2 * numCycles A B := by omega
  refine ⟨hlt.le, ⟨fun h => absurd h hlt.ne, fun hNC => ?_⟩⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨p, hp1, hp2, -⟩ := exists_short_chord hA hAf hB hBf hMf hin hNC hv
  exfalso
  rcases hp1 with h | h
  · exact hp2 (hb p h)
  · exact hp2 (hc p h)

-- The cycle inequality: for genomes `A` and `B` covering all vertices and a genome `M` covering
-- all vertices whose adjacencies lie within cycles of `A ∪ B`, `c(A, M) + c(M, B) ≤ n + c(A, B)`,
-- with equality exactly when the chords of `M` do not cross.
theorem cycle_inequality [Finite V] {A B M : V → V} (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v)
    (hM : Function.Involutive M) (hMf : ∀ v, M v ≠ v)
    (hin : ∀ v, (breakpointGraph A B).Reachable v (M v)) :
    2 * (numCycles A M + numCycles M B) ≤ Nat.card V + 2 * numCycles A B ∧
      (2 * (numCycles A M + numCycles M B) = Nat.card V + 2 * numCycles A B ↔
        NoncrossingChords A B M) :=
  cycle_inequality_aux _ A B M hA hAf hB hBf hM hMf hin rfl

/-! ### Intermediate genomes -/

section Intermediate

variable [DecidableEq V]

-- A chain from `X` through `M` to `Y` splits at `M`.
private theorem chain_split {α : Type*} {R : α → α → Prop} {M Y : α} :
    ∀ (l : List α) (X : α), (X :: l).IsChain R → (X :: l).getLast? = some Y → M ∈ X :: l →
      ∃ l₁ l₂ : List α, (X :: l₁).IsChain R ∧ (X :: l₁).getLast? = some M ∧
        (M :: l₂).IsChain R ∧ (M :: l₂).getLast? = some Y ∧ l₁.length + l₂.length = l.length := by
  intro l
  induction l with
  | nil =>
    intro X hc hl hM
    rw [List.mem_singleton] at hM
    subst hM
    exact ⟨[], [], hc, rfl, hc, hl, rfl⟩
  | cons X' l ih =>
    intro X hc hl hM
    by_cases hMX : M = X
    · subst hMX
      exact ⟨[], X' :: l, List.isChain_singleton _, rfl, hc, hl, by simp⟩
    · have hM' : M ∈ X' :: l := (List.mem_cons.1 hM).resolve_left hMX
      rw [List.isChain_cons_cons] at hc
      obtain ⟨l₁, l₂, h1, h2, h3, h4, h5⟩ := ih X' hc.2 (by simpa using hl) hM'
      refine ⟨X' :: l₁, l₂, List.IsChain.cons_cons hc.1 h1, by simpa using h2, h3, h4, ?_⟩
      simp only [List.length_cons]; omega

-- Two chains, from `X` to `M` and from `M` to `Y`, join into one.
private theorem chain_join {α : Type*} {R : α → α → Prop} {M : α} (l₂ : List α)
    (hc₂ : (M :: l₂).IsChain R) :
    ∀ (l₁ : List α) (X : α), (X :: l₁).IsChain R → (X :: l₁).getLast? = some M →
      (X :: (l₁ ++ l₂)).IsChain R ∧ (X :: (l₁ ++ l₂)).getLast? = (M :: l₂).getLast? := by
  intro l₁
  induction l₁ with
  | nil =>
    intro X _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ⟨hc₂, rfl⟩
  | cons X' l₁ ih =>
    intro X hc hl
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h1, h2⟩ := ih X' hc.2 (by simpa using hl)
    refine ⟨List.IsChain.cons_cons hc.1 h1, ?_⟩
    rw [← h2]
    simp

-- Along a chain of DCJs within the components of `H` that starts from a genome covering all
-- vertices whose adjacencies lie within the components of `H`, every genome covers all vertices
-- and has its adjacencies within the components of `H`.
theorem chain_props (H : SimpleGraph V) : ∀ (l : List (V → V)) (X : V → V),
    Function.Involutive X → (∀ v, X v ≠ v) → (∀ v, H.Reachable v (X v)) →
    (X :: l).IsChain (IsDCJIn H) →
    ∀ Z ∈ X :: l, Function.Involutive Z ∧ (∀ v, Z v ≠ v) ∧ ∀ v, H.Reachable v (Z v) := by
  intro l
  induction l with
  | nil =>
    intro X hX hXf hXH _ Z hZ
    rw [List.mem_singleton] at hZ
    subst hZ
    exact ⟨hX, hXf, hXH⟩
  | cons X' l ih =>
    intro X hX hXf hXH hc Z hZ
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨p, r, h1, h2, h3, h4, rfl, hr1, hr2, hr3⟩, hc⟩ := hc
    rcases List.mem_cons.1 hZ with rfl | hZ
    · exact ⟨hX, hXf, hXH⟩
    exact ih _ (dcj_involutive hX h1 h2 h3 h4) (dcj_ne_self hX hXf h3 h4)
      (reachable_dcj H hX h1 h2 h3 h4 hXH hr2) hc Z hZ

-- For genomes `X` and `Y` covering all vertices, a DCJ cutting adjacencies on two different
-- cycles of `X ∪ Y` merges them, so it does not raise the number of cycles.
theorem numCycles_dcj_le_of_not_reachable [Finite V] {X Y : V → V} {p r : V}
    (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) (hY : Function.Involutive Y)
    (hYf : ∀ v, Y v ≠ v) (hpr : p ≠ r) (hXpr : X p ≠ r)
    (hnr : ¬ (breakpointGraph X Y).Reachable p r) :
    numCycles (dcj X p r) Y ≤ numCycles X Y := by
  have hX' := dcj_involutive hX (hXf p) (hXf r) hpr hXpr
  set G := breakpointGraph X Y
  set G' := breakpointGraph (dcj X p r) Y
  -- `p` and `X p` stay connected after the DCJ, along the rest of their cycle
  have hpq : G'.Reachable p (X p) := by
    by_cases hpy : X p = Y p
    · rw [hpy]; exact reachable_right p
    have key : ∀ w, (delGraph X Y fun x => x = p ∨ x = X p).Reachable (Y p) w →
        G'.Reachable (Y p) w ∧ G.Reachable p w := by
      intro w hw
      refine mem_of_reachable_of_closed (S := fun w => G'.Reachable (Y p) w ∧ G.Reachable p w)
        ?_ hw ⟨Reachable.rfl, reachable_right p⟩
      rintro a b hab ⟨ha1, ha2⟩
      obtain ⟨hne, hWa, -, h⟩ := (delGraph_adj hX hY).1 hab
      have hGab : G.Adj a b := (breakpointGraph_adj hX hY).2 ⟨hne, h⟩
      refine ⟨ha1.trans (Adj.reachable ((breakpointGraph_adj hX' hY).2 ⟨hne, ?_⟩)),
        ha2.trans hGab.reachable⟩
      rcases h with h | h
      · left
        have h1 : a ≠ r := fun h' => hnr (h' ▸ ha2)
        have h2 : a ≠ X r := fun h' =>
          hnr (ha2.trans (h' ▸ (reachable_left (X := X) (Y := Y) r).symm))
        push Not at hWa
        rw [dcj_apply_of_ne hWa.1 h1 hWa.2 h2, h]
      · exact Or.inr h
    have h1 := (key _ (reachable_delGraph_pair hX hXf hY hYf hpy)).1
    exact (reachable_right (X := dcj X p r) (Y := Y) p).trans
      (h1.trans (reachable_right (X := dcj X p r) (Y := Y) (X p)).symm)
  have c1 := card_dcj_sup_edge_le hX hY (hXf p) (hXf r) hpr hXpr
  rw [StatMech.Lattice.card_components_sup_edge_of_reachable _ _ _ hpq] at c1
  exact c1

-- Along a chain of DCJs from a genome `X` covering all vertices to a genome `Y` covering all
-- vertices that raises the number of cycles with `Y` by one at every DCJ, every DCJ acts within
-- one cycle of the current genome and `Y`, hence within one component of `H` when the components
-- of `H` contain the adjacencies of `X` and of `Y`.
theorem isChain_isDCJIn_of_tight [Finite V] (H : SimpleGraph V) {Y : V → V}
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) (hYH : ∀ v, H.Reachable v (Y v)) :
    ∀ (l : List (V → V)) (X : V → V), Function.Involutive X → (∀ v, X v ≠ v) →
      (∀ v, H.Reachable v (X v)) → (X :: l).IsChain IsDCJ → (X :: l).getLast? = some Y →
      numCycles Y Y = numCycles X Y + l.length → (X :: l).IsChain (IsDCJIn H) := by
  intro l
  induction l with
  | nil => intro X _ _ _ _ _ _; exact List.isChain_singleton _
  | cons X' l ih =>
    intro X hX hXf hXH hc hl ht
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨p, r, h1, h2, h3, h4, rfl⟩, hc⟩ := hc
    have hX' := dcj_involutive hX h1 h2 h3 h4
    have hl' : (dcj X p r :: l).getLast? = some Y := by simpa using hl
    have e1 := numCycles_self_le_of_chain hY l _ hX' hc hl'
    have e2 := numCycles_dcj_le (Y := Y) hX hY h1 h2 h3 h4
    simp only [List.length_cons] at ht
    have hreach : (breakpointGraph X Y).Reachable p r := by
      by_contra hnr
      have := numCycles_dcj_le_of_not_reachable hX hXf hY hYf h3 h4 hnr
      omega
    have hHpr : H.Reachable p r := by
      refine reachable_map_of id (fun a b hab => ?_) hreach
      obtain ⟨-, h | h⟩ := (breakpointGraph_adj hX hY).1 hab
      · rw [← h]; exact hXH a
      · rw [← h]; exact hYH a
    refine List.IsChain.cons_cons ⟨p, r, h1, h2, h3, h4, rfl, hXH p, hHpr, hHpr.trans (hXH r)⟩
      (ih _ hX' (dcj_ne_self hX hXf h3 h4) (reachable_dcj H hX h1 h2 h3 h4 hXH hHpr) hc hl'
        (by omega))

-- For genomes `A` and `B` covering all vertices, every optimal scenario is an independent
-- component scenario: `M` is an intermediate genome in an independent component scenario exactly
-- when it occurs in some sorting scenario of `d(A, B)` DCJs from `A` to `B`.
theorem isICSIntermediate_iff_mem_optimal [Finite V] {A B M : V → V}
    (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B)
    (hBf : ∀ v, B v ≠ v) :
    IsICSIntermediate A B M ↔ ∃ l : List (V → V), (A :: l).IsChain IsDCJ ∧
      (A :: l).getLast? = some B ∧ l.length = dcjDist A B ∧ M ∈ A :: l := by
  constructor
  · rintro ⟨l, hc, hl, hlen, hM⟩
    exact ⟨l, hc.imp fun _ _ h => h.isDCJ, hl, hlen, hM⟩
  · rintro ⟨l, hc, hl, hlen, hM⟩
    have hdist := dcjDist_eq hA hAf hB hBf
    have hBB := two_mul_numCycles_self hB hBf
    have hAB := numCycles_le_numCycles_self A B
    exact ⟨l, isChain_isDCJIn_of_tight _ hB hBf (fun v => reachable_right v) l A hA hAf
      (fun v => reachable_left v) hc hl (by omega), hl, hlen, hM⟩

-- Feijão's Theorem 1: for genomes `A` and `B` covering all vertices, the intermediate genomes in
-- independent component scenarios are the genomes covering all vertices whose adjacencies are
-- non-crossing chords of the cycles.
theorem isICSIntermediate_iff [Finite V] {A B M : V → V} (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v)
    (hM : Function.Involutive M) :
    IsICSIntermediate A B M ↔ (∀ v, M v ≠ v) ∧ (∀ v, (breakpointGraph A B).Reachable v (M v)) ∧
      NoncrossingChords A B M := by
  have hAH : ∀ v, (breakpointGraph A B).Reachable v (A v) := fun v => reachable_left v
  have hBH : ∀ v, (breakpointGraph A B).Reachable v (B v) := fun v => reachable_right v
  have hdist := dcjDist_eq hA hAf hB hBf
  have hBB := two_mul_numCycles_self hB hBf
  have hAB := numCycles_le_numCycles_self A B
  constructor
  · rintro ⟨l, hc, hl, hlen, hMl⟩
    obtain ⟨-, hMf, hin⟩ := chain_props _ l A hA hAf hAH hc M hMl
    have hineq := cycle_inequality hA hAf hB hBf hM hMf hin
    obtain ⟨l₁, l₂, h1, h2, h3, h4, h5⟩ := chain_split l A hc hl hMl
    have e1 := numCycles_self_le_of_chain hM l₁ A hA (h1.imp fun _ _ h => h.isDCJ) h2
    have e2 := numCycles_self_le_of_chain hB l₂ M hM (h3.imp fun _ _ h => h.isDCJ) h4
    have hMM := two_mul_numCycles_self hM hMf
    refine ⟨hMf, hin, hineq.2.1 ?_⟩
    omega
  · rintro ⟨hMf, hin, hNC⟩
    have hineq := (cycle_inequality hA hAf hB hBf hM hMf hin).2.2 hNC
    have hMM := two_mul_numCycles_self hM hMf
    have hAM := numCycles_le_numCycles_self A M
    have hMB := numCycles_le_numCycles_self M B
    obtain ⟨l₁, hc₁, hl₁, hlen₁, -⟩ := exists_chain (breakpointGraph A B) hM hMf hin
      (numCycles M M - numCycles A M) A hA hAf hAH (by omega)
    obtain ⟨l₂, hc₂, hl₂, hlen₂, -⟩ := exists_chain (breakpointGraph A B) hB hBf hBH
      (numCycles B B - numCycles M B) M hM hMf hin (by omega)
    obtain ⟨hc, hl⟩ := chain_join l₂ hc₂ l₁ A hc₁ hl₁
    refine ⟨l₁ ++ l₂, hc, hl.trans hl₂, ?_, ?_⟩
    · rw [List.length_append, hlen₁, hlen₂, hdist]; omega
    · have hMl := List.mem_of_getLast? hl₁
      rcases List.mem_cons.1 hMl with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl h)))

end Intermediate

/-! ### Positions on a cycle -/

section Position

variable {A B : V → V} {v : V}

open Classical in
-- The position of `u` on the walk from `v`.
noncomputable def pos (A B : V → V) (v u : V) : ℕ :=
  if h : ∃ k < 2 * halfLen A B v, walk A B v k = u then Nat.find h else 0

-- A chord diagram read in positions along the walk from `v`.
noncomputable def toPositions (A B : V → V) (v : V) (N : V → V) : ℕ → ℕ := fun i =>
  if i < 2 * halfLen A B v then pos A B v (N (walk A B v i)) else i

open Classical in
-- A matching of positions drawn on the cycle through `v`.
noncomputable def ofPositions (A B : V → V) (v : V) (f : ℕ → ℕ) : V → V := fun u =>
  if (breakpointGraph A B).Reachable v u then walk A B v (f (pos A B v u)) else u

theorem pos_spec [Finite V] (hA : Function.Involutive A) (hB : Function.Involutive B) {u : V}
    (h : (breakpointGraph A B).Reachable v u) :
    pos A B v u < 2 * halfLen A B v ∧ walk A B v (pos A B v u) = u := by
  classical
  have he := exists_walk_of_reachable hA hB h
  rw [pos, dite_eq_left he]
  exact Nat.find_spec he

theorem pos_walk [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {k : ℕ} (hk : k < 2 * halfLen A B v) :
    pos A B v (walk A B v k) = k := by
  obtain ⟨h1, h2⟩ := pos_spec (v := v) hA hB (reachable_walk hAf hBf k)
  exact walk_injOn hA hAf hB hBf h1 hk h2

-- For genomes `A` and `B` covering all vertices, the cycle through `v` has `2 halfLen A B v`
-- vertices.
theorem card_supp [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) :
    Nat.card ((breakpointGraph A B).connectedComponentMk v).supp = 2 * halfLen A B v := by
  classical
  rw [← Nat.card_fin (2 * halfLen A B v)]
  refine Nat.card_congr
    { toFun := fun u => ⟨pos A B v u, (pos_spec hA hB ((ConnectedComponent.mem_supp_iff _ _).1
        u.2 |> ConnectedComponent.eq.1 |>.symm)).1⟩
      invFun := fun k => ⟨walk A B v k, (ConnectedComponent.mem_supp_iff _ _).2
        (ConnectedComponent.eq.2 (reachable_walk hAf hBf k).symm)⟩
      left_inv := fun u => Subtype.ext (pos_spec hA hB ((ConnectedComponent.mem_supp_iff _ _).1
        u.2 |> ConnectedComponent.eq.1 |>.symm)).2
      right_inv := fun k => Fin.ext (pos_walk hA hAf hB hBf k.2) }

theorem reachable_of_same_side [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {a b c d : ℕ} (hac : a < c)
    (hc : c < 2 * halfLen A B v) (hb : b < 2 * halfLen A B v) (hd : d < 2 * halfLen A B v)
    (hb1 : b ≠ a) (hb2 : b ≠ c) (hd1 : d ≠ a) (hd2 : d ≠ c)
    (hside : (a < b ∧ b < c) ↔ (a < d ∧ d < c)) :
    (delGraph A B fun u => u = walk A B v a ∨ u = walk A B v c).Reachable (walk A B v b)
      (walk A B v d) := by
  set L := 2 * halfLen A B v
  -- a path along an interval of positions avoiding `a` and `c`
  have path : ∀ i j, i ≤ j → j < L → (∀ k, i ≤ k → k ≤ j → k ≠ a ∧ k ≠ c) →
      (delGraph A B fun u => u = walk A B v a ∨ u = walk A B v c).Reachable (walk A B v i)
        (walk A B v j) := by
    intro i j hij hj hk
    refine delGraph_reachable_walk hAf hBf hij fun k h1 h2 => ?_
    rintro (h | h)
    · exact (hk k h1 h2).1 (walk_injOn hA hAf hB hBf (by omega) (by omega) h)
    · exact (hk k h1 h2).2 (walk_injOn hA hAf hB hBf (by omega) (by omega) h)
  have main : ∀ b d, b ≤ d → b < L → d < L → b ≠ a → b ≠ c → d ≠ a → d ≠ c →
      ((a < b ∧ b < c) ↔ (a < d ∧ d < c)) →
      (delGraph A B fun u => u = walk A B v a ∨ u = walk A B v c).Reachable (walk A B v b)
        (walk A B v d) := by
    intro b d hbd hb hd hb1 hb2 hd1 hd2 hside
    by_cases hin : a < b ∧ b < c
    · have hin' := hside.1 hin
      exact path b d hbd hd fun k h1 h2 => ⟨by omega, by omega⟩
    have hin' : ¬ (a < d ∧ d < c) := fun h => hin (hside.2 h)
    by_cases hba : b < a
    · by_cases hda : d < a
      · exact path b d hbd hd fun k h1 h2 => ⟨by omega, by omega⟩
      -- around the cycle through the vertex at position `0`
      have hdc : c < d := by omega
      have h1 := path 0 b (Nat.zero_le _) hb fun k h1 h2 => ⟨by omega, by omega⟩
      have h2 := path d (L - 1) (by omega) (by omega) fun k h1 h2 => ⟨by omega, by omega⟩
      have h3 : (delGraph A B fun u => u = walk A B v a ∨ u = walk A B v c).Adj (walk A B v 0)
          (walk A B v (L - 1)) := by
        rw [delGraph_adj hA hB]
        refine ⟨fun h => ?_, ?_, ?_, Or.inr (B_walk_zero hA hB)⟩
        · have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
        · rintro (h | h)
          · have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
          · have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
        · rintro (h | h)
          · have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
          · have := walk_injOn hA hAf hB hBf (by omega) (by omega) h; omega
      exact h1.symm.trans (h3.reachable.trans h2.symm)
    · exact path b d hbd hd fun k h1 h2 => ⟨by omega, by omega⟩
  rcases le_total b d with hbd | hdb
  · exact main b d hbd hb hd hb1 hb2 hd1 hd2 hside
  · exact (main d b hdb hd hb hd1 hd2 hb1 hb2 hside.symm).symm

-- For genomes `A` and `B` covering all vertices, reading positions along the walk turns a
-- non-crossing chord diagram on the cycle through `v` into a noncrossing perfect matching of
-- `{0, …, 2 halfLen - 1}`.
theorem isNCMatching_of_isChordDiagramOn [Finite V] (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {N : V → V}
    (hN : IsChordDiagramOn A B ((breakpointGraph A B).connectedComponentMk v) N) :
    NoncrossingPartition.IsNCMatching (2 * halfLen A B v) (toPositions A B v N) := by
  obtain ⟨hinv, hin, -, hNC⟩ := hN
  unfold toPositions
  set L := 2 * halfLen A B v
  set G := breakpointGraph A B
  have hK : ∀ u, G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable v u :=
    fun u => by rw [ConnectedComponent.eq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hNi : ∀ i, G.Reachable v (N (walk A B v i)) := fun i =>
    (hK _).1 (hin _ ((hK _).2 (reachable_walk hAf hBf i))).2
  have hp : ∀ i, pos A B v (N (walk A B v i)) < L ∧
      walk A B v (pos A B v (N (walk A B v i))) = N (walk A B v i) := fun i =>
    pos_spec hA hB (hNi i)
  have hne : ∀ i, N (walk A B v i) ≠ walk A B v i := fun i =>
    (hin _ ((hK _).2 (reachable_walk hAf hBf i))).1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a b hab hb => ?_, fun i hi => ?_⟩
  · simp only [hi, ite_true]; exact (hp i).1
  · simp only [hi, ite_true]
    intro h
    have := (hp i).2
    rw [h] at this
    exact hne i this.symm
  · simp only [hi, ite_true, (hp i).1, (hp i).2]
    rw [hinv]
    exact pos_walk hA hAf hB hBf hi
  · have ha : a < L := by
      by_contra ha
      simp only [ha, ite_false] at hb
      omega
    simp only [ha, ite_true] at hb ⊢
    have hbL : b < L := by have := (hp a).1; omega
    simp only [hbL, ite_true]
    obtain ⟨j, hj1, hj2, hj3⟩ := exists_mem_arc_of_noncrossingChords hA hAf hB hBf hNC (hne a)
      (hne b) hab hb (hp a).1 (hp a).2
    rw [← hj3, pos_walk hA hAf hB hBf (by have := (hp a).1; omega)]
    exact ⟨hj1, hj2⟩
  · simp only [show ¬ i < L by omega, ite_false]

-- Conversely, for genomes `A` and `B` covering all vertices, a noncrossing perfect matching of the
-- positions is a non-crossing chord diagram on the cycle through `v`.
theorem isChordDiagramOn_of_isNCMatching [Finite V] (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) {f : ℕ → ℕ}
    (hf : NoncrossingPartition.IsNCMatching (2 * halfLen A B v) f) :
    IsChordDiagramOn A B ((breakpointGraph A B).connectedComponentMk v) (ofPositions A B v f) := by
  set L := 2 * halfLen A B v
  set G := breakpointGraph A B
  have hK : ∀ u, G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable v u :=
    fun u => by rw [ConnectedComponent.eq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  set N := ofPositions A B v f with hNdef
  have hNr : ∀ u, G.Reachable v u → N u = walk A B v (f (pos A B v u)) := fun u h => by
    simp only [hNdef, ofPositions]; exact ite_eq_left h
  have hNn : ∀ u, ¬ G.Reachable v u → N u = u := fun u h => by
    simp only [hNdef, ofPositions]; exact ite_eq_right h
  have hfL : ∀ u, G.Reachable v u → f (pos A B v u) < L := fun u h =>
    hf.lt _ (pos_spec hA hB h).1
  have hNw : ∀ u, G.Reachable v u → G.Reachable v (N u) := fun u h => by
    rw [hNr u h]; exact reachable_walk hAf hBf _
  have hinv : Function.Involutive N := by
    intro u
    by_cases h : G.Reachable v u
    · rw [hNr _ (hNw u h), hNr u h, pos_walk hA hAf hB hBf (hfL u h),
        hf.invol _ (pos_spec hA hB h).1, (pos_spec hA hB h).2]
    · rw [hNn u h, hNn u h]
  have hNne : ∀ u, G.Reachable v u → N u ≠ u := fun u h hu => by
    rw [hNr u h] at hu
    have h2 := (pos_spec hA hB h).2
    have := walk_injOn hA hAf hB hBf (hfL u h) (pos_spec hA hB h).1 (hu.trans h2.symm)
    exact hf.ne _ (pos_spec hA hB h).1 this
  refine ⟨hinv, fun u hu => ⟨hNne u ((hK u).1 hu), (hK _).2 (hNw u ((hK u).1 hu))⟩,
    fun u hu => hNn u (fun h => hu ((hK u).2 h)), ?_⟩
  intro x y hx hy hyx hyMx _
  have hxr : G.Reachable v x := by by_contra h; exact hx (hNn x h)
  have hyr : G.Reachable v y := by by_contra h; exact hy (hNn y h)
  obtain ⟨hxa, hxw⟩ := pos_spec hA hB hxr
  obtain ⟨hyb, hyw⟩ := pos_spec hA hB hyr
  have hNx := hNr x hxr
  have hNy := hNr y hyr
  generalize pos A B v x = a at hxa hxw hNx
  generalize pos A B v y = b at hyb hyw hNy
  rw [hNx, hNy]
  rw [hNx] at hyMx
  subst hxw hyw
  have hba : b ≠ a := fun h => hyx (by rw [h])
  have hba' : b ≠ f a := fun h => hyMx (by rw [h])
  have hfa : f a ≠ a := hf.ne a hxa
  have hfb1 : f b ≠ a := fun h => hba' (by rw [← h, hf.invol b hyb])
  have hfb2 : f b ≠ f a := fun h => hba (by rw [← hf.invol b hyb, h, hf.invol a hxa])
  have hfaL := hf.lt a hxa
  have hfbL := hf.lt b hyb
  rcases Nat.lt_or_gt_of_ne hfa with hlt | hlt
  · -- `f a < a`
    have hW : (fun u => u = walk A B v a ∨ u = walk A B v (f a)) =
        (fun u => u = walk A B v (f a) ∨ u = walk A B v a) := by
      funext u; rw [or_comm]
    rw [hW]
    refine reachable_of_same_side hA hAf hB hBf hlt hxa hyb hfbL hba' hba hfb2 hfb1 ?_
    have := hf.invol a hxa
    constructor
    · rintro ⟨h1, h2⟩
      have := hf.nested (f a) b h1 (by rwa [hf.invol a hxa])
      rw [hf.invol a hxa] at this
      exact this
    · rintro ⟨h1, h2⟩
      have := hf.nested (f a) (f b) h1 (by rwa [hf.invol a hxa])
      rw [hf.invol a hxa, hf.invol b hyb] at this
      exact this
  · refine reachable_of_same_side hA hAf hB hBf hlt hfaL hyb hfbL hba hba' hfb1 hfb2 ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact hf.nested a b h1 h2
    · rintro ⟨h1, h2⟩
      have := hf.nested a (f b) h1 h2
      rw [hf.invol b hyb] at this
      exact this

-- For genomes `A` and `B` covering all vertices, the non-crossing chord diagrams on the cycle
-- through `v` are counted by `C_{halfLen}`.
theorem card_chordDiagramOn [Finite V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) (v : V) :
    Nat.card {N // IsChordDiagramOn A B ((breakpointGraph A B).connectedComponentMk v) N} =
      catalan (halfLen A B v) := by
  classical
  set G := breakpointGraph A B
  have hK : ∀ u, G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable v u :=
    fun u => by rw [ConnectedComponent.eq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  let e : {N // IsChordDiagramOn A B (G.connectedComponentMk v) N} ≃
      NoncrossingPartition.NCMatching (2 * halfLen A B v) :=
    { toFun := fun N => ⟨toPositions A B v N.1, isNCMatching_of_isChordDiagramOn hA hAf hB hBf N.2⟩
      invFun := fun f => ⟨ofPositions A B v f.1,
        isChordDiagramOn_of_isNCMatching hA hAf hB hBf f.2⟩
      left_inv := by
        rintro ⟨N, hinv, hin, hout, hNC⟩
        apply Subtype.ext
        funext u
        simp only [ofPositions]
        by_cases h : G.Reachable v u
        · rw [ite_eq_left h]
          obtain ⟨h1, h2⟩ := pos_spec hA hB h
          have hNu : G.Reachable v (N u) := (hK _).1 (hin u ((hK u).2 h)).2
          simp only [toPositions, h1, ite_true, h2]
          exact (pos_spec hA hB hNu).2
        · rw [ite_eq_right h]
          exact (hout u fun h' => h ((hK u).1 h')).symm
      right_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext i
        simp only [toPositions]
        by_cases hi : i < 2 * halfLen A B v
        · rw [ite_eq_left hi]
          have hw := reachable_walk (v := v) hAf hBf i
          simp only [ofPositions, ite_eq_left hw, pos_walk hA hAf hB hBf hi]
          exact pos_walk hA hAf hB hBf (hf.lt i hi)
        · rw [ite_eq_right hi]
          exact (hf.fix i (by omega)).symm }
  rw [Nat.card_congr e, NoncrossingPartition.card_ncMatching]
  simp

end Position

section Optimal

variable [DecidableEq V]

variable {X Y : V → V}

theorem dcjDist_le_of_chain {l : List (V → V)} (hc : (X :: l).IsChain IsDCJ)
    (hl : (X :: l).getLast? = some Y) : dcjDist X Y ≤ l.length :=
  Nat.sInf_le ⟨l, hc, hl, rfl⟩

theorem exists_chain_dcjDist [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) :
    ∃ l : List (V → V), (X :: l).IsChain IsDCJ ∧ (X :: l).getLast? = some Y ∧
      l.length = dcjDist X Y := by
  have h2 := two_mul_numCycles_self hY hYf
  obtain ⟨l, hc, hl, hlen⟩ := exists_chain_numCycles hX hXf hY hYf
  refine ⟨l, hc, hl, ?_⟩
  rw [hlen, dcjDist_eq hX hXf hY hYf]
  omega

-- For genomes `A` and `B` covering all vertices, a genome covering all vertices lies on an optimal
-- sorting scenario exactly when `d(A, M) + d(M, B) = d(A, B)`.
theorem mem_optimal_iff {A B M : V → V} [Finite V] (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v)
    (hM : Function.Involutive M) (hMf : ∀ v, M v ≠ v) :
    (∃ l : List (V → V), (A :: l).IsChain IsDCJ ∧ (A :: l).getLast? = some B ∧
      l.length = dcjDist A B ∧ M ∈ A :: l) ↔ dcjDist A M + dcjDist M B = dcjDist A B := by
  obtain ⟨l₁, hc₁, hl₁, hlen₁⟩ := exists_chain_dcjDist hA hAf hM hMf
  obtain ⟨l₂, hc₂, hl₂, hlen₂⟩ := exists_chain_dcjDist hM hMf hB hBf
  obtain ⟨hc, hl⟩ := chain_join l₂ hc₂ l₁ A hc₁ hl₁
  have htri : dcjDist A B ≤ dcjDist A M + dcjDist M B := by
    have := dcjDist_le_of_chain hc (hl.trans hl₂)
    rwa [List.length_append, hlen₁, hlen₂] at this
  constructor
  · rintro ⟨l, hc', hl', hlen, hMl⟩
    obtain ⟨m₁, m₂, h1, h2, h3, h4, h5⟩ := chain_split l A hc' hl' hMl
    have := dcjDist_le_of_chain h1 h2
    have := dcjDist_le_of_chain h3 h4
    omega
  · intro h
    refine ⟨l₁ ++ l₂, hc, hl.trans hl₂, by rw [List.length_append, hlen₁, hlen₂, h], ?_⟩
    have hMl := List.mem_of_getLast? hl₁
    rcases List.mem_cons.1 hMl with h' | h'
    · exact List.mem_cons.2 (Or.inl h')
    · exact List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl h')))

end Optimal

/-! ### Counting intermediate genomes -/

section Counting

variable [DecidableEq V]

variable {A B : V → V}

-- For genomes `A` and `B` covering all vertices, the intermediate genomes in independent
-- component scenarios are counted by `∏_K C_{|K|/2}` over the cycles `K` of the breakpoint graph.
theorem card_isICSIntermediate [Fintype V] (hA : Function.Involutive A) (hAf : ∀ v, A v ≠ v)
    (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) :
    Nat.card {M // IsICSIntermediate A B M} =
      ∏ K : (breakpointGraph A B).ConnectedComponent, catalan (Nat.card K.supp / 2) := by
  classical
  let P : (V → V) → Prop := fun M => Function.Involutive M ∧ (∀ v, M v ≠ v) ∧
    (∀ v, (breakpointGraph A B).Reachable v (M v)) ∧ NoncrossingChords A B M
  have hiff : ∀ M, IsICSIntermediate A B M ↔ P M := by
    intro M
    constructor
    · intro h
      have hM : Function.Involutive M := by
        obtain ⟨l, hc, -, -, hMl⟩ := h
        exact (chain_props _ l A hA hAf (fun v => reachable_left v) hc M hMl).1
      exact ⟨hM, (isICSIntermediate_iff hA hAf hB hBf hM).1 h⟩
    · rintro ⟨hM, h⟩
      exact (isICSIntermediate_iff hA hAf hB hBf hM).2 h
  let e2 : {M // P M} ≃
      ∀ K : (breakpointGraph A B).ConnectedComponent, {N // IsChordDiagramOn A B K N} :=
    { toFun := fun M K =>
      ⟨fun u => if (breakpointGraph A B).connectedComponentMk u = K then M.1 u else u, by
        have hinv : Function.Involutive M.1 := M.2.1
        have hMf : ∀ v, M.1 v ≠ v := M.2.2.1
        have hin : ∀ v, (breakpointGraph A B).Reachable v (M.1 v) := M.2.2.2.1
        have hNC : NoncrossingChords A B M.1 := M.2.2.2.2
        have hcomp : ∀ u, (breakpointGraph A B).connectedComponentMk (M.1 u) =
            (breakpointGraph A B).connectedComponentMk u :=
          fun u => ConnectedComponent.eq.2 (hin u).symm
        refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
        · by_cases hu : (breakpointGraph A B).connectedComponentMk u = K
          · have hu' : (breakpointGraph A B).connectedComponentMk (M.1 u) = K := (hcomp u).trans hu
            simp only [ite_eq_left hu, ite_eq_left hu', hinv u]
          · simp only [ite_eq_right hu]
        · simp only [ite_eq_left hu]
          exact ⟨hMf u, (hcomp u).trans hu⟩
        · simp only [ite_eq_right hu]
        · intro x y hx hy hyx hyMx hxy
          have hxK : (breakpointGraph A B).connectedComponentMk x = K := by
            by_contra h; simp only [ite_eq_right h] at hx; exact hx rfl
          have hyK : (breakpointGraph A B).connectedComponentMk y = K := by
            by_contra h; simp only [ite_eq_right h] at hy; exact hy rfl
          simp only [ite_eq_left hxK, ite_eq_left hyK] at hyMx ⊢
          exact hNC x y (hMf x) (hMf y) hyx hyMx hxy⟩
      invFun := fun Ns => ⟨fun u => (Ns ((breakpointGraph A B).connectedComponentMk u)).1 u, by
        have hon : ∀ u, (Ns ((breakpointGraph A B).connectedComponentMk u)).1 u ≠ u ∧
            (breakpointGraph A B).connectedComponentMk
              ((Ns ((breakpointGraph A B).connectedComponentMk u)).1 u) =
              (breakpointGraph A B).connectedComponentMk u := fun u => (Ns _).2.2.1 u rfl
        refine ⟨fun u => ?_, fun u => (hon u).1, fun u => ?_, ?_⟩
        · have h1 := congrArg
            (fun K => (Ns K).1 ((Ns ((breakpointGraph A B).connectedComponentMk u)).1 u)) (hon u).2
          beta_reduce
          rw [h1]
          exact (Ns _).2.1 u
        · exact (ConnectedComponent.eq.1 (hon u).2).symm
        · intro x y hx hy hyx hyMx hxy
          have hxy' : (breakpointGraph A B).connectedComponentMk y =
              (breakpointGraph A B).connectedComponentMk x :=
            ConnectedComponent.eq.2 hxy.symm
          beta_reduce at hx hy hyMx ⊢
          rw [hxy'] at hy ⊢
          exact (Ns _).2.2.2.2 x y hx hy hyx hyMx hxy⟩
      left_inv := fun M => Subtype.ext (funext fun u => by simp)
      right_inv := fun Ns => funext fun K => Subtype.ext (funext fun u => by
        simp only
        by_cases h : (breakpointGraph A B).connectedComponentMk u = K
        · subst h; simp
        · rw [ite_eq_right h]
          exact ((Ns K).2.2.2.1 u h).symm) }
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans e2), Nat.card_pi]
  refine Finset.prod_congr rfl fun K _ => ?_
  induction K using ConnectedComponent.ind with
  | h v =>
    rw [card_chordDiagramOn hA hAf hB hBf v, card_supp hA hAf hB hBf]
    simp

/-- **Intermediate genomes are non-crossing chord diagrams in the breakpoint graph.**
(Feijão 2015, Theorem 1 and Eq. (2).) Let `A` and `B` be genomes on the vertex set `V` of their
circular breakpoint graph `BP(A, B)` (`breakpointGraph`), each pairing every vertex with another
one. Write `|V| = 2n`, and `c` for the number of connected components of `BP(A, B)`, its
`AB`-cycles. Then:
* the DCJ distance (`dcjDist`) is `d(A, B) = n - c`, the case without paths of the formula
  `d = N - (C + I/2)` of Bergeron, Mixtacki and Stoye;
* a genome `M` pairing every vertex with another one occurs in a sorting scenario of
  `d(A, B)` DCJs (`IsDCJ`) from `A` to `B` exactly when `d(A, M) + d(M, B) = d(A, B)`;
* a genome `M` is an intermediate genome of `A` and `B` in an independent component scenario
  (`IsICSIntermediate`) exactly when every adjacency `{v, M v}` of `M` is a chord of an
  `AB`-cycle, no two of these chords cross (`NoncrossingChords`), and they cover all vertices;
* every `AB`-cycle `K` has an even number `|K|` of vertices and carries exactly the Catalan
  number `C_{|K|/2}` of perfect non-crossing chord diagrams (`IsChordDiagramOn`);
* the number of such intermediate genomes is `IG(A, B) = ∏_K C_{|K|/2}`, the product over the
  `AB`-cycles `K`.

Source: P. Feijão, "Reconstruction of ancestral gene orders using intermediate genomes",
BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries (Eq. (1) on the circular breakpoint
graph); Intermediate genomes (Theorem 1, Lemmas 1–4, Eq. (2)). The DCJ operation is that of
S. Yancopoulos, O. Attie and R. Friedberg, Bioinformatics 21(16) (2005) 3340–3346; the distance
formula `d = N - (C + I/2)` is that of A. Bergeron, J. Mixtacki and J. Stoye, "A unifying view of
genome rearrangements", WABI 2006, LNBI 4175 (2006) 163–173; Feijão's circular breakpoint graph
builds on the idea of M. D. V. Braga and J. Stoye, J. Comput. Biol. 17(9) (2010) 1145–1165, who
close each path of the adjacency graph into a cycle by added telomere vertices. -/
theorem intermediate_genomes_noncrossing [Fintype V] {A B : V → V} (hA : Function.Involutive A)
    (hAf : ∀ v, A v ≠ v) (hB : Function.Involutive B) (hBf : ∀ v, B v ≠ v) :
    dcjDist A B = Fintype.card V / 2 - Nat.card (breakpointGraph A B).ConnectedComponent ∧
    (∀ M : V → V, Function.Involutive M → (∀ v, M v ≠ v) →
      ((∃ l : List (V → V), (A :: l).IsChain IsDCJ ∧ (A :: l).getLast? = some B ∧
        l.length = dcjDist A B ∧ M ∈ A :: l) ↔ dcjDist A M + dcjDist M B = dcjDist A B)) ∧
    (∀ M : V → V, Function.Involutive M →
      (IsICSIntermediate A B M ↔ (∀ v, (breakpointGraph A B).Reachable v (M v)) ∧
        NoncrossingChords A B M ∧ ∀ v, M v ≠ v)) ∧
    (∀ K : (breakpointGraph A B).ConnectedComponent, Even (Nat.card K.supp) ∧
      Nat.card {N // IsChordDiagramOn A B K N} = catalan (Nat.card K.supp / 2)) ∧
    Nat.card {M // IsICSIntermediate A B M} =
      ∏ K : (breakpointGraph A B).ConnectedComponent, catalan (Nat.card K.supp / 2) := by
  refine ⟨?_, fun M hM hMf => mem_optimal_iff hA hAf hB hBf hM hMf, fun M hM => ?_, fun K => ?_,
    card_isICSIntermediate hA hAf hB hBf⟩
  · rw [dcjDist_eq hA hAf hB hBf, Nat.card_eq_fintype_card]; rfl
  · rw [isICSIntermediate_iff hA hAf hB hBf hM]
    tauto
  · induction K using ConnectedComponent.ind with
    | h v =>
      rw [card_supp hA hAf hB hBf, card_chordDiagramOn hA hAf hB hBf v]
      exact ⟨even_two_mul _, by simp⟩

end Counting

end Domains.Biology.ComputationalBiology.IntermediateGenomes
