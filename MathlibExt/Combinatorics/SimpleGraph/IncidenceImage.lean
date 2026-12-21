/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Prescribed vertex sums for the unoriented incidence map

An edge carries a value in an additive abelian group and contributes the same value at both
ends. Modulo the image, a single demand transported across an edge changes sign. A closed
odd walk therefore kills every double at its base vertex. These relations determine *all*
obstructions to realizing a vector of demands on a connected graph.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} (G : SimpleGraph V) (A : Type*)

/-- **Unsigned incidence homomorphism on actual edges.** For each assignment of weights in
a commutative additive monoid to the edges of a simple graph with finitely many edges, return
at each vertex the sum of the weights on its incident edges. Both endpoints receive the same
value.

Sources:
- R. B. Bapat, *Graphs and Matrices*, [§2.6, p. 19](https://www.math.ucdavis.edu/~saito/data/graphlap/bapat-book.pdf#page=28),
  defines the unoriented zero-one matrix with one column per edge.
- B. Chen, *On the foundations of signed graphs I*, [§2, (2.2)–(2.7), p. 6](https://arxiv.org/pdf/2508.11288v2#page=6),
  defines the signed incidence matrix and group-valued boundary. For an all-negative graph,
  choose both endpoint incidences positive. The resulting sum here needs only a commutative
  additive monoid. -/
@[expose] public def unsignedBoundary [AddCommMonoid A] [DecidableEq V] [Fintype G.edgeSet] :
    (G.edgeSet → A) →+ (V → A) := by
  exact {
    toFun := fun w i => ∑ e : G.edgeSet, if i ∈ e.val then w e else 0
    map_zero' := by ext; simp
    map_add' := by
      intro x y; ext i; simp only [Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl; intro e _; split <;> simp }

variable {A} [AddCommGroup A] [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private abbrev B := G.unsignedBoundary A
private abbrev q := QuotientAddGroup.mk' (B G (A := A)).range
private abbrev pt (u : V) : A →+ ((V → A) ⧸ (B G).range) :=
  (q G).comp (AddMonoidHom.single (fun _ : V => A) u)

private lemma single_edge {u v : V} (e : G.Adj u v) (a : A) :
    B G (Pi.single (⟨s(u, v), e⟩ : G.edgeSet) a) = Pi.single u a + Pi.single v a := by
  classical
  ext i
  change (∑ j : G.edgeSet, if i ∈ j.val then Pi.single (⟨s(u, v), e⟩ : G.edgeSet) a j else 0) = _
  rw [sum_eq_single (⟨s(u, v), e⟩ : G.edgeSet)]
  · by_cases hu : i = u <;> by_cases hv : i = v <;>
      simp_all [Sym2.mem_iff, e.ne, e.ne.symm]
  · intro j _ ne; simp [Pi.single_eq_of_ne ne]
  · simp

private lemma edge_rel {u v : V} (e : G.Adj u v) (a : A) : pt G u a = -pt G v a := by
  apply eq_neg_of_add_eq_zero_left
  change q G (Pi.single u a) + q G (Pi.single v a) = 0
  rw [← map_add, ← single_edge G e]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩

private lemma transport {u v : V} (p : G.Walk u v) (a : A) :
    pt G u a = if Even p.length then pt G v a else -pt G v a := by
  induction p with
  | nil => simp
  | cons e p ih => rw [edge_rel G e, ih]; by_cases h : Even p.length <;> simp [Nat.even_add_one, h]

private lemma test_cols {D : Type*} [AddCommGroup D] (f : (V → A) →+ D)
    (h : ∀ u v, G.Adj u v → ∀ a, f (Pi.single u a) + f (Pi.single v a) = 0) (w : G.edgeSet → A) :
    f (B G w) = 0 := by
  calc f (B G w) = ∑ e, f (B G (Pi.single e (w e))) := by
          rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
       _ = 0 := by
         apply sum_eq_zero; rintro ⟨e, he⟩ _; induction e using Sym2.ind with
         | h u v => rw [single_edge G he, map_add]; exact h u v he _

private def sign (c : Fin 2) (a : A) := if c = 0 then a else -a

private def bal (c : G.Coloring (Fin 2)) : (V → A) →+ A where
  toFun b := ∑ i, sign (c i) (b i)
  map_zero' := by simp [sign]
  map_add' := by
    intro x y; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; simp [sign]; split <;> abel

omit [DecidableRel G.Adj] in
private lemma bal_pt (c : G.Coloring (Fin 2)) (v : V) (a : A) :
    bal G c (Pi.single v a) = sign (c v) a := by
  change ∑ i, sign (c i) (Pi.single v a i) = _
  rw [sum_eq_single v]; · simp
  · intro i _ ne; simp [Pi.single_eq_of_ne ne, sign]
  · simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma opposite {u v : V} (c : G.Coloring (Fin 2)) (e : G.Adj u v) (a : A) :
    sign (c u) a = -sign (c v) a := by
  have ne := c.valid e; unfold sign; split_ifs with h k k <;> simp_all; omega

private lemma same_signed {r v : V} (c : G.Coloring (Fin 2)) (p : G.Walk r v) (a : A) :
    pt G r (sign (c r) a) = pt G v (sign (c v) a) := by
  induction p with
  | nil => rfl
  | cons e _ ih => rw [edge_rel G e, opposite G c e, map_neg, neg_neg, ih]

/-- **Bipartite incidence-image test.** For a connected finite simple graph with a proper
two-coloring and vertex demands in any additive abelian group, edge weights realize the
demands exactly when the two color classes have equal total demand. This includes the
one-vertex graph: its sole realizable demand is zero.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.2(a), p. 25](https://arxiv.org/pdf/2508.11288v2#page=25),
with the [converse construction, pp. 26–28](https://arxiv.org/pdf/2508.11288v2#page=26).
An all-negative graph is balanced exactly when it is bipartite; switching by its two-coloring
turns the condition on the image into equality of the two class totals. -/
public theorem mem_range_unsignedBoundary_bipartite (conn : G.Connected) (c : G.Coloring (Fin 2))
    (b : V → A) : b ∈ (G.unsignedBoundary A).range ↔
      (∑ i, if c i = 0 then b i else -b i) = 0 := by
  change _ ↔ bal G c b = 0
  constructor
  · rintro ⟨w, rfl⟩; refine test_cols G _ (fun u v e a => ?_) w
    rw [bal_pt, bal_pt, opposite G c e]; abel
  · intro h; obtain ⟨r⟩ := conn.nonempty
    let t : A →+ ((V → A) ⧸ (B G).range) :=
      if c r = 0 then pt G r else -(pt G (A := A) r)
    have move (v : V) : pt G v (b v) = t (sign (c v) (b v)) := by
      have tr := same_signed G c (conn r v).some (sign (c v) (b v))
      by_cases hr : c r = 0 <;> by_cases hv : c v = 0 <;>
        simpa only [t, sign, hr, hv, ite_true, ite_false, neg_neg, AddMonoidHom.neg_apply, map_neg]
          using tr.symm
    apply (QuotientAddGroup.eq_zero_iff b).mp
    change q G b = 0
    calc q G b = ∑ i, pt G i (b i) := by
          change q G b = ∑ i, q G (Pi.single i (b i))
          rw [← map_sum, LinearMap.sum_single_apply]
         _ = t (bal G c b) := by simp_rw [move]; exact (map_sum ..).symm
         _ = 0 := by rw [h, map_zero]

private def total : (V → A) →+ A where
  toFun b := ∑ i, b i
  map_zero' := by simp
  map_add' := by simp [sum_add_distrib]

private abbrev twice : A →+ A := AddMonoidHom.id A + AddMonoidHom.id A

/-- **Nonbipartite incidence-image test.** For a finite connected nonbipartite simple graph,
a demand vector over an additive abelian group $A$ is the unsigned incidence of an edge
assignment exactly when its total lies in $2A$. Over the integers this means an even total;
it does not require even demands at individual vertices.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.2(b), p. 25](https://arxiv.org/pdf/2508.11288v2#page=25),
with the [converse construction, pp. 26–28](https://arxiv.org/pdf/2508.11288v2#page=26), for unbalanced graphs
without outer edges. An odd cycle is unbalanced with all edge signs negative. Switching a
vertex changes its contribution to the total by a double, so the ordinary total suffices. -/
public theorem mem_range_unsignedBoundary_nonbipartite (conn : G.Connected) (nb : ¬G.IsBipartite)
    (b : V → A) : b ∈ (G.unsignedBoundary A).range ↔ ∃ t : A, ∑ i, b i = t + t := by
  classical
  let mod2 := QuotientAddGroup.mk' (twice (A := A)).range
  constructor
  · rintro ⟨w, rfl⟩
    have vanish := test_cols G (mod2.comp total) (fun u v e a => by
      change mod2 (∑ i, (Pi.single u a : V → A) i) + mod2 (∑ i, (Pi.single v a : V → A) i) = 0
      simp only [sum_pi_single', mem_univ, ite_true]; rw [← map_add]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩) w
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp vanish; exact ⟨a, ha.symm⟩
  · rintro ⟨t, sum⟩; rw [isBipartite_iff_forall_walk_even_length] at nb; push Not at nb
    obtain ⟨r, p, odd⟩ := nb
    have neg (a : A) : pt G r a = -pt G r a := by simpa [odd] using transport G p a
    have move (v : V) (a : A) : pt G v a = pt G r a := by
      have tr := transport G (conn v r).some a; split at tr
      · exact tr
      · exact tr.trans (neg a).symm
    apply (QuotientAddGroup.eq_zero_iff b).mp; change q G b = 0
    calc q G b = ∑ i, pt G i (b i) := by
          change q G b = ∑ i, q G (Pi.single i (b i))
          rw [← map_sum, LinearMap.sum_single_apply]
         _ = pt G r (∑ i, b i) := by simp_rw [move]; exact (map_sum ..).symm
         _ = 0 := by rw [sum, map_add]; exact add_eq_zero_iff_eq_neg.mpr (neg t)

/-- **The cokernel of bipartite unsigned incidence is one copy of the coefficient group.**
On a finite connected simple graph with a chosen proper two-coloring, and with coefficients
in an additive abelian group $A$, the signed total for that coloring (the demands on color
$0$ minus those on color $1$) gives an additive isomorphism from vertex demands modulo
realizable demands to $A$.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.3 and proof, p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
for the balanced-component summand. -/
public noncomputable def unsignedCokernelBipartite (conn : G.Connected) (c : G.Coloring (Fin 2)) :
    ((V → A) ⧸ (G.unsignedBoundary A).range) ≃+ A := by
  have eq : (B G).range = (bal G c (A := A)).ker := by
    ext b; exact mem_range_unsignedBoundary_bipartite G conn c b
  refine (QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ?_)
  intro a; obtain ⟨r⟩ := conn.nonempty; refine ⟨Pi.single r (sign (c r) a), ?_⟩
  rw [bal_pt]; by_cases hr : c r = 0 <;> simp [sign, hr]

/-- **The cokernel of nonbipartite unsigned incidence is the group modulo doubles.**
On a finite connected graph with an odd cycle and with coefficients in an abelian group
$A$, the ordinary total modulo $2A$ identifies the cokernel with $A/2A$. No division by
two and no finiteness hypothesis on $A$ are needed.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.3 and proof, p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
for the unbalanced compact component. -/
public noncomputable def unsignedCokernelNonbipartite (conn : G.Connected) (nb : ¬G.IsBipartite) :
    ((V → A) ⧸ (G.unsignedBoundary A).range) ≃+
      (A ⧸ (AddMonoidHom.id A + AddMonoidHom.id A).range) := by
  let f := (QuotientAddGroup.mk' (twice (A := A)).range).comp (total (V := V))
  have eq : (B G).range = f.ker := by
    ext b; rw [mem_range_unsignedBoundary_nonbipartite G conn nb]
    change _ ↔ (↑(∑ i, b i) : A ⧸ twice.range) = 0
    rw [QuotientAddGroup.eq_zero_iff]; exact exists_congr (fun _ => eq_comm)
  refine (QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ?_)
  intro x; obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨r⟩ := conn.nonempty; refine ⟨Pi.single r a, ?_⟩
  change QuotientAddGroup.mk' _ (∑ i, (Pi.single r a : V → A) i) = _; simp

private theorem fiber_count {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) {b : Y} (ok : b ∈ f.range) :
    Nat.card {x : X // f x = b} * Nat.card Y = Nat.card X * Nat.card (Y ⧸ f.range) := by
  obtain ⟨x, rfl⟩ := ok
  have fiber : Nat.card {y : X // f y = f x} = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer x)
  have dom := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  have ran := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [fiber, dom, ran, f.range.card_eq_card_quotient_mul_card_addSubgroup]; ac_rfl

/-- **Count all edge weightings for a feasible prescription.** On a finite connected graph
with $n$ vertices and $m$ edges, and with coefficients in an additive abelian group $A$, let
$N$ be the `Nat.card` of the set of edge assignments realizing a given feasible vector of
demands, and let $k$ be the `Nat.card` of $A$; `Nat.card` is zero on infinite types. Then
$Nk^n=k^mk$ in the bipartite case and $Nk^n=k^m\,|A/2A|$ otherwise, where $|A/2A|$ is again a
`Nat.card`. These forms need no negative exponents, so also cover trees and the one-vertex
graph. The ordinary finite count, and the infeasible case, are in
`unsignedBoundary_number_of_solutions`.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.1, p. 24](https://arxiv.org/pdf/2508.11288v2#page=24),
for the flow group, and [Theorem 5.3, (5.7), p. 28](https://arxiv.org/pdf/2508.11288v2#page=28), for the obstruction
group. The stated cardinality for a feasible prescription is derived here by identifying its
fiber with a translate of the kernel of the all-negative boundary. -/
public theorem unsignedBoundary_fiber_count (conn : G.Connected) (b : V → A)
    (ok : b ∈ (G.unsignedBoundary A).range) :
    let N := Nat.card {w : G.edgeSet → A // G.unsignedBoundary A w = b}
    let k := Nat.card A
    (G.IsBipartite → N * k ^ Nat.card V = k ^ Nat.card G.edgeSet * k) ∧
    (¬G.IsBipartite → N * k ^ Nat.card V = k ^ Nat.card G.edgeSet *
      Nat.card (A ⧸ (AddMonoidHom.id A + AddMonoidHom.id A).range)) := by
  dsimp only
  have h := fiber_count (G.unsignedBoundary A) (b := b) ok
  rw [Nat.card_fun, Nat.card_fun] at h
  constructor
  · rintro ⟨c⟩
    exact h.trans (congrArg _ (Nat.card_congr (unsignedCokernelBipartite G conn c).toEquiv))
  · intro nb
    exact h.trans (congrArg _ (Nat.card_congr (unsignedCokernelNonbipartite G conn nb).toEquiv))

/-- **Unoriented incidence matrix times a vector is the actual-edge boundary.** For a finite
simple graph and weights in a semiring whose multiplication need not be associative
(`NonAssocSemiring`), multiplying the ordinary vertex-by-pair incidence matrix by a vector
gives the unsigned boundary of its restriction to edges.
In particular, its nonedge columns do not introduce any realizable demand.

Source: B. Chen, *On the foundations of signed graphs I*, [§2, (2.2)–(2.7), p. 6](https://arxiv.org/pdf/2508.11288v2#page=6),
for the edge-indexed incidence convention, specialized to all-negative edges with both signs
positive. The comparison with Mathlib's pair-indexed matrix and its zero columns is proved here. -/
public theorem incMatrix_mulVec_eq_unsignedBoundary {R : Type*} [NonAssocSemiring R]
    (w : Sym2 V → R) :
    (G.incMatrix R).mulVec w = G.unsignedBoundary R (fun e => w e.val) := by
  classical
  ext i; change ∑ e, G.incMatrix R i e * w e = ∑ e : G.edgeSet, if i ∈ e.val then w e.val else 0
  let f (e : Sym2 V) := if e ∈ G.incidenceSet i then w e else 0
  have diff : (∑ e, G.incMatrix R i e * w e) = ∑ e, f e := by
    apply sum_congr rfl; intro e _; simp [f, incMatrix_apply', ite_mul]
  rw [diff]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e => e ∈ G.edgeSet) (f := f) (by
    intro e _ nz; by_contra no; apply nz; simp [f, show e ∉ G.incidenceSet i from fun h => no h.1])]
  rw [Finset.sum_subtype (univ.filter (fun e => e ∈ G.edgeSet))
    (p := fun e => e ∈ G.edgeSet) (by simp) f]
  apply sum_congr rfl; intro e _; simp [f, edge_mem_incidenceSet_iff]


open Classical in
private theorem on_component (C : G.ConnectedComponent) (w : G.edgeSet → A) (v : C) :
    G.unsignedBoundary A w v.val = C.toSimpleGraph.unsignedBoundary A
      (fun e => w (G.edgeSetEquivSigmaConnectedComponent.symm ⟨C, e⟩)) v := by
  classical
  let E := G.edgeSetEquivSigmaConnectedComponent
  let f (e : G.edgeSet) := if v.val ∈ e.val then w e else 0
  change (∑ e, f e) = ∑ e, if v ∈ e.val then w (E.symm ⟨C, e⟩) else 0
  rw [← E.symm.sum_comp f, Fintype.sum_sigma, sum_eq_single C]
  · apply sum_congr rfl; intro e _
    have iff : v.val ∈ (E.symm ⟨C, e⟩).val ↔ v ∈ e.val := by
      change v.val ∈ Sym2.map Subtype.val e.val ↔ _
      rw [Sym2.mem_map]; exact ⟨fun ⟨a, mem, eq⟩ => Subtype.ext eq ▸ mem, fun h => ⟨v, h, rfl⟩⟩
    simp only [f, iff]
  · intro D _ ne; apply sum_eq_zero; intro e _; apply ite_eq_right_iff.mpr; intro mem; exfalso
    revert mem
    change v.val ∉ Sym2.map Subtype.val e.val
    rintro h; obtain ⟨a, _, eq⟩ := Sym2.mem_map.mp h
    have h₁ : G.connectedComponentMk v.val = C := v.prop
    have h₂ : G.connectedComponentMk a.val = D := a.prop
    exact ne (h₂.symm.trans ((congrArg G.connectedComponentMk eq).trans h₁))
  · simp

open Classical in
/-- **Independent incidence prescriptions on connected components.** An abelian-group-valued
vertex demand on a finite graph is realizable precisely when its restriction to each
connected component is realizable there. In particular two odd integer totals on different
nonbipartite components do not cancel each other's obstruction.

Source: B. Chen, *On the foundations of signed graphs I*,
[Theorem 5.2, p. 25, and the proof of Theorem 5.3, p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
for the signed boundary map. Here the local weights are joined along Mathlib's partition of
the actual edges. -/
public theorem mem_range_unsignedBoundary_iff_components (b : V → A) :
    b ∈ (G.unsignedBoundary A).range ↔ ∀ C : G.ConnectedComponent,
      (fun v : C => b v.val) ∈ (C.toSimpleGraph.unsignedBoundary A).range := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ C; exact ⟨_, funext fun v => (on_component G C w v).symm⟩
  · intro localOk; choose w hw using localOk
    let E := G.edgeSetEquivSigmaConnectedComponent
    let z (e : G.edgeSet) := w (E e).1 (E e).2
    refine ⟨z, funext fun v => ?_⟩
    let C := G.connectedComponentMk v; let u : C := ⟨v, rfl⟩
    have eq (e : C.toSimpleGraph.edgeSet) : z (E.symm ⟨C, e⟩) = w C e :=
      congrArg (fun (s : Σ D : G.ConnectedComponent, D.toSimpleGraph.edgeSet) => w s.1 s.2)
        (E.apply_symm_apply ⟨C, e⟩)
    have h := on_component G C z u; change G.unsignedBoundary A z v =
      C.toSimpleGraph.unsignedBoundary A (fun e => z (E.symm ⟨C, e⟩)) u at h
    simp_rw [eq] at h; exact h.trans (congrFun (hw C) u)

open Classical in
private abbrev localQuot (C : G.ConnectedComponent) :=
  (C → A) ⧸ (C.toSimpleGraph.unsignedBoundary A).range

open Classical in
/-- **Component product of the unsigned incidence cokernel.** For a finite simple graph and
an additive abelian group $A$, vertex demands in $A$ modulo those realized by edge weights
form the product, over the connected components, of the corresponding quotient groups of the
components. The empty graph gives the empty product. The further identification of each
factor with a copy of $A$ or of $A/2A$ is `unsignedCokernelDecomposition`.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.3, (5.7), p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
specialized to all-negative simple graphs. -/
public noncomputable def unsignedCokernelComponents : ((V → A) ⧸ (G.unsignedBoundary A).range) ≃+
    ((C : G.ConnectedComponent) → ((C → A) ⧸ (C.toSimpleGraph.unsignedBoundary A).range)) := by
  classical
  let f : (V → A) →+ ((C : G.ConnectedComponent) → localQuot (A := A) G C) := {
    toFun := fun b C => QuotientAddGroup.mk' _ (fun u : C => b u.val)
    map_zero' := by ext C; exact map_zero (QuotientAddGroup.mk' _)
    map_add' := by intro x y; ext C; exact map_add (QuotientAddGroup.mk' _) _ _ }
  have eq : (B G).range = f.ker := by
    ext b; rw [mem_range_unsignedBoundary_iff_components]; change _ ↔ f b = 0
    exact ⟨fun h => funext fun C => (QuotientAddGroup.eq_zero_iff _).mpr (h C),
      fun h C => (QuotientAddGroup.eq_zero_iff _).mp (congrFun h C)⟩
  refine (QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f ?_)
  intro y; choose z hz using fun C => QuotientAddGroup.mk'_surjective _ (y C)
  let b (v : V) := z (G.connectedComponentMk v) ⟨v, rfl⟩
  refine ⟨b, funext fun C => ?_⟩
  have restrict : (fun u : C => b u.val) = z C := by
    funext u; obtain ⟨v, hv⟩ := u; change G.connectedComponentMk v = C at hv; subst C; rfl
  change QuotientAddGroup.mk' _ (fun u : C => b u.val) = _; rw [restrict, hz]

/-- **Realizability is unchanged by adding the incidence matrix's nonedge columns.** For a
finite simple graph and demands in a ring whose multiplication need not be associative
(`NonAssocRing`), solvability using Mathlib's full pair-indexed incidence matrix is
equivalent to solvability using only actual edges. Dropping nonedges
preserves existence, not the number of pair-indexed solutions.

Source: B. Chen, *On the foundations of signed graphs I*, [§2, (2.2)–(2.7), p. 6](https://arxiv.org/pdf/2508.11288v2#page=6),
for the edge-indexed boundary. The equivalence here follows by restricting a vector to actual
edges and, conversely, extending it by zero to nonedges; it does not need associativity of
multiplication. -/
public theorem exists_incMatrix_mulVec_iff {R : Type*} [NonAssocRing R] (b : V → R) :
    (∃ x : Sym2 V → R, (G.incMatrix R).mulVec x = b) ↔ b ∈ (G.unsignedBoundary R).range := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, (G.incMatrix_mulVec_eq_unsignedBoundary x).symm⟩
  · rintro ⟨w, rfl⟩
    let x (e : Sym2 V) := if h : e ∈ G.edgeSet then w ⟨e, h⟩ else 0
    exact ⟨x, (G.incMatrix_mulVec_eq_unsignedBoundary x).trans (by simp [x])⟩

private abbrev posC := {C : G.ConnectedComponent // C.toSimpleGraph.IsBipartite}
private abbrev negC := {C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsBipartite}

/-- **Full obstruction group for prescribed unsigned vertex sums.** For a finite simple graph
and abelian coefficient group $A$, the cokernel of the unoriented incidence homomorphism is
one copy of $A$ per bipartite component and one copy of $A/2A$ per nonbipartite component.
Isolated vertices are counted among the bipartite components. The bipartite coordinates
depend on choices of two-colorings; the class of the total modulo doubles does not.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.3, formula (5.7), p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
specialized to all-negative simple graphs. -/
public noncomputable def unsignedCokernelDecomposition : ((V → A) ⧸ (G.unsignedBoundary A).range) ≃+
    (({C : G.ConnectedComponent // C.toSimpleGraph.IsBipartite} → A) ×
      ({C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsBipartite} →
        A ⧸ (AddMonoidHom.id A + AddMonoidHom.id A).range)) := by
  classical
  let plus (c : posC G) := unsignedCokernelBipartite (A := A) c.val.toSimpleGraph
    c.val.connected_toSimpleGraph c.prop.some
  let minus (c : negC G) := unsignedCokernelNonbipartite (A := A) c.val.toSimpleGraph
    c.val.connected_toSimpleGraph c.prop
  let split : ((C : G.ConnectedComponent) → localQuot (A := A) G C) ≃+
      (((c : posC G) → localQuot (A := A) G c.val) ×
        ((c : negC G) → localQuot (A := A) G c.val)) :=
    { Equiv.piEquivPiSubtypeProd (fun C : G.ConnectedComponent => C.toSimpleGraph.IsBipartite)
        (localQuot (A := A) G) with map_add' := fun _ _ => rfl }
  exact ((unsignedCokernelComponents G).trans split).trans
    ((AddEquiv.piCongrRight plus).prodCongr (AddEquiv.piCongrRight minus))

/-- **Integer incidence cokernel: free and binary factors.** For a finite simple graph,
integer vertex demands modulo the integer column lattice of the unsigned edge incidence map
have one free cyclic factor for every bipartite component and one cyclic factor of order two
for every nonbipartite component. There are no other torsion factors.

Sources:
- B. Chen, *On the foundations of signed graphs I*, [Theorem 5.3, (5.7), p. 28](https://arxiv.org/pdf/2508.11288v2#page=28),
  specialized to integer coefficients and all-negative edges.
- J. W. Grossman, D. M. Kulkarni and I. E. Schochetman, *On the minors of an incidence matrix
  and its Smith normal form* (1995), for the integer invariant factors, as recorded by
  A. Dickenstein and E. A. Tobis, [*Additive edge labelings*, §5, (5.1), p. 9](https://arxiv.org/pdf/0904.2600#page=9).
  The free and order-two cokernel factors agree with that Smith form; no Smith operations are
  constructed here. -/
public noncomputable def intUnsignedCokernel : ((V → ℤ) ⧸ (G.unsignedBoundary ℤ).range) ≃+
    (({C : G.ConnectedComponent // C.toSimpleGraph.IsBipartite} → ℤ) ×
      ({C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsBipartite} → ZMod 2)) := by
  have eq : (twice (A := ℤ)).range = AddSubgroup.zmultiples (2 : ℤ) := by
    ext a; change (∃ t : ℤ, t + t = a) ↔ ∃ t : ℤ, t • (2 : ℤ) = a
    simp [mul_two]
  let e := (QuotientAddGroup.quotientAddEquivOfEq eq).trans (Int.quotientZMultiplesNatEquivZMod 2)
  exact (unsignedCokernelDecomposition (A := ℤ) G).trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.piCongrRight (fun _ : negC G => e)))

private theorem card_mod_two [Finite A] : Nat.card (A ⧸ (twice (A := A)).range) =
    Nat.card (twice (A := A)).ker := by
  let d := twice (A := A)
  have kerCard := d.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv] at kerCard
  have imCard := d.range.card_eq_card_quotient_mul_card_addSubgroup
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := d.range))
    ((imCard.symm.trans kerCard).trans (Nat.mul_comm ..))

/-- **Fiber count with all component obstructions.** For a finite graph with $n$ vertices,
$m$ edges, $b$ bipartite components and $u$ nonbipartite components, take a finite abelian
coefficient group of order $k$ with $t$ elements killed by doubling. For any feasible
prescription, the number $N$ of actual-edge assignments satisfies $N k^n=k^{m+b} t^u$.
In particular this counts solutions over even moduli without assuming two is invertible.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.1, p. 24](https://arxiv.org/pdf/2508.11288v2#page=24), and
[Theorem 5.3, (5.7), p. 28](https://arxiv.org/pdf/2508.11288v2#page=28), for the flow and homology groups. The
componentwise cardinality identity for a feasible fiber of the unsigned incidence map is
derived here from the group decompositions and translation to its kernel. -/
public theorem unsignedBoundary_count_components [Finite A] (b : V → A)
    (ok : b ∈ (G.unsignedBoundary A).range) :
    Nat.card {w : G.edgeSet → A // G.unsignedBoundary A w = b} * Nat.card A ^ Nat.card V =
      Nat.card A ^ (Nat.card G.edgeSet +
        Nat.card {C : G.ConnectedComponent // C.toSimpleGraph.IsBipartite}) *
        Nat.card {a : A // a + a = 0} ^
          Nat.card {C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsBipartite} := by
  have h := fiber_count (G.unsignedBoundary A) (b := b) ok
  rw [Nat.card_fun, Nat.card_fun, Nat.card_congr (G.unsignedCokernelDecomposition (A := A)).toEquiv,
    Nat.card_prod, Nat.card_fun, Nat.card_fun, card_mod_two] at h
  rw [pow_add, mul_assoc]; exact h

open Classical in
/-- **Componentwise balance and parity are sufficient as well as necessary.** A finite
simple graph realizes a prescribed demand over an abelian group if and only if, on each
component, every two-coloring has signed total zero, and if it admits no two-coloring its
ordinary total is a double. Thus no whole-graph parity test replaces the local tests.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorems 5.2–5.3, pp. 25–28](https://arxiv.org/pdf/2508.11288v2#page=25),
for signed boundary and homology groups, here specialized to all-negative simple graphs. -/
public theorem unsignedBoundary_component_test (b : V → A) : b ∈ (G.unsignedBoundary A).range ↔
    ∀ C : G.ConnectedComponent,
      (∀ c : C.toSimpleGraph.Coloring (Fin 2),
        (∑ i : C, if c i = 0 then b i.val else -b i.val) = 0) ∧
      (¬C.toSimpleGraph.IsBipartite → ∃ t : A, ∑ i : C, b i.val = t + t) := by
  classical
  rw [mem_range_unsignedBoundary_iff_components]; apply forall_congr'; intro C
  have hb := fun c => mem_range_unsignedBoundary_bipartite C.toSimpleGraph
    C.connected_toSimpleGraph c (fun i => b i.val)
  have hn := fun h => mem_range_unsignedBoundary_nonbipartite C.toSimpleGraph
    C.connected_toSimpleGraph h (fun i => b i.val)
  exact ⟨fun ok => ⟨fun c => (hb c).mp ok, fun h => (hn h).mp ok⟩, fun ⟨p, q⟩ => by
    by_cases h : C.toSimpleGraph.IsBipartite
    · exact (hb h.some).mpr (p h.some)
    · exact (hn h).mpr (q h)⟩

/-- **Exact number of edge labelings of a connected graph with given vertex sums.** Let
$G$ have $n$ vertices and $m$ edges. With a finite abelian group of size $k$, every feasible
vertex prescription has $k^{m+1-n}$ solutions if $G$ is bipartite. Otherwise it has
$t k^{m-n}$ solutions, where $t$ is the number of elements killed by doubling. Infeasible
prescriptions have zero solutions.

Source: B. Chen, *On the foundations of signed graphs I*, [Theorem 5.1, p. 24 and the proof on pp. 24–25](https://arxiv.org/pdf/2508.11288v2#page=24),
for the flow group. The displayed counts are derived here: a nonempty fiber is a translate of
that group, and all-negative edges make its balanced case precisely the bipartite case. -/
public theorem unsignedBoundary_number_of_solutions [Finite A] (conn : G.Connected) (b : V → A) :
    let N := Nat.card {w : G.edgeSet → A // G.unsignedBoundary A w = b}
    let m := Nat.card G.edgeSet
    let n := Nat.card V
    let k := Nat.card A
    (b ∉ (G.unsignedBoundary A).range → N = 0) ∧
    (b ∈ (G.unsignedBoundary A).range →
      (G.IsBipartite → N = k ^ (m + 1 - n)) ∧
      (¬G.IsBipartite → N = Nat.card {a : A // a + a = 0} * k ^ (m - n))) := by
  dsimp only; constructor
  · intro h; have : IsEmpty {w : G.edgeSet → A // G.unsignedBoundary A w = b} :=
      ⟨fun w => h ⟨w.val, w.prop⟩⟩
    exact Nat.card_of_isEmpty
  · intro ok; have ⟨hb, hn⟩ := G.unsignedBoundary_fiber_count conn b ok
    have le := conn.card_vert_le_card_edgeSet_add_one
    have pos : 0 < Nat.card A ^ Nat.card V := pow_pos Nat.card_pos _
    constructor
    · intro h; apply Nat.eq_of_mul_eq_mul_right pos
      rw [hb h, ← pow_add, Nat.sub_add_cancel le, pow_succ]
    · intro h; have bound : Nat.card V ≤ Nat.card G.edgeSet := by
        have ne : Nat.card G.edgeSet + 1 ≠ Nat.card V := fun eq =>
          h ((isTree_iff_connected_and_card.mpr ⟨conn, eq⟩).isBipartite)
        omega
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [hn h, card_mod_two, mul_assoc, ← pow_add, Nat.sub_add_cancel bound, mul_comm]; rfl

end SimpleGraph
