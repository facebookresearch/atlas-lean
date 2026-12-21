/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SabidussiCosetGraph.DoubleCosets
public import MathlibExt.Combinatorics.SimpleGraph.Frucht
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Regular automorphism groups and coset graphs

Left translations preserve the right-step convention of `mulCayley`. For a regular group of
automorphisms, evaluation at one vertex identifies all labels with the group. For an arbitrary
transitive group evaluation identifies labels with left cosets of the stabilizer instead.
Neither connectedness nor a normal stabilizer is needed.

## References

* Z. Ding, T. Dobson, A. Hujdurović and Y. Wang, *Regular subgroups of wreath products and Cayley
  Cartesian products*, arXiv:2611.21555v1 (2026); cited below as Ding et al.
* R. Barber and T. Dobson, *Finding automorphism groups of double coset graphs and Cayley graphs
  are equivalent*, arXiv:2407.02316v1 (2024); cited below as Barber and Dobson.
-/
namespace SimpleGraph.Sabidussi
open Function
universe u w
variable {V : Type u} {A : Type w} [Group A] {G : SimpleGraph V}

/-- **Cayley presentation.** A simple graph is isomorphic to the Mathlib Cayley graph of a
group, with adjacency symmetrized and loops discarded. The chosen steps need not generate the
group, so disconnected graphs are allowed. A presentation may include the identity or
only one of a step and its inverse: the resulting simple graph ignores loops and orientation.

Source: Ding, Dobson, Hujdurović and Wang, [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1); Barber and Dobson, [Def. 2.11, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
@[expose] public def IsCayley (G : SimpleGraph V) : Prop :=
  ∃ (B : Type u) (_ : Group B) (S : Set B), Nonempty (mulCayley S ≃g G)

/-- **A regular subgroup of graph automorphisms.** For every ordered pair of vertices,
exactly one element of the specified subgroup carries the first vertex to the second.
This does not require that the entire automorphism group act regularly. On an empty
vertex type the pairwise condition is vacuous; the Cayley criterion requires a vertex.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1), Sabidussi's criterion. -/
@[expose] public def Regular (K : Subgroup (G ≃g G)) :=
  ∀ x y : V, ∃! g : K, g.val x = y

private lemma mul_apply (ρ : A →* (G ≃g G)) (g h : A) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by rw [map_mul]; rfl
private lemma one_apply (ρ : A →* (G ≃g G)) (v : V) : ρ 1 v = v := by rw [map_one]; rfl
private lemma undo (ρ : A →* (G ≃g G)) (g : A) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← mul_apply, inv_mul_cancel, one_apply]
private lemma redo (ρ : A →* (G ≃g G)) (g : A) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

/-- **The connection set determined by a base vertex.** It consists of the group elements
whose action takes the vertex to one of its neighbors. It keeps the original group labels,
not only the size of the neighborhood.

Source: Barber and Dobson, [§1, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
@[expose] public def steps (ρ : A →* (G ≃g G)) (o : V) : Set A := {g | G.Adj o (ρ g o)}
private lemma step_iff (ρ : A →* (G ≃g G)) (o : V) (g h : A) :
    g⁻¹ * h ∈ steps ρ o ↔ G.Adj (ρ g o) (ρ h o) := by
  change G.Adj o (ρ (g⁻¹ * h) o) ↔ _; rw [mul_apply, ← (ρ g).map_adj_iff, redo]
private lemma reversed (ρ : A →* (G ≃g G)) (o : V) (a : A) :
    a⁻¹ ∈ steps ρ o ↔ a ∈ steps ρ o := by
  change G.Adj o (ρ a⁻¹ o) ↔ G.Adj o (ρ a o)
  rw [← (ρ a).map_adj_iff, redo]; exact G.adj_comm _ _

/-- **Regularity can be checked at one basepoint.** Evaluation at `o` is bijective precisely
when the subgroup acts regularly on every ordered pair. The translator from `g(o)` to `h(o)`
is `h*g⁻¹`, with this order of multiplication.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1), basepoint form of regularity. -/
public theorem regular_iff_bijective (K : Subgroup (G ≃g G)) (o : V) :
    Regular K ↔ Bijective (fun k : K => k.val o) := by
  constructor
  · intro reg; refine ⟨?_, fun y => (reg o y).exists⟩
    intro g h e; exact (reg o (h.val o)).unique e rfl
  · rintro ⟨inj, sur⟩ x y; obtain ⟨g, rfl⟩ := sur x; obtain ⟨h, rfl⟩ := sur y
    refine ⟨h * g⁻¹, ?_, ?_⟩
    · change K.subtype (h * g⁻¹) (K.subtype g o) = _; rw [mul_apply, undo]; rfl
    · intro k eq; have id : k * g = h := inj (show k.val (g.val o) = h.val o from eq)
      rw [← id, mul_inv_cancel_right]

/-- **Recover the Cayley isomorphism from a regular subgroup.** The connection set is read
off from the base neighborhood, and the map on vertices is evaluation at that basepoint.
The resulting Cayley model retains every original adjacency and nonadjacency.

Source: G. Sabidussi, *On a class of fixed-point-free graphs*, Proc. Amer. Math. Soc. 9 (1958),
800–804 (not read; unverified); Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1). -/
public noncomputable def regularIso (K : Subgroup (G ≃g G)) (reg : Regular K) (o : V) :
    mulCayley (steps K.subtype o) ≃g G where
  toEquiv := Equiv.ofBijective _ ((regular_iff_bijective K o).mp reg)
  map_rel_iff' := by
    intro g h; change G.Adj (g.val o) (h.val o) ↔ (mulCayley _).Adj g h
    rw [mulCayley_adj, step_iff, step_iff]; constructor
    · intro e; exact ⟨fun same => e.ne (congrArg (fun k : K => k.val o) same), Or.inl e⟩
    · rintro ⟨_, e | e⟩
      · exact e
      · exact e.symm

/-- **Evaluation of the recovered Cayley coordinates.** The identity is sent to the base
vertex and every group label to its action there; the connection set is thus normalized by
the chosen base vertex, without any arbitrary relabeling of neighbors.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1), regular action construction. -/
public theorem regularIso_apply (K : Subgroup (G ≃g G)) (reg : Regular K) (o : V) (k : K) :
    regularIso K reg o k = k.val o := by rfl

private def left (S : Set A) (a : A) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft a
  map_rel_iff' := mulCayley_adj_mul_iff_right

/-- **Conjugate the left regular representation through a graph isomorphism.** A Cayley
presentation supplies a homomorphism into the *actual* automorphism group of the given graph.
This is left multiplication even when the abstract group is not abelian.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1); Barber and Dobson, [Def. 2.11, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public def translations {S : Set A} (e : mulCayley S ≃g G) : A →* (G ≃g G) where
  toFun a := (e.symm.trans (left S a)).trans e
  map_one' := by ext v; change e (1 * e.symm v) = v; simp
  map_mul' a b := by
    ext v; change e ((a * b) * e.symm v) = e (a * e.symm (e (b * e.symm v))); simp [mul_assoc]

/-- **The translation image is regular and remembers its abstract group.** Transported
translations are injective and the range acts sharply transitively, not merely transitively.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1), forward direction of Sabidussi's theorem. -/
public theorem translations_spec {S : Set A} (e : mulCayley S ≃g G) :
    Injective (translations e) ∧ Regular (translations e).range := by
  have point (a : A) : translations e a (e 1) = e a := by change e (a * e.symm (e 1)) = _; simp
  refine ⟨fun a b h => e.injective ((point a).symm.trans ((congrArg (fun k : G ≃g G => k
    (e 1)) h).trans (point b))), ?_⟩
  apply (regular_iff_bijective _ (e 1)).mpr; constructor
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ eq
    apply Subtype.ext; apply congrArg (translations e); apply e.injective
    exact (point a).symm.trans (eq.trans (point b))
  · intro v; obtain ⟨a, rfl⟩ := e.surjective v; exact ⟨⟨_, a, rfl⟩, point a⟩

/-- **Sabidussi's criterion, with the presenting group specified.** A graph on a nonempty
vertex type is a Cayley graph of `A` precisely when its automorphism group contains a regular
subgroup isomorphic to `A`. No finiteness or connectedness hypothesis is needed.

Source: G. Sabidussi, *On a class of fixed-point-free graphs*, Proc. Amer. Math. Soc. 9 (1958),
800–804 (not read; unverified); Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1). -/
public theorem cayley_of_group_iff [Nonempty V] :
    (∃ S : Set A, Nonempty (mulCayley S ≃g G)) ↔
    ∃ K : Subgroup (G ≃g G), Regular K ∧ Nonempty (A ≃* K) := by
  classical
  constructor
  · rintro ⟨S, ⟨e⟩⟩; obtain ⟨inj, reg⟩ := translations_spec e
    exact ⟨_, reg, ⟨MonoidHom.ofInjective inj⟩⟩
  · rintro ⟨K, reg, ⟨f⟩⟩; let o := Classical.arbitrary V
    let S := steps K.subtype o; let ι : mulCayley (f ⁻¹' S) ≃g mulCayley S :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          change (mulCayley S).Adj (f a) (f b) ↔ _
          simp only [mulCayley_adj, Set.mem_preimage, map_mul, map_inv, f.injective.ne_iff] }
    exact ⟨_, ⟨ι.trans (regularIso K reg o)⟩⟩

/-- **Sabidussi's regular-subgroup criterion.** A nonempty simple graph is isomorphic to a
Cayley graph if and only if some subgroup of its automorphism group acts regularly on its
vertices. The connection set may be empty; the graph is not assumed connected.

Source: G. Sabidussi, *On a class of fixed-point-free graphs*, Proc. Amer. Math. Soc. 9 (1958),
800–804 (not read; unverified); Ding et al., [*Regular subgroups of wreath products and Cayley Cartesian products*, §1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1). -/
public theorem criterion [Nonempty V] : IsCayley G ↔ ∃ K : Subgroup (G ≃g G), Regular K := by
  constructor
  · rintro ⟨A, grp, S, ⟨e⟩⟩; exact ⟨_, (translations_spec e).2⟩
  · rintro ⟨K, reg⟩; exact ⟨K, inferInstance, _, ⟨regularIso K reg (Classical.arbitrary V)⟩⟩


private abbrev graphAction (ρ : A →* (G ≃g G)) : MulAction A V where
  smul a v := ρ a v
  one_smul := one_apply ρ
  mul_smul := mul_apply ρ

/-- **Stabilizer of a graph vertex in a specified action.** This uses Mathlib's point
stabilizer for the action coming from the homomorphism into graph automorphisms. It is a
subgroup of the acting group and need not be normal.

Source: Barber and Dobson, [§1, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public def stabilizer (ρ : A →* (G ≃g G)) (o : V) : Subgroup A :=
  letI := graphAction ρ
  MulAction.stabilizer A o

/-- **Membership in the basepoint stabilizer.** This test exposes the concrete vertex action
underlying the abstract subgroup used in the coset model.

Source: Barber and Dobson, [§1, p. 1](https://arxiv.org/pdf/2407.02316v1#page=1), vertex stabilizer. -/
public theorem mem_stabilizer (ρ : A →* (G ≃g G)) (o : V) (g : A) :
    g ∈ stabilizer ρ o ↔ ρ g o = o := by
  rfl

/-- **Neighborhood data are saturated double-coset data.** The elements mapping the
basepoint to a neighbor form an inverse-closed union of stabilizer double cosets disjoint
from the stabilizer. This part works even when the selected action is not transitive.

Source: Barber and Dobson, [abstract, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem steps_admissible (ρ : A →* (G ≃g G)) (o : V) : Admissible (stabilizer ρ o)
    (steps ρ o) := by
  refine ⟨Set.disjoint_left.mpr ?_, reversed ρ o, ?_⟩
  · intro g m adj
    change G.Adj o (ρ g o) at adj
    rw [(mem_stabilizer ..).mp m] at adj; exact G.loopless.irrefl o adj
  · intro a am b bm; obtain ⟨h, hm, k, km, rfl⟩ := DoubleCoset.mem_doubleCoset.mp bm
    change G.Adj o (ρ a o) at am
    change G.Adj o (ρ (h * a * k) o)
    rw [mul_apply, mul_apply, (mem_stabilizer ..).mp km, ← (mem_stabilizer ρ o h).mp hm]
    apply (ρ h).map_adj_iff.mpr; simpa [(mem_stabilizer ..).mp hm] using am

/-- **Transitive action gives a double-coset graph isomorphism.** Evaluation descends to a
bijection from the left cosets of the point stabilizer to all original vertices. The map also
preserves and reflects adjacency; no normal quotient group structure is used.

Source: G. Sabidussi, *Vertex-transitive graphs*, Monatsh. Math. 68 (1964), 426–438 (not read;
unverified); Barber and Dobson, [§1, p. 1, §4, p. 6](https://arxiv.org/pdf/2407.02316v1#page=6). -/
public noncomputable def cosetIso (ρ : A →* (G ≃g G)) (o : V)
    (onto : Surjective (fun g : A => ρ g o)) :
    cosetGraph (stabilizer ρ o) (steps ρ o) (steps_admissible ρ o) ≃g G := by
  letI := graphAction ρ
  -- Use the orbit–stabilizer map; transitivity promotes its injection to a bijection.
  let ev := MulAction.ofQuotientStabilizer A o
  let iso := Equiv.ofBijective ev ⟨MulAction.injective_ofQuotientStabilizer A o, fun v =>
    by obtain ⟨g, h⟩ := onto v; exact ⟨QuotientGroup.mk g, h⟩⟩
  refine {toEquiv := iso, map_rel_iff' := ?_}
  intro i j; induction i, j using Quotient.inductionOn₂' with
  | _ a b =>
    change G.Adj (ρ a o) (ρ b o) ↔ _; rw [coset_adj, step_iff]

/-- **Coset coordinates on representatives.** The class of `g` goes to `g(o)`. In
particular the point of the identity coset is the chosen base vertex.

Source: Barber and Dobson, [§1, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem cosetIso_mk (ρ : A →* (G ≃g G)) (o : V) (onto : Surjective (fun g : A => ρ g o))
    (a : A) :
    cosetIso ρ o onto (QuotientGroup.mk a) = ρ a o := by rfl

/-- **The graph isomorphism intertwines the given action.** Translating a coset before
identifying its vertex has the same effect as applying the original automorphism afterwards.

Source: Barber and Dobson, [§1, p. 1 and §4, p. 6](https://arxiv.org/pdf/2407.02316v1#page=6), equivariant form of the coset model. -/
public theorem equivariant (ρ : A →* (G ≃g G)) (o : V) (onto : Surjective (fun g : A => ρ g o))
    (g : A) (q : A ⧸ stabilizer ρ o) : cosetIso ρ o onto (g • q) = ρ g (cosetIso ρ o onto q) := by
  induction q using Quotient.inductionOn' with
  | _ a =>
    change cosetIso ρ o onto (QuotientGroup.mk (g * a)) = _
    rw [cosetIso_mk, cosetIso_mk, mul_apply]

/-- **A vertex-transitive graph in coset coordinates.** Choosing the entire automorphism
group is always sufficient for a vertex-transitive graph. The construction above also allows
a smaller transitive group and retains that group's particular stabilizer and connection set.

Source: G. Sabidussi, *Vertex-transitive graphs*, Monatsh. Math. 68 (1964), 426–438 (not read;
unverified); Barber and Dobson, [§1, p. 1 and §4, p. 6](https://arxiv.org/pdf/2407.02316v1#page=6). -/
public noncomputable def transitiveModel (vt : G.IsVertexTransitive) (o : V) :
    cosetGraph (stabilizer (MonoidHom.id (G ≃g G)) o) (steps (MonoidHom.id _) o)
      (steps_admissible _ _) ≃g G := cosetIso (MonoidHom.id _) o (vt o)


/-- **Changing the base vertex conjugates the connection data.** Moving the basepoint by
`h` conjugates the connection set by `h`. Left and right multiplication must not be interchanged
when the group is nonabelian.

Source: Barber and Dobson, [§1, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3); basepoint change derived here. -/
public theorem change_base (ρ : A →* (G ≃g G)) (o : V) (h a : A) :
    a ∈ steps ρ (ρ h o) ↔ h⁻¹ * a * h ∈ steps ρ o := by
  change G.Adj (ρ h o) (ρ a (ρ h o)) ↔ G.Adj o (ρ (h⁻¹ * a * h) o)
  rw [← (ρ h⁻¹).map_adj_iff, undo, mul_apply, mul_apply]

/-- **Regularity in a transitive subgroup can be read from the stabilizer.** Surjectivity
alone yields a coset model; it gives group coordinates exactly when the stabilizer is trivial.

Source: Ding et al., [§1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1); Barber and Dobson, [Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem regular_iff_stabilizer (K : Subgroup (G ≃g G)) (o : V) (onto : Surjective (fun k :
    K => k.val o)) :
    Regular K ↔ stabilizer K.subtype o = ⊥ := by
  rw [regular_iff_bijective K o]; constructor
  · rintro ⟨inj, _⟩
    refine le_antisymm ?_ bot_le
    intro g gm; exact (Subgroup.mem_bot).mpr (inj ((mem_stabilizer ..).mp gm))
  · intro eq; refine ⟨?_, onto⟩; intro a b same
    change a.val o = b.val o at same
    have m : a⁻¹ * b ∈ stabilizer K.subtype o := by
      rw [mem_stabilizer, mul_apply]; change K.subtype a⁻¹ (b.val o) = o; rw [← same]; exact undo ..
    rw [eq, Subgroup.mem_bot] at m; exact (inv_mul_eq_one.mp m)

/-- **Even-order Cayley graphs have a fixed-point-free involution.** An element of order two
in the regular subgroup gives an automorphism of order two fixing no vertex. This is a
necessary test: its converse is not asserted.

Source: Ding et al., [Sabidussi's criterion, §1, p. 1](https://arxiv.org/pdf/2611.21555v1#page=1); consequence of regularity and Cauchy's theorem. -/
public theorem even_involution [Finite V] (model : IsCayley G) (even : 2 ∣ Nat.card V) :
    ∃ f : G ≃g G, Function.Involutive (fun x => f x) ∧ ∀ x, f x ≠ x := by
  classical
  let _ : Nonempty V := by obtain ⟨A, grp, S, ⟨e⟩⟩ := model; exact ⟨e 1⟩
  obtain ⟨K, reg⟩ := criterion.mp model; let o := Classical.arbitrary V
  let coord := regularIso K reg o; let _ : Finite K := Finite.of_equiv V coord.toEquiv.symm
  have size := Nat.card_congr coord.toEquiv
  obtain ⟨k, ord⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (size ▸ even)
  obtain ⟨pow, ne⟩ := orderOf_eq_prime_iff.mp ord; rw [pow_two] at pow
  refine ⟨k.val, fun x => ?_, fun x hx => ne (((regular_iff_bijective K x).mp reg).1
    (show k.val x = (1 : K).val x from hx))⟩
  · change K.subtype k (K.subtype k x) = x; rw [← mul_apply, pow, one_apply]

end SimpleGraph.Sabidussi
