/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KernelListColoring
public import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup

/-!
# Richardson's theorem for directed kernels

The parity hypothesis is on simple **directed** cycles, not undirected cycles. Splitting a
closed walk at a repeated vertex propagates the parity to walks. In a terminal strongly
connected component, the parity of a walk from a root then determines a bipartition. One
class absorbs that component; pruning it and its in-neighbors permits induction.
-/
namespace Digraph.Richardson
open Finset Relation
variable {V : Type*}

/-- **No odd simple directed cycle.** List the distinct vertices of a cycle as `a :: p`;
the final arc must lead back to `a`. The length is the number of vertices in the list. A loop
is a one-cycle and is excluded by this condition; opposite arcs form an allowed two-cycle.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois and Meunier, [*Revisiting classical results on kernels in
digraphs*, arXiv:2502.02482v1 (2025), §1.2, p. 2](https://arxiv.org/pdf/2502.02482v1#page=2), odd
directed cycles. -/
@[expose] public def NoOddCycle (D : Digraph V) := ∀ (a : V) (p : List V), (a :: p).Nodup →
    (a :: (p ++ [a])).IsChain D.Adj → Even (p.length + 1)

-- The list records outgoing vertices, omitting the terminal copy. Its length counts arcs;
-- concatenation then appends lists without inserting or deleting a vertex.

private inductive Route (r : V → V → Prop) : V → List V → V → Prop
  | nil (a : V) : Route r a [] a
  | cons {a b c : V} {p : List V} : r a b → Route r b p c → Route r a (a :: p) c

private lemma join {r : V → V → Prop} {a b c : V} {p q : List V} (x : Route r a p b) (y :
    Route r b q c) : Route r a (p ++ q) c := by
  induction x with
  | nil => exact y
  | cons e _ ih => exact .cons e (ih y)

private lemma single {r : V → V → Prop} {a b : V} (e : r a b) : Route r a [a] b := .cons e (.nil b)

private lemma start {r : V → V → Prop} {a b x : V} {p : List V} (w : Route r a (x :: p) b) :
    a = x := by
  cases w; rfl

private lemma splitAt {r : V → V → Prop} {a b : V} (p q : List V) (w : Route r a (p ++ q) b) :
    ∃ c, Route r a p c ∧ Route r c q b := by
  induction p generalizing a with
  | nil => exact ⟨a, .nil a, w⟩
  | cons x p ih =>
    cases w with
    | cons e t =>
      obtain ⟨c, u, v⟩ := ih t
      exact ⟨c, .cons e u, v⟩

private lemma chain {r : V → V → Prop} {a b : V} {p : List V} (w : Route r a p b) :
    (p ++ [b]).IsChain r := by
  induction w with
  | nil =>
    simp
  | @cons x y z p e w ih => cases p with
    | nil => cases w; simpa using e
    | cons v p =>
      obtain rfl := start w; exact List.isChain_cons_cons.mpr ⟨e, ih⟩

private lemma from_chain {r : V → V → Prop} (a b : V) (p : List V) (w : (a ::
    (p ++ [b])).IsChain r) : Route r a (a :: p) b := by
  induction p generalizing a with
  | nil => exact single (by simpa using w)
  | cons x p ih =>
    obtain ⟨e, rest⟩ := List.isChain_cons_cons.mp w; exact .cons e (ih x rest)

private lemma repetition {p : List V} (bad : ¬p.Nodup) : ∃ u x v w, p = u ++ x :: (v ++ x :: w) :=
    by
  induction p with
  | nil =>
    simp at bad
  | cons x p ih =>
    by_cases m : x ∈ p
    · obtain ⟨v, w, rfl⟩ := List.mem_iff_append.mp m; exact ⟨[], x, v, w, rfl⟩
    · have b : ¬p.Nodup := fun n => bad (List.nodup_cons.mpr ⟨m, n⟩)
      obtain ⟨u, y, v, w, rfl⟩ := ih b; exact ⟨x :: u, y, v, w, rfl⟩

private lemma even_return {D : Digraph V} (h : NoOddCycle D) {a : V} {p : List V} (w :
    Route D.Adj a p a) : Even p.length := by
  generalize eq : p.length = n; induction n using
    Nat.strong_induction_on generalizing p a with | ind n ih => ?_
  by_cases nd : p.Nodup
  · cases p with
    | nil =>
      simp [← eq]
    | cons x p =>
      obtain rfl := start w; rw [← eq]; exact h _ _ nd (chain w)
  · obtain ⟨u, x, v, t, rfl⟩ := repetition nd
    obtain ⟨y, left, rem⟩ := splitAt u _ w; have same := start rem; subst y
    obtain ⟨z, loop, right⟩ := splitAt (x :: v) (x :: t) (by simpa using rem)
    have same := start right; subst z
    have len := eq; simp only [List.length_append, List.length_cons] at len
    have e₁ := ih (x :: v).length (by simp; omega) loop rfl
    have e₂ := ih (u ++ x :: t).length (by simp; omega) (join left right) rfl
    rw [Nat.even_iff] at e₁ e₂ ⊢; simp only [List.length_append, List.length_cons] at e₁ e₂; omega

/-- **Every odd closed directed walk contains an odd simple directed cycle.** Equivalently,
forbidding odd simple cycles forces every closed directed listing to have even length,
regardless of repeated vertices. No finiteness of the ambient vertex type is needed.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2), simple odd-cycle hypothesis; closed-walk reduction by
splitting at repetitions. -/
public theorem noOdd_iff_closed (D : Digraph V) : NoOddCycle D ↔ ∀ (a : V) (p : List V), (a ::
    (p ++ [a])).IsChain D.Adj → Even (p.length + 1) := by
  exact ⟨fun h a p w => even_return h (from_chain a a p w), fun h a p _ w => h a p w⟩

private lemma lift_route {r s : V → V → Prop} (le : ∀ x y, r x y → s x y) {a b : V} {p :
    List V} (w : Route r a p b) : Route s a p b := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (le _ _ e) ih

private lemma rtc {r : V → V → Prop} {a b : V} {p : List V} (w : Route r a p b) :
    ReflTransGen r a b := by
  induction w with
  | nil => exact .refl
  | cons e _ ih => exact .head e ih

private lemma concrete {r : V → V → Prop} {a b : V} (w : ReflTransGen r a b) :
    ∃ l, Route r a l b := by
  induction w with
  | refl => exact ⟨[], .nil _⟩
  | tail _ e ih =>
    obtain ⟨l, t⟩ := ih; exact ⟨_, join t (single e)⟩

private lemma same_parity {D : Digraph V} (no : NoOddCycle D) {r : V → V → Prop} (le :
    ∀ x y, r x y → D.Adj x y) {a b : V} {p q : List V} (u : Route r a p b) (v : Route r a q b)
      (back : ReflTransGen r b a) : p.length % 2 = q.length % 2 := by
  obtain ⟨t, w⟩ := concrete back
  have x := even_return no (lift_route le (join u w))
  have y := even_return no (lift_route le (join v w))
  rw [Nat.even_iff, List.length_append] at x y; omega

private def arc (r : V → V → Prop) (S : Finset V) (x y : V) := x ∈ S ∧ y ∈ S ∧ r x y

private abbrev reaches (r : V → V → Prop) (S : Finset V) := ReflTransGen (arc r S)

/-- **Bounded forward search in an induced digraph.** Each round retains visited vertices
and adds all their out-neighbors in `S`. This computes reachability once there have been
`S.card` rounds, including the length-zero walk at a root in `S`.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§2, p.
5](https://arxiv.org/pdf/2502.02482v1#page=5), directed reachability and strong components; finite
search implementation. -/
@[expose] public def explored [DecidableEq V] (r : V → V → Prop) [DecidableRel r] (S :
    Finset V) (a : V) : ℕ → Finset V
  | 0 => if a ∈ S then {a} else ∅
  | k + 1 => let U := explored r S a k; U ∪ S.filter (fun y => ∃ x ∈ U, r x y)

private def expand [DecidableEq V] (r : V → V → Prop) [DecidableRel r] (S U : Finset V) :=
    U ∪ S.filter (fun y => ∃ x ∈ U, r x y)

private lemma search_spec [DecidableEq V] (r : V → V → Prop) [DecidableRel r] (S : Finset V) {a :
    V} (root : a ∈ S) (y : V) : y ∈ explored r S a S.card ↔ reaches r S a y := by
  let F := explored r S a; have step (k : ℕ) : F k ⊆ F (k + 1) := subset_union_left
  have inside (k : ℕ) : F k ⊆ S := by
    induction k with
    | zero =>
      simp [F, explored, root]
    | succ k ih => exact union_subset ih (filter_subset ..)
  have sound (k : ℕ) {v : V} (m : v ∈ F k) : reaches r S a v := by
    induction k generalizing v with
    | zero =>
      have eq : v = a := by simpa [F, explored, root] using m
      subst v; exact .refl
    | succ k ih =>
      rcases mem_union.mp m with old | add
      · exact ih old
      · obtain ⟨vs, u, um, edge⟩ := mem_filter.mp add; exact (ih um).tail ⟨inside _ um, vs, edge⟩
  have stable (k : ℕ) : F (k + 1) = F k ∨ k + 1 ≤ (F k).card := by
    induction k with
    | zero => right; simp [F, explored, root]
    | succ k ih =>
      have next (eq : F (k + 1) = F k) : F (k + 2) = F (k + 1) := congrArg (expand r S) eq
      rcases ih with eq | large
      · exact Or.inl (next eq)
      · by_cases p : F (k + 1) = F k
        · exact Or.inl (next p)
        · have lt := card_lt_card (show F k ⊂ F (k + 1) from lt_of_le_of_ne (step k) (Ne.symm p))
          exact Or.inr (by omega)
  have size := card_le_card (inside S.card)
  have fixed : F (S.card + 1) = F S.card := (stable _).resolve_right (by omega)
  have hit (k : ℕ) : a ∈ F k := by
    induction k with
    | zero =>
      simp [F, explored, root]
    | succ k ih => exact step k ih
  refine ⟨sound _, ?_⟩; intro w; induction w with
  | refl => exact hit _
  | @tail x y _ e ih =>
    change y ∈ F S.card
    rw [← fixed]; exact mem_union_right _ (mem_filter.mpr ⟨e.2.1, _, ih, e.2.2⟩)

/-- **Forward search equals induced reachability.** On a selected start vertex, membership
after `S.card` rounds is exactly reflexive transitive reachability by arcs whose two
endpoints stay in `S`. No reach through a deleted vertex is counted.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§2, p.
5](https://arxiv.org/pdf/2502.02482v1#page=5), component reachability; bounded expansion proof. -/
public theorem explored_iff [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {S : Finset V}
    {a : V} (root : a ∈ S) (b : V) : b ∈ explored D.Adj S a S.card ↔
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.Adj x y) a b := search_spec _ _ root b

/-- **Terminal strong component in an induced digraph.** A root is terminal when every
vertex it reaches inside `S` can also return. Its reachable set is then one strongly
connected component with no arc into a different component of the induced digraph.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§2, p.
5](https://arxiv.org/pdf/2502.02482v1#page=5), strong components ordered by reachability. -/
@[expose] public def Terminal [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S :
    Finset V) (a : V) := a ∈ S ∧ ∀ x ∈ explored D.Adj S a S.card, a ∈ explored D.Adj S x S.card

private lemma stays {r : V → V → Prop} {S : Finset V} {a b : V} (aS : a ∈ S) (w :
    reaches r S a b) : b ∈ S := by
  induction w with
  | refl => exact aS
  | tail _ e _ => exact e.2.1

private lemma terminal_exists [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S :
    Finset V) (live : S.Nonempty) : ∃ a, Terminal D S a := by
  let R (a : V) := explored D.Adj S a S.card
  obtain ⟨a, aS, best⟩ := S.exists_min_image (fun x => (R x).card) live
  refine ⟨a, aS, ?_⟩; intro b bm; have ab := (search_spec _ S aS b).mp bm; have bs := stays aS ab
  have sub : R b ⊆ R a := fun x m => (search_spec _ S aS x).mpr (ab.trans
    ((search_spec _ S bs x).mp m))
  have eq := eq_of_subset_of_card_le sub (best b bs)
  change a ∈ R b; rw [eq]; exact (search_spec _ S aS a).mpr .refl

private def jump (r : V → V → Prop) (S : Finset V) (x y : V) := ∃ z ∈ S, r x z ∧ r z y

private instance decJump (r : V → V → Prop) [DecidableRel r] (S : Finset V) : DecidableRel
    (jump r S) := fun x y => by unfold jump; infer_instance

private lemma doubled {r : V → V → Prop} {S : Finset V} {a b : V} (w : reaches
    (jump r S) S a b) : ∃ p, Route (arc r S) a p b ∧ Even p.length := by
  induction w with
  | refl => exact ⟨[], .nil _, by simp⟩
  | @tail u v _ step ih =>
    obtain ⟨p, walk, even⟩ := ih
    obtain ⟨um, vm, z, zm, e, f⟩ := step
    refine ⟨p ++ [u, z], join walk (.cons ⟨um, zm, e⟩ (.cons ⟨zm, vm, f⟩ (.nil v))), ?_⟩
    rw [Nat.even_iff] at even ⊢; simp at *; omega

private lemma compress {r : V → V → Prop} {S : Finset V} {a b : V} {p : List V} (w : Route
    (arc r S) a p b) (even : Even p.length) : reaches (jump r S) S a b := by
  induction p using List.twoStepInduction generalizing a with
  | nil => cases w; exact .refl
  | singleton x =>
    simp at even
  | cons_cons x y p ih _ =>
    cases w with
    | cons e t =>
      cases t with
      | cons f u =>
        exact .head ⟨e.1, f.2.1, _, e.2.1, e.2.2, f.2.2⟩ (ih u
          (by rw [Nat.even_iff] at even ⊢; simp at *; omega))

/-- **Even-walk class of a root.** Search using pairs of consecutive directed arcs, with
the intermediate vertex also in `S`. In a terminal strong component without odd directed
cycles this class is independent and absorbs every vertex of the component outside it.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2); parity-class construction. -/
@[expose] public def evenClass [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S :
    Finset V) (a : V) : Finset V := explored (fun x y => ∃ z ∈ S, D.Adj x z ∧ D.Adj z y) S a S.card

private lemma even_mem [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) {a :
    V} (root : a ∈ S) (b : V) : b ∈ evenClass D S a ↔ ∃ p, Route (arc D.Adj S) a p b ∧
      Even p.length := by
  change b ∈ explored (jump D.Adj S) S a S.card ↔ _
  rw [search_spec _ _ root]; exact ⟨doubled, fun ⟨_, w, e⟩ => compress w e⟩

/-- **Parity partition of a terminal strong component.** A root lies in its even class.
Every arc starting in its component and ending in the selected vertex set stays in the
component and crosses the parity partition. Every vertex of the other class has an
outgoing arc to the even class, including when the ambient graph has other components.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2), parity argument underlying the kernel theorem. -/
public theorem terminal_partition [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (no :
    NoOddCycle D) (S : Finset V) (a : V) (term : Terminal D S a) :
    let C := explored D.Adj S a S.card; let K := evenClass D S a
    a ∈ K ∧ K ⊆ C ∧ C ⊆ S ∧ (∀ x ∈ C, ∀ y ∈ S, D.Adj x y → y ∈ C ∧ (y ∈ K ↔ x ∉ K)) ∧
      ∀ x ∈ C, x ∉ K → ∃ y ∈ K, D.Adj x y := by
  let C := explored D.Adj S a S.card; let K := evenClass D S a
  have root := term.1; have aa : a ∈ K := (even_mem D S root a).mpr ⟨[], .nil _, by simp⟩
  have kc : K ⊆ C := by
    intro x m
    obtain ⟨p, w, _⟩ := (even_mem D S root x).mp m; exact (search_spec _ _ root x).mpr (rtc w)
  have cs : C ⊆ S := fun x m => stays root ((search_spec _ _ root x).mp m)
  have ret {x : V} (m : x ∈ C) := (search_spec _ _ (cs m) a).mp (term.2 x m)
  have iff {x : V} (m : x ∈ C) {p : List V} (u : Route (arc D.Adj S) a p x) : x ∈ K ↔
    Even p.length := by
    constructor
    · intro xk
      obtain ⟨q, v, e⟩ := (even_mem D S root x).mp xk
      rw [Nat.even_iff] at e ⊢; exact (same_parity no (fun _ _ h => h.2.2) u v (ret m)).trans e
    · exact fun e => (even_mem D S root x).mpr ⟨p, u, e⟩
  have toggle {x y : V} (xm : x ∈ C) (ys : y ∈ S) (edge : D.Adj x y) : y ∈ C ∧ (y ∈ K ↔ x ∉ K) := by
    have rx := (search_spec _ _ root x).mp xm
    obtain ⟨p, w⟩ := concrete rx; have jump' : arc D.Adj S x y := ⟨cs xm, ys, edge⟩
    have ym := (search_spec _ _ root y).mpr (rx.tail jump')
    refine ⟨ym, ?_⟩
    rw [iff ym (join w (single jump')), iff xm w, Nat.even_iff, Nat.even_iff]
    simp only [List.length_append, List.length_singleton]; omega
  refine ⟨aa, kc, cs, fun x xm y ys ed => toggle xm ys ed, ?_⟩; intro x xm other
  obtain ⟨p, walk⟩ := concrete (ret xm); cases walk with
  | nil => exact (other aa).elim
  | cons ed _ => exact ⟨_, (toggle xm ed.2.1 ed.2.2).2.mpr other, ed.2.2⟩

/-- **Semi-kernel of an induced subdigraph.** The set is independent and contained in the
ambient selection. If any vertex of that selection receives an arc from the semi-kernel,
it sends an arc back into the semi-kernel (not necessarily to the very same vertex).

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§3.1.1, Lemma 3.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8), semi-kernels. -/
@[expose] public def SemiKernel (D : Digraph V) (S K : Finset V) := K ⊆ S ∧
    (∀ x ∈ K, ∀ y ∈ K, ¬D.Adj x y) ∧ ∀ x ∈ K, ∀ y ∈ S, D.Adj x y → ∃ z ∈ K, D.Adj y z

private lemma class_safe [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (no :
    NoOddCycle D) (S : Finset V) (a : V) (term : Terminal D S a) : (evenClass D S a).Nonempty ∧
      SemiKernel D S (evenClass D S a) := by
  obtain ⟨aa, kc, cs, flip, absorb⟩ := terminal_partition D no S a term
  refine ⟨⟨_, aa⟩, fun _ m => cs (kc m), ?_, ?_⟩
  · intro _ x _ y ed; exact ((flip _ (kc x) _ (cs (kc y)) ed).2.mp y) x
  · intro _ x y ys ed; obtain ⟨c, f⟩ := flip _ (kc x) y ys ed
    exact absorb y c (fun k => (f.mp k) x)

/-- **Residual vertices after taking a semi-kernel.** Remove the selected vertices and
all vertices in `S` that send an arc into `K`. If `K` is a semi-kernel, every out-neighbor
of `K` in `S` also sends an arc back into `K`. The converse can fail: a vertex absorbed
by `K` need not receive any arc from it.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [Lemma 3.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8), deletion of the closed in-neighborhood. -/
@[expose] public def remaining [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S K :
    Finset V) := S.filter (fun x => x ∉ K ∧ ∀ y ∈ K, ¬D.Adj x y)

private lemma rest_sub [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S K : Finset V) :
    remaining D S K ⊆ S := filter_subset ..

private lemma shrink [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {S K : Finset V} (h :
    SemiKernel D S K) (ne : K.Nonempty) : (remaining D S K).card < S.card := by
  have sub : remaining D S K ⊆ S := filter_subset ..; apply card_lt_card; apply lt_of_le_of_ne sub
  intro eq
  obtain ⟨x, xk⟩ := ne
  have m : x ∈ remaining D S K := (congrArg (fun T : Finset V => x ∈ T) eq).mpr (h.1 xk)
  exact (mem_filter.mp m).2.1 xk

/-- **Glue a semi-kernel to a residual kernel.** A kernel of the residual induced digraph
unites with the semi-kernel to form a kernel of the whole selection. Semi-kernel absorption
rules out arcs *from* the first part to the second, as well as arcs in the reverse direction.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [Lemma 3.1 and proof, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8). -/
public theorem glue [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {S K B : Finset V} (h :
    SemiKernel D S K) (ker : D.IsKernelOn (remaining D S K) B) : D.IsKernelOn S
      (↑(K ∪ B) : Set V) := by
  classical
  have rest {x : V} (m : x ∈ B) := mem_filter.mp (show x ∈ remaining D S K from ker.1 m)
  refine ⟨?_, ?_, ?_⟩
  · intro x m; rcases mem_union.mp m with k | b
    · exact h.1 k
    · exact (rest b).1
  · intro x xm y ym ed; rcases mem_union.mp xm with k | b <;> rcases mem_union.mp ym with j | z
    · exact h.2.1 x k y j ed
    · obtain ⟨v, vk, yv⟩ := h.2.2 x k y (rest z).1 ed; exact (rest z).2.2 v vk yv
    · exact (rest b).2.2 y j ed
    · exact ker.2.1 x b y z ed
  · intro x xs no
    have nk : x ∉ K := fun m => no (mem_union_left _ m); by_cases hit : ∃ y ∈ K, D.Adj x y
    · obtain ⟨y, yk, ed⟩ := hit; exact ⟨y, mem_union_left _ yk, ed⟩
    · have xr : x ∈ remaining D S K := mem_filter.mpr ⟨xs, nk, fun y m ed => hit ⟨y, m, ed⟩⟩
      obtain ⟨y, m, ed⟩ := ker.2.2 x xr (fun m => no (mem_union_right _ m))
      exact ⟨y, mem_union_right _ m, ed⟩

/-- **Semi-kernels suffice for kernel-perfectness.** On a finite digraph it is equivalent
to require a nonempty semi-kernel on every nonempty induced subdigraph or to require an
actual kernel on every selection. This statement does not assume any cycle parity.

Source: H. Galeana-Sánchez and V. Neumann-Lara, *On kernel-perfect critical digraphs*, Discrete
Math. 59 (1986), 257–265 (not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [Lemma
3.1, p. 8](https://arxiv.org/pdf/2502.02482v1#page=8). -/
public theorem kernelPerfect_iff_semi [Finite V] (D : Digraph V) : D.IsKernelPerfect ↔ ∀ S :
    Finset V, S.Nonempty → ∃ K : Finset V, K.Nonempty ∧ SemiKernel D S K := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro all S ne
    obtain ⟨K, ok⟩ := all S; refine ⟨K.toFinset, by simpa using ok.nonempty ne, ?_, ?_, ?_⟩
    · simpa using ok.1
    · simpa using ok.2.1
    · intro x m y ys ed
      have xk := Set.mem_toFinset.mp m
      have yk : y ∉ K := fun hit => ok.2.1 x xk y hit ed
      obtain ⟨z, zk, yz⟩ := ok.2.2 y ys yk; exact ⟨z, Set.mem_toFinset.mpr zk, yz⟩
  · intro all; have build (S : Finset V) : ∃ K : Finset V, D.IsKernelOn S K := by
      induction S using Finset.strongInductionOn with | _ S ih => ?_
      rcases S.eq_empty_or_nonempty with rfl | ne
      · exact ⟨∅, by simp [Digraph.IsKernelOn]⟩
      · obtain ⟨K, live, ok⟩ := all S ne
        have lt : remaining D S K ⊂ S := lt_of_le_of_ne (rest_sub D S K) (fun eq => (Nat.ne_of_lt
          (shrink D ok live)) (congrArg Finset.card eq))
        obtain ⟨B, b⟩ := ih _ lt; exact ⟨K ∪ B, glue D ok b⟩
    intro T; obtain ⟨K, ok⟩ := build T.toFinset; exact ⟨K, by simpa using ok⟩

/-- **Richardson's kernel theorem.** Every finite digraph without an odd directed cycle
is kernel-perfect: on every induced vertex set there is an independent set absorbing each
remaining vertex in one outgoing step. Odd undirected cycles alone are not obstructions.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p. 2 and §3.1.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=2). -/
public theorem kernelPerfect_of_noOddCycle [Finite V] {D : Digraph V} (no : NoOddCycle D) :
    D.IsKernelPerfect := by
  classical
  apply (kernelPerfect_iff_semi D).mpr
  intro S live
  obtain ⟨a, t⟩ := terminal_exists D S live; exact ⟨evenClass D S a, class_safe D no S a t⟩

/-- **Recognize a root of an odd closed walk.** Search for an outgoing arc whose head
reaches the root again in an even number of directed steps inside `S`. Membership means
an odd closed walk through this root; it need not mean a simple odd cycle through this
particular root.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2), Richardson's hypothesis; finite parity-search test.
-/
@[expose] public def oddRoots [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S :
    Finset V) : Finset V := S.filter (fun a => ∃ y ∈ S, D.Adj a y ∧ a ∈ evenClass D S y)

/-- **Exact finite test for the odd-cycle hypothesis.** The full vertex set has no detected
odd return exactly when the graph has no odd simple directed cycle. In the reverse direction
any simple odd cycle supplies a first arc and an even-length return at its head.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2); closed-walk reduction and test. -/
public theorem oddRoots_empty_iff [Fintype V] [DecidableEq V] (D :
    Digraph V) [DecidableRel D.Adj] : oddRoots D univ = ∅ ↔ NoOddCycle D := by
  constructor
  · intro empty a p _ ch; by_contra! bad; have start' := from_chain a a p ch
    cases start' with | cons e w => ?_
    rename_i y
    have localWalk := lift_route (s := arc D.Adj univ) (fun u v ed => ⟨mem_univ _, mem_univ _,
      ed⟩) w
    have eLen : Even p.length := by rw [Nat.odd_iff] at bad; rw [Nat.even_iff]; omega
    have hit : a ∈ oddRoots D univ := mem_filter.mpr ⟨mem_univ _, y, mem_univ _, e, (even_mem D _
      (mem_univ _) _).mpr ⟨p, localWalk, eLen⟩⟩
    rw [empty] at hit; exact notMem_empty _ hit
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro a m
    obtain ⟨_, y, ys, e, back⟩ := mem_filter.mp m
    obtain ⟨p, w, even⟩ := (even_mem D _ ys _).mp back
    have closed := even_return h (join (single e) (lift_route (fun _ _ ed => ed.2.2) w))
    rw [Nat.even_iff] at closed even
    simp only [List.length_append, List.length_singleton] at closed; omega

/-- **Find a terminal root from an inventory.** Select the first vertex lying in a
terminal strongly connected component of the induced digraph. Repetitions in the inventory
are harmless; completeness is guaranteed if the inventory contains the selected vertices.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§2, p.
5](https://arxiv.org/pdf/2502.02482v1#page=5), reachability order on components; finite
implementation. -/
@[expose] public def root? [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (labels :
    List V) (S : Finset V) : Option V := labels.find? (fun a => decide (a ∈ S ∧
      ∀ x ∈ explored D.Adj S a S.card, a ∈ explored D.Adj S x S.card))

private lemma root_sound [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj] {labels : List V}
    {S : Finset V} {a : V} (eq : root? D labels S = some a) : Terminal D S a := by
  unfold root? at eq; have h := List.find?_some eq; unfold Terminal; exact of_decide_eq_true h

private lemma root_complete [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (labels :
    List V) (S : Finset V) (ne : S.Nonempty) (cover : ∀ v ∈ S, v ∈ labels) : ∃ a,
      root? D labels S = some a := by
  obtain ⟨a, ha⟩ := terminal_exists D S ne; cases eq : root? D labels S with
  | some v => exact ⟨_, rfl⟩
  | none =>
    unfold root? at eq; have no := List.find?_eq_none.mp eq a (cover a ha.1)
    have yes : decide (a ∈ S ∧ ∀ x ∈ explored D.Adj S a S.card,
        a ∈ explored D.Adj S x S.card) = true := decide_eq_true ha
    simp [yes] at no

/-- **Test a semi-kernel before using it.** The three finite checks verify containment,
independence, and one-step responses to every arc leaving a selected vertex in `S`.
This permits safe rejection even if the input graph fails Richardson's hypothesis.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§3.1.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8), semi-kernel property. -/
@[expose] public def validPiece [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S K :
    Finset V) : Bool := decide (K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬D.Adj x y) ∧
      ∀ x ∈ K, ∀ y ∈ S, D.Adj x y → ∃ z ∈ K, D.Adj y z)

private lemma valid_iff [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S K : Finset V) :
    validPiece D S K = true ↔ SemiKernel D S K := decide_eq_true_iff

/-- **Compute an absorbing independent set by parity pruning.** Select a terminal root,
take its even class and recurse after deleting the class and its in-neighbors. Fuel counts
pruning rounds. On arbitrary input a returned set is certified; `none` makes no assertion
that a kernel is impossible.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p. 2 and Lemma 3.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8); terminal-component parity construction. -/
@[expose] public def solve [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (labels :
    List V) : ℕ → Finset V → Option (Finset V)
  | 0, S => if S = ∅ then some ∅ else none
  | k + 1, S => if S = ∅ then some ∅ else match root? D labels S with
    | none => none
    | some a =>
      let K := evenClass D S a
      if validPiece D S K then (solve D labels k (remaining D S K)).map (K ∪ ·) else none

/-- **Soundness of the kernel solver.** Successful output satisfies the existing induced
kernel predicate on the original labels. No assumption on cycles, inventory coverage or
initial fuel is required to check a success.

Source: Langlois–Meunier, arXiv:2502.02482v1 (2025), [Lemma 3.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8), gluing of residual kernels. -/
public theorem solve_sound [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {labels :
    List V} {k : ℕ} {S K : Finset V} (eq : solve D labels k S = some K) : D.IsKernelOn S K := by
  induction k generalizing S K with
  | zero =>
    rw [solve] at eq; split at eq
    · rename_i e; cases eq; simp [e, Digraph.IsKernelOn]
    · contradiction
  | succ k ih =>
    rw [solve] at eq; split at eq
    · rename_i e; cases eq; simp [e, Digraph.IsKernelOn]
    · cases rt : root? D labels S with
      | none =>
        simp [rt] at eq
      | some a =>
        rw [rt] at eq; dsimp only at eq
        split at eq
        · rename_i yes; cases r : solve D labels k (remaining D S (evenClass D S a)) with
          | none =>
            simp [r] at eq
          | some T =>
            have out : evenClass D S a ∪ T = K := by simpa [r] using eq
            rw [← out]; exact glue D ((valid_iff ..).mp yes) (ih r)
        · contradiction

/-- **Completeness of the bounded solver on odd-cycle-free inputs.** If the inventory
covers the selected vertices, at most one round per selected vertex suffices to produce
a kernel, on the empty selection as well. There is no search among all subsets of `S`.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p. 2 and Lemma 3.1, p.
8](https://arxiv.org/pdf/2502.02482v1#page=8), constructive refinement. -/
public theorem solve_complete [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (no :
    NoOddCycle D) (labels : List V) (k : ℕ) (S : Finset V) (cover : ∀ v ∈ S, v ∈ labels)
      (bound : S.card ≤ k) : ∃ K, solve D labels k S = some K ∧ D.IsKernelOn S K := by
  suffices ok : ∃ K, solve D labels k S = some K by
    obtain ⟨K, hit⟩ := ok; exact ⟨K, hit, solve_sound D hit⟩
  induction k generalizing S with
  | zero =>
    have e := card_eq_zero.mp (Nat.le_zero.mp bound); exact ⟨∅, by simp [solve, e]⟩
  | succ k ih =>
    by_cases e : S = ∅
    · exact ⟨∅, by simp [solve, e]⟩
    obtain ⟨a, rt⟩ := root_complete D labels S (nonempty_iff_ne_empty.mpr e) cover
    let B := evenClass D S a
    obtain ⟨live, safe⟩ := class_safe D no S a (root_sound rt)
    have good := (valid_iff D S B).mpr safe; have less := shrink D safe live
    change (remaining D S B).card < S.card at less
    obtain ⟨K, found⟩ := ih (remaining D S B) (fun v m => cover v (rest_sub D S B m)) (by omega)
    exact ⟨B ∪ K, by rw [solve, ite_eq_right e, rt]; change (if validPiece D S B then
      (solve D labels k (remaining D S B)).map (B ∪ ·) else none) = _; simp [good, found]⟩

/-- **List coloring from the absence of odd directed cycles.** An orientation with no odd
directed cycle admits a proper coloring from any lists with more available colors at each
vertex than its number of out-neighbors. Richardson supplies the kernel-perfectness needed
by the kernel lemma; no separate assumption on induced kernels is required.

Source: M. Richardson, *On weakly ordered systems*, Bull. Amer. Math. Soc. 52 (1946), no. 2, 113–116
(not read; unverified); Langlois–Meunier, arXiv:2502.02482v1 (2025), [§1.2, p.
2](https://arxiv.org/pdf/2502.02482v1#page=2); application of the kernel list-coloring lemma. -/
public theorem listColoring_of_noOdd [Finite V] {D : Digraph V} {G : SimpleGraph V} (oriented :
    G.IsOrientation D.Adj) (no : NoOddCycle D) {C : Type*} (L : V →
      Set C) (enough : ∀ v, (Digraph.SecondNeighborhood.outDegree D v : ℕ∞) <
        (L v).encard) : ∃ c : G.Coloring C, ∀ v, c v ∈ L v :=
          oriented.exists_listColoring_of_kernelPerfect (kernelPerfect_of_noOddCycle no) L enough

end Digraph.Richardson
