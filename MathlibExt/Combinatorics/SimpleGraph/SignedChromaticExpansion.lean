/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Signed chromatic expansions with an involution of colors

Positive edges forbid equality, and negative edges forbid equality after applying the
involution. In a term of the expansion an unbalanced component forces its root to be a fixed
color; a balanced component leaves the root completely free. Spanning subgraphs keep isolates.
-/
namespace SimpleGraph.SignedChromatic
open Finset Function
variable {V α : Type*}

/-- **Signed color transport.** A positive edge leaves a color unchanged and a negative edge
applies the palette involution. We take `true` to mean negative, as in `SignedCycleBalance`.

Source: Thomas Zaslavsky, [*Signed graph coloring*, §1.3, p. 219](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=5), for signed colors. Here negation may be any involution. -/
@[expose] public def act (τ : α → α) (s : Bool) (z : α) : α := if s then τ z else z

private lemma double {τ : α → α} (inv : Involutive τ) (s : Bool) : Involutive (act τ s) := by
  intro z; cases s <;> simp [act, inv z]

/-- **Proper coloring of a signed graph.** On every edge the color at the second endpoint
must differ from the signed transport of the first. The definition uses unordered edge signs
and puts no constraints on nonedges.

Source: Zaslavsky, [§1.3, p. 219](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=5); this is the loopless simple-graph case with a general involution. -/
@[expose] public def Proper (G : SimpleGraph V) (σ : Sym2 V → Bool) (τ : α → α) (c : V → α) :
    Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c y ≠ act τ (σ s(x, y)) (c x)

/-- **Balanced signing by cycle parity.** Every simple cycle contains an even number of
negative edges. In particular isolated components and tree components are balanced.

Source: Zaslavsky, [§1.1, pp. 216–217](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=2), for balance; Harary’s cycle-balance theorem supplies the equivalent vertex-side labeling. -/
@[expose] public def Balanced (G : SimpleGraph V) (σ : Sym2 V → Bool) : Prop :=
  ∀ x (c : G.Walk x x), c.IsCycle → Even (c.edges.countP σ)

private abbrev Match (G : SimpleGraph V) (σ : Sym2 V → Bool) (τ : α → α) :=
  {c : V → α // ∀ ⦃x y⦄, G.Adj x y → c y = act τ (σ s(x, y)) (c x)}

private lemma at_root {G : SimpleGraph V} (con : G.Preconnected) {σ : Sym2 V → Bool}
    {τ : α → α} {f g : Match G σ τ} (r : V) (agree : f.val r = g.val r) : f = g := by
  apply Subtype.ext; funext x
  have step {y : V} (h : Relation.ReflTransGen G.Adj r y) : f.val y = g.val y := by
    induction h with
    | refl => exact agree
    | tail _ e ih => rw [f.prop e, g.prop e, ih]
  exact step ((reachable_iff_reflTransGen ..).mp (con r x))

private def balancedEquiv {G : SimpleGraph V} (con : G.Preconnected) (σ : Sym2 V → Bool)
    (τ : α → α) (inv : Involutive τ) (r : V) (side : V → Bool)
    (label : ∀ ⦃x y⦄, G.Adj x y → σ s(x, y) = (side x ^^ side y)) : Match G σ τ ≃ α where
  toFun f := act τ (side r) (f.val r)
  invFun z := ⟨fun x => act τ (side x) z, by
    intro u v e; rw [label e]
    cases hu : side u <;> cases hv : side v <;> simp [act, hu, hv, inv z]⟩
  left_inv f := at_root con r ((double inv _ ) _)
  right_inv z := (double inv _) z

private lemma in_orbit {G : SimpleGraph V} (con : G.Preconnected) {σ : Sym2 V → Bool} {τ : α → α}
    (inv : Involutive τ) (f : Match G σ τ) (r v : V) :
    f.val v = f.val r ∨ f.val v = τ (f.val r) := by
  have step {y : V} (h : Relation.ReflTransGen G.Adj r y) :
      f.val y = f.val r ∨ f.val y = τ (f.val r) := by
    induction h with
    | refl => exact Or.inl rfl
    | @tail x y _ e ih =>
      rw [f.prop e]; rcases ih with h | h <;> cases σ s(x, y) <;> simp [act, h, inv (f.val r)]
  exact step ((reachable_iff_reflTransGen ..).mp (con r v))

private lemma forced_fixed {G : SimpleGraph V} (con : G.Preconnected) {σ : Sym2 V → Bool}
    {τ : α → α} (inv : Involutive τ) (bad : ¬Balanced G σ) (f : Match G σ τ) (r : V) :
    τ (f.val r) = f.val r := by
  classical
  by_contra diff; apply bad; apply (G.exists_side_iff_forall_isCycle_even σ).mp
  let side (x : V) := decide (f.val x ≠ f.val r)
  refine ⟨side, fun {x y} e => ?_⟩
  have edge := f.prop e
  rcases in_orbit con inv f r x with h | h <;> cases sign : σ s(x, y) <;>
    simp_all [act, side, inv (f.val r)]

private def unbalancedEquiv {G : SimpleGraph V} (con : G.Preconnected) (σ : Sym2 V → Bool)
    (τ : α → α) (inv : Involutive τ) (r : V) (bad : ¬Balanced G σ) :
    Match G σ τ ≃ {z // τ z = z} where
  toFun f := ⟨f.val r, forced_fixed con inv bad f r⟩
  invFun z := ⟨fun _ => z.val, by intro x y _; cases σ s(x, y) <;> simp [act, z.prop]⟩
  left_inv _ := at_root con r rfl
  right_inv _ := rfl

private abbrev localSign {G : SimpleGraph V} (σ : Sym2 V → Bool) (C : G.ConnectedComponent) :=
  fun e : Sym2 C => σ (e.map Subtype.val)

/-- **Balanced component count.** Count the actual connected components on which the
restricted signing has even negative parity on every cycle. Use the spanning graph, so that
each isolate is a balanced component. The natural-number count equals zero if the family
of balanced components is infinite.

Source: Zaslavsky, [Theorem 2.4, p. 222, (2.3)–(2.4)](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8). -/
public noncomputable def balancedCount (G : SimpleGraph V) (σ : Sym2 V → Bool) : ℕ :=
  Nat.card {C : G.ConnectedComponent // Balanced C.toSimpleGraph (fun e => σ (e.map Subtype.val))}

/-- **Unbalanced component count.** Count components containing a cycle of odd negative parity.
For a finite graph, each such component needs a fixed color in an equality term, so none
are available for a fixed-point-free palette. An infinite family has natural-number count zero.

Source: Zaslavsky, [Lemma 1.4 and Lemma 1.5, pp. 218–219](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=5), for the forcing of zero in the ordinary palette. -/
public noncomputable def unbalancedCount (G : SimpleGraph V) (σ : Sym2 V → Bool) : ℕ :=
  Nat.card {C : G.ConnectedComponent // ¬Balanced C.toSimpleGraph (fun e => σ (e.map Subtype.val))}

/-- **Component counts for a balanced signing.** If every cycle has even negative parity,
every connected component is balanced and none is unbalanced. The first natural cardinal is
the usual component count for a finite graph; on an infinite component family it is zero.

Source: Zaslavsky, [§1.1 and Theorem 2.4](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=2),
for the balanced-component exponent and its specialization. -/
public theorem counts_of_balanced (G : SimpleGraph V) (σ : Sym2 V → Bool) (h : Balanced G σ) :
    balancedCount G σ = Nat.card G.ConnectedComponent ∧ unbalancedCount G σ = 0 := by
  classical
  obtain ⟨side, hs⟩ := (G.exists_side_iff_forall_isCycle_even σ).mpr h
  have all (C : G.ConnectedComponent) : Balanced C.toSimpleGraph (fun e => σ (e.map Subtype.val)) :=
    (C.toSimpleGraph.exists_side_iff_forall_isCycle_even _).mp
      ⟨side ∘ Subtype.val, fun {x y} e => hs (show G.Adj x.val y.val from e)⟩
  have _ : IsEmpty {C : G.ConnectedComponent // ¬Balanced C.toSimpleGraph (localSign σ C)} :=
    ⟨fun c => c.prop (all c.val)⟩
  exact ⟨Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_of_isEmpty⟩

private def assemble (G : SimpleGraph V) (σ : Sym2 V → Bool) (τ : α → α) :
    Match G σ τ ≃ (∀ C : G.ConnectedComponent, Match C.toSimpleGraph (localSign σ C) τ) := by
  let restrict (f : Match G σ τ) (C : G.ConnectedComponent) :
      Match C.toSimpleGraph (localSign σ C) τ :=
    ⟨fun x => f.val x.val, fun {x y} e => f.prop (show G.Adj x.val y.val from e)⟩
  let join (t : ∀ C : G.ConnectedComponent, Match C.toSimpleGraph (localSign σ C) τ) (x : V) :=
    (t (G.connectedComponentMk x)).val ⟨x, rfl⟩
  have value (t) (C : G.ConnectedComponent) (x : C) : join t x.val = (t C).val x := by
    rcases x with ⟨x, h⟩; change G.connectedComponentMk x = C at h; subst C; rfl
  refine ⟨restrict, fun t => ⟨join t, ?_⟩, fun _ => rfl, ?_⟩
  · intro x y e; let C := G.connectedComponentMk x; let u : C := ⟨x, rfl⟩
    let v : C := ⟨y, (ConnectedComponent.connectedComponentMk_eq_of_adj e).symm⟩
    exact (value t C v).trans (((t C).prop (show C.toSimpleGraph.Adj u v from e)).trans
      (congrArg (act τ (σ s(x, y))) (value t C u).symm))
  · intro t; funext C; apply Subtype.ext; funext x; exact value t C x

/-- **Counting simultaneous signed equalities.** If every edge is required to be improper,
a balanced connected component permits any root color; an unbalanced one permits exactly a
fixed color. Components contribute independently, with the empty product equal to one.
The formula uses natural cardinalities; an infinite color or assignment type has value zero,
not a finite enumeration of its elements.

Source: Zaslavsky, [Lemmas 1.4–1.5 and proof of Theorem 2.4, pp. 218–219, 223](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=9); arbitrary fixed-color counts are derived here. -/
public theorem equality_count [Finite V] (G : SimpleGraph V) (σ : Sym2 V → Bool)
    (τ : α → α) (inv : Involutive τ) :
    Nat.card {c : V → α // ∀ ⦃x y⦄, G.Adj x y → c y = act τ (σ s(x, y)) (c x)} =
      (Nat.card α) ^ balancedCount G σ * (Nat.card {z // τ z = z}) ^ unbalancedCount G σ := by
  classical
  let _ := Fintype.ofFinite V
  let B (C : G.ConnectedComponent) := Balanced C.toSimpleGraph (localSign σ C)
  have factor (C : G.ConnectedComponent) : Nat.card (Match C.toSimpleGraph (localSign σ C) τ) =
      if B C then Nat.card α else Nat.card {z // τ z = z} := by
    let r : C := ⟨C.out, C.out_eq⟩; have con := C.connected_toSimpleGraph.preconnected
    split_ifs with good
    · obtain ⟨side, hs⟩ := (C.toSimpleGraph.exists_side_iff_forall_isCycle_even _).mpr good
      exact Nat.card_congr (balancedEquiv con _ _ inv r side hs)
    · exact Nat.card_congr (unbalancedEquiv con _ _ inv r good)
  change Nat.card (Match G σ τ) = _
  rw [Nat.card_congr (assemble G σ τ), Nat.card_pi]; simp_rw [factor]
  rw [Finset.prod_ite]; simp [balancedCount, unbalancedCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype, B]


private def hit (σ : Sym2 V → Bool) (τ : α → α) (inv : Involutive τ) (c : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => c y = act τ (σ s(x, y)) (c x), by
    intro x y; apply propext; dsimp only; rw [show s(y, x) = s(x, y) from Sym2.eq_swap]
    exact ⟨fun eq => eq ▸ ((double inv _) _).symm, fun eq => eq ▸ ((double inv _) _).symm⟩⟩

private lemma proper_iff {G : SimpleGraph V} [Fintype G.edgeSet] (σ : Sym2 V → Bool)
    (τ : α → α) (inv : Involutive τ) (c : V → α) :
    Proper G σ τ c ↔ ∀ e ∈ G.edgeFinset, ¬hit σ τ inv c e := by
  constructor
  · intro ok e; induction e using Sym2.ind with
    | _ x y => exact fun mem => ok (mem_edgeFinset.mp mem)
  · intro ok x y adj; exact ok s(x, y) (mem_edgeFinset.mpr adj)

private lemma all_iff {G : SimpleGraph V} [Fintype G.edgeSet] (σ : Sym2 V → Bool) (τ : α → α)
    (inv : Involutive τ) (c : V → α) {A : Finset (Sym2 V)} (sub : A ⊆ G.edgeFinset) :
    (∀ e ∈ A, hit σ τ inv c e) ↔
      ∀ ⦃x y⦄, (fromEdgeSet (A : Set (Sym2 V))).Adj x y → c y = act τ (σ s(x, y)) (c x) := by
  constructor
  · intro ok x y adj; exact ok s(x, y) adj.1
  · intro ok e; induction e using Sym2.ind with
    | _ x y => intro mem; exact ok (show (fromEdgeSet (A : Set (Sym2 V))).Adj x y from
        ⟨mem, (show G.Adj x y from mem_edgeFinset.mp (sub mem)).ne⟩)

/-- **Involution-palette signed chromatic expansion.** On a finite graph with `n` colors
and `f` fixed colors, a spanning edge subset contributes `(-1)^|A| n^b f^u`, where `b,u` are
its balanced and unbalanced component counts. This includes fixed-point-free, all-fixed and
empty palettes; an exponent zero contributes one.

Source: Zaslavsky, [*Signed graph coloring*, Theorem 2.4, equations (2.3)–(2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), for the one-fixed and zero-fixed specializations. The general involution formula is derived here. -/
public theorem expansion [Finite V] [Finite α] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Sym2 V → Bool) (τ : α → α) (inv : Involutive τ) :
    (Nat.card {c : V → α // Proper G σ τ c} : ℤ) = ∑ A ∈ G.edgeFinset.powerset,
      (-1 : ℤ) ^ A.card * (Nat.card α : ℤ) ^ balancedCount (fromEdgeSet (A : Set (Sym2 V))) σ *
        (Nat.card {z // τ z = z} : ℤ) ^ unbalancedCount (fromEdgeSet (A : Set (Sym2 V))) σ := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite α
  let bad (e : Sym2 V) := univ.filter fun c : V → α => hit σ τ inv c e
  have proper : (G.edgeFinset.inf fun e => (bad e)ᶜ).card =
      Nat.card {c : V → α // Proper G σ τ c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c
    simp [Finset.mem_inf, bad, proper_iff (G := G) σ τ inv]
  rw [← proper, inclusion_exclusion_card_inf_compl]; apply sum_congr rfl; intro A mem
  let H := fromEdgeSet (A : Set (Sym2 V))
  have size : (A.inf bad).card = Nat.card (Match H σ τ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c
    simp only [Finset.mem_inf, bad, mem_filter, mem_univ, true_and]
    exact all_iff σ τ inv c (mem_powerset.mp mem)
  rw [size, equality_count H σ τ inv]; push_cast; ring

open Polynomial in
/-- **Signed chromatic polynomial with a fixed-color parameter.** The indeterminate `X`
counts available colors, and the coefficient parameter `y` counts fixed colors on unbalanced
components. For a finite vertex set this is the coloring polynomial. Merely
assuming finitely many edges also allows infinitely many isolates: then the natural-number
component counts do not encode the coloring cardinality. Taking `y = X` in a polynomial
coefficient ring retains both variables formally. The classical signed and zero-free polynomials
take `y = 1` and `y = 0`.

Source: Zaslavsky, [Theorem 2.4, p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8); the two-parameter presentation is derived here. -/
public noncomputable def polynomial {R : Type*} [CommRing R] (G : SimpleGraph V)
    [Fintype G.edgeSet] (σ : Sym2 V → Bool) (y : R) : Polynomial R :=
  ∑ A ∈ G.edgeFinset.powerset,
    C ((-1 : R) ^ A.card * y ^ unbalancedCount (fromEdgeSet (A : Set (Sym2 V))) σ) *
      X ^ balancedCount (fromEdgeSet (A : Set (Sym2 V))) σ

/-- **Evaluation counts all proper signed colorings.** Evaluating the fixed-color parameter
at the number of fixed colors and the polynomial variable at the palette size gives the exact
number of proper colorings, not just a test of existence.

Source: Zaslavsky, [§2.1, pp. 219–220 and Theorem 2.4, p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), for the standard two evaluations; the general statement follows from inclusion–exclusion. -/
public theorem eval_count [Finite V] [Finite α] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Sym2 V → Bool) (τ : α → α) (inv : Involutive τ) :
    (polynomial G σ (Nat.card {z // τ z = z} : ℤ)).eval (Nat.card α : ℤ) =
      Nat.card {c : V → α // Proper G σ τ c} := by
  rw [expansion G σ τ inv]; simp [polynomial, Polynomial.eval_finsetSum, mul_right_comm]

/-- **Standard zero-free palette.** Negate the sign bit of a magnitude from `Fin k`.
This palette has `2k` colors in opposite pairs and has no fixed color.

Source: Zaslavsky, [§1.2–1.3, pp. 218–219](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=4), for the nonzero signed colors. -/
@[expose] public def negatePair {k : ℕ} (z : Fin k × Bool) := (z.1, !z.2)

/-- **Ordinary signed chromatic polynomial evaluation.** Add one fixed color, representing
zero, to the `k` opposite pairs. Evaluate the ordinary signed polynomial at `2k+1`.

Source: Zaslavsky, [§2.1, pp. 219–220 and Theorem 2.4, (2.3), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8). -/
public theorem odd_eval [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Sym2 V → Bool)
    (k : ℕ) : (polynomial G σ (1 : ℤ)).eval (2 * (k : ℤ) + 1) =
      Nat.card {c : V → Option (Fin k × Bool) // Proper G σ (Option.map negatePair) c} := by
  have inv : Involutive (@negatePair k) := by rintro ⟨_, b⟩; cases b <;> rfl
  let τ := Option.map (@negatePair k)
  have fix : Unique {z // τ z = z} :=
    ⟨⟨⟨none, rfl⟩⟩, fun z => by
      obtain ⟨_|⟨i, b⟩, h⟩ := z
      · rfl
      · cases b <;> simp [τ, negatePair] at h⟩
  have n : Nat.card (Option (Fin k × Bool)) = 2 * k + 1 := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  have h := eval_count G σ τ (by rintro (_ | z)
                                 · rfl
                                 · exact congrArg some (inv z))
  have one : Nat.card {z // τ z = z} = 1 := by simp
  rw [one, n] at h; push_cast at h; exact h

/-- **Zero-free signed chromatic polynomial evaluation.** With no fixed color every subset
having an unbalanced component contributes zero. Evaluating the zero-free polynomial at `2k`
counts the proper colorings from the `k` opposite pairs, including the empty palette.

Source: Zaslavsky, [§2.1 and Theorem 2.4, (2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8). -/
public theorem zero_free_eval [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Sym2 V → Bool)
    (k : ℕ) : (polynomial G σ (0 : ℤ)).eval (2 * (k : ℤ)) =
      Nat.card {c : V → Fin k × Bool // Proper G σ negatePair c} := by
  have inv : Involutive (@negatePair k) := by rintro ⟨_, b⟩; cases b <;> rfl
  have : IsEmpty {z : Fin k × Bool // negatePair z = z} := ⟨by
    rintro ⟨⟨i, b⟩, h⟩; cases b <;> simp [negatePair] at h⟩
  have h := eval_count G σ (@negatePair k) inv
  simpa [Nat.card_eq_fintype_card, mul_comm] using h


/-- **Switching a signing at a vertex set.** An edge changes sign exactly when its endpoints
have different switch bits. This uses an unordered edge map even off the ambient edge set.

Source: Zaslavsky, [§1.2, p. 218](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=4). -/
@[expose] public def switchSign (σ : Sym2 V → Bool) (s : V → Bool) (e : Sym2 V) : Bool :=
  σ e ^^ Sym2.lift ⟨fun x y => s x ^^ s y, fun _ _ => Bool.xor_comm ..⟩ e

private lemma switch_mk (σ : Sym2 V → Bool) (s : V → Bool) (x y : V) :
    switchSign σ s s(x, y) = (σ s(x, y) ^^ (s x ^^ s y)) := rfl

private lemma balance_switch (G : SimpleGraph V) (σ : Sym2 V → Bool) (s : V → Bool) :
    Balanced G (switchSign σ s) ↔ Balanced G σ := by
  change (∀ _ _, _) ↔ ∀ _ _, _
  rw [← G.exists_side_iff_forall_isCycle_even, ← G.exists_side_iff_forall_isCycle_even]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨fun x => t x ^^ s x, fun {x y} e => ?_⟩ <;>
    have h := ht e <;> simp only [switch_mk] at * <;> revert h <;>
    cases σ s(x, y) <;> cases s x <;> cases s y <;> cases t x <;> cases t y <;> decide

private lemma switch_improper (τ : α → α) (inv : Involutive τ) (c d : α) (t a b : Bool) :
    act τ b d = act τ (t ^^ (a ^^ b)) (act τ a c) ↔ d = act τ t c := by
  cases t <;> cases a <;> cases b <;> simp [act, inv c, inv.injective.eq_iff,
    show τ d = c ↔ d = τ c from ⟨fun h => (inv d).symm.trans (congrArg τ h), fun h => h ▸ inv c⟩]

/-- **Switching bijection on proper colorings.** Apply the palette involution at exactly the
switched vertices. Properness is preserved edge by edge and applying the same vertexwise
map again recovers the input coloring.

Source: Zaslavsky, [§1.2, p. 218](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=4), for switching colors and preserving the set of improper edges. -/
public def switchingEquiv (G : SimpleGraph V) (σ : Sym2 V → Bool) (s : V → Bool)
    (τ : α → α) (inv : Involutive τ) :
    {c : V → α // Proper G σ τ c} ≃ {c : V → α // Proper G (switchSign σ s) τ c} := by
  let T (c : V → α) (x : V) := act τ (s x) (c x)
  have invol (c) : T (T c) = c := funext fun x => double inv _ _
  have eq (c) : Proper G (switchSign σ s) τ (T c) ↔ Proper G σ τ c := by
    unfold Proper; apply forall_congr'; intro x; apply forall_congr'; intro y
    apply forall_congr'; intro _; exact (switch_improper τ inv ..).not
  exact ⟨fun c => ⟨T c.val, (eq c.val).mpr c.prop⟩, fun c => ⟨T c.val, (eq (T c.val)).mp
    ((invol c.val).symm ▸ c.prop)⟩,
    fun c => Subtype.ext (invol c.val), fun c => Subtype.ext (invol c.val)⟩

private lemma switch_component {G : SimpleGraph V} (σ : Sym2 V → Bool) (s : V → Bool)
    (C : G.ConnectedComponent) : Balanced C.toSimpleGraph (localSign (switchSign σ s) C) ↔
      Balanced C.toSimpleGraph (localSign σ C) := by
  have eq : localSign (switchSign σ s) C = switchSign (localSign σ C) (s ∘ Subtype.val) := by
    funext e; induction e using Sym2.ind with | _ x y => rfl
  rw [eq]; exact balance_switch ..

/-- **Switching invariance of the full polynomial.** The polynomial agrees coefficient by
coefficient for switching-equivalent signings, for every fixed-color parameter. This holds on
each spanning edge subset before the alternating sum is taken.

Source: Zaslavsky, [Theorem 2.4 and discussion, pp. 222–223](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=9); the parameterized version follows from component balance. -/
public theorem polynomial_switch {R : Type*} [CommRing R] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Sym2 V → Bool) (s : V → Bool) (y : R) :
    polynomial G (switchSign σ s) y = polynomial G σ y := by
  unfold polynomial; apply sum_congr rfl; intro A _; let H := fromEdgeSet (A : Set (Sym2 V))
  have b : balancedCount H (switchSign σ s) = balancedCount H σ :=
    Nat.card_congr (Equiv.subtypeEquivRight (switch_component σ s))
  have u : unbalancedCount H (switchSign σ s) = unbalancedCount H σ :=
    Nat.card_congr (Equiv.subtypeEquivRight fun C => (switch_component σ s C).not)
  rw [b, u]

/-- **Zaslavsky's ordinary signed subset polynomial.** With one fixed color, all edge
subsets occur and only the number of balanced components enters the exponent of `X`.

Source: Zaslavsky, [Theorem 2.4, equation (2.3), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8). -/
public theorem ordinary_expansion (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Sym2 V → Bool) :
    polynomial G σ (1 : ℤ) = ∑ A ∈ G.edgeFinset.powerset,
      (-1 : Polynomial ℤ) ^ A.card *
        Polynomial.X ^ balancedCount (fromEdgeSet (A : Set (Sym2 V))) σ := by
  simp [polynomial]

private lemma all_components_iff [Finite V] (G : SimpleGraph V) (σ : Sym2 V → Bool) :
    unbalancedCount G σ = 0 ↔ Balanced G σ := by
  classical
  have eq : unbalancedCount G σ = 0 ↔
      ∀ C : G.ConnectedComponent, Balanced C.toSimpleGraph (localSign σ C) := by
    let _ := Fintype.ofFinite V
    rw [unbalancedCount, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    simp [isEmpty_subtype]
  rw [eq]; constructor
  · intro all; apply (G.exists_side_iff_forall_isCycle_even σ).mp
    have ex (C : G.ConnectedComponent) := (C.toSimpleGraph.exists_side_iff_forall_isCycle_even
      (localSign σ C)).mpr (all C)
    choose t ht using ex
    let side (x : V) := t (G.connectedComponentMk x) ⟨x, rfl⟩
    have atC (C : G.ConnectedComponent) (x : C) : side x.val = t C x := by
      rcases x with ⟨x, m⟩; change G.connectedComponentMk x = C at m; subst C; rfl
    refine ⟨side, fun {x y} e => ?_⟩
    let C := G.connectedComponentMk x; let u : C := ⟨x, rfl⟩
    let v : C := ⟨y, (ConnectedComponent.connectedComponentMk_eq_of_adj e).symm⟩
    exact (ht C (show C.toSimpleGraph.Adj u v from e)).trans (by rw [atC C u, atC C v])
  · intro all C; obtain ⟨side, h⟩ := (G.exists_side_iff_forall_isCycle_even σ).mpr all
    apply (C.toSimpleGraph.exists_side_iff_forall_isCycle_even _).mp
    exact ⟨side ∘ Subtype.val, fun {u v} e => h (show G.Adj u.val v.val from e)⟩

open scoped Classical in
/-- **Zaslavsky's zero-free subset polynomial.** Only balanced edge subsets remain when the
palette has no fixed color. Balance tests the selected spanning subgraph rather than requiring
the original signed graph itself to be balanced.

Source: Zaslavsky, [Theorem 2.4, equation (2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8). -/
public theorem zero_free_expansion [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Sym2 V → Bool) :
    polynomial G σ (0 : ℤ) = ∑ A ∈ G.edgeFinset.powerset.filter (fun A : Finset (Sym2 V) =>
      Balanced (fromEdgeSet (A : Set (Sym2 V))) σ),
      (-1 : Polynomial ℤ) ^ A.card *
        Polynomial.X ^ balancedCount (fromEdgeSet (A : Set (Sym2 V))) σ := by
  classical
  rw [polynomial, sum_filter]; apply sum_congr rfl; intro A _
  let H := fromEdgeSet (A : Set (Sym2 V))
  by_cases none : unbalancedCount H σ = 0
  · simp [H, (all_components_iff H σ).mp none, none] at *
  · have bad := mt (all_components_iff H σ).mpr none
    simp [H, bad, zero_pow none]


/-- **Finite balance test by vertex signs.** Search for a vertex bit assignment inducing
the prescribed signs on the edges. By Harary's theorem this is equivalent to even negative
parity on every cycle. The test does not use any colors.

Source: Zaslavsky, [§1.1, pp. 216–217](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=2), for balance and switching; the finite test uses the cycle-balance characterization. -/
@[expose] public def balanceCheck [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Sym2 V → Bool) : Bool := decide (∃ side : V → Bool,
      ∀ x y, G.Adj x y → σ s(x, y) = (side x ^^ side y))

/-- **Correctness of signed balance testing.** Even when the graph is disconnected, the
vertex-bit test accepts exactly the signings with no negatively signed cycle.

Source: Zaslavsky, [§1.1, pp. 216–217](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=2), and the cycle-balance characterization `exists_side_iff_forall_isCycle_even`. -/
public theorem balanceCheck_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Sym2 V → Bool) : balanceCheck G σ = true ↔ Balanced G σ := by
  simp only [balanceCheck, decide_eq_true_eq]; exact G.exists_side_iff_forall_isCycle_even σ

/-- **Computing balanced and unbalanced spanning component counts.** For each true connected
component, test the induced graph with its restricted signs. The two counts include isolated
vertices. The computation is a finite reference evaluator, not an efficiency claim.

Source: Zaslavsky, [Theorem 2.4, p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8); these counts implement the component exponents. -/
@[expose] public def stats [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) : ℕ × ℕ :=
  let good (C : G.ConnectedComponent) :=
    let _ : Fintype C := Fintype.ofFinset (univ.filter (fun v => v ∈ C.supp))
      (fun _ => by simp only [mem_filter, mem_univ, true_and]; rfl)
    let _ : DecidableRel C.toSimpleGraph.Adj :=
      fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
    balanceCheck C.toSimpleGraph (fun e => σ (e.map Subtype.val))
  ((univ.filter fun C => good C = true).card, (univ.filter fun C => good C = false).card)

/-- **Correct exponents from the component evaluator.** The computed pair agrees exactly
with the two intrinsic cardinalities in the signed subset expansion.

Source: Zaslavsky, [Theorem 2.4, p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), for the component count in the odd and zero-free polynomials. -/
public theorem stats_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) : stats G σ = (balancedCount G σ, unbalancedCount G σ) := by
  classical
  simp only [stats, balancedCount, unbalancedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1 <;> congr 1 <;> ext C <;> simp [balanceCheck_spec, ← Bool.not_eq_true]

/-- **Executable signed subset sum.** Evaluate at any two integer arguments, even when they
do not correspond to a palette. This enumerates spanning edge subsets rather than vertex
colorings. The first argument counts colors and the second counts fixed colors.

Source: Zaslavsky, [Theorem 2.4, equations (2.3)–(2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), with the general fixed-color parameter derived here. -/
@[expose] public def subsetEval [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) (x y : ℤ) : ℤ := ∑ A ∈ G.edgeFinset.powerset,
      let h := stats (fromEdgeSet (A : Set (Sym2 V))) σ
      (-1 : ℤ) ^ A.card * x ^ h.1 * y ^ h.2

/-- **Agreement of subset evaluation and formal polynomial evaluation.** Equality holds for
all integer arguments, not only for the odd or even color counts with combinatorial meaning.

Source: Zaslavsky, [§2.4, pp. 222–223](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), for the algebraic expansions. -/
public theorem subsetEval_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) (x y : ℤ) : subsetEval G σ x y = (polynomial G σ y).eval x := by
  simp [subsetEval, stats_spec, polynomial, Polynomial.eval_finsetSum, mul_right_comm]

/-- **Direct enumeration of proper signed colorings.** Check every palette assignment on
all actual edges. This is also useful for validating the subset method independently.

Source: Zaslavsky, [§1.3, p. 219](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=5), for proper signed coloring; this evaluator allows any finite palette involution. -/
@[expose] public def count [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Sym2 V → Bool) (τ : α → α) : ℕ :=
  (univ.filter (fun c : V → α => ∀ x y, G.Adj x y → c y ≠ act τ (σ s(x, y)) (c x))).card

/-- **Correctness of direct signed-coloring enumeration.** The filter counts the subtype
of proper assignments once each. It also works for the empty vertex or color type.

Source: Zaslavsky, [§2.1, pp. 219–220](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=5), for the coloring count interpretation. -/
public theorem count_spec [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Sym2 V → Bool) (τ : α → α) :
    count G σ τ = Nat.card {c : V → α // Proper G σ τ c} := by
  classical
  rw [Nat.card_eq_fintype_card]; symm; apply Fintype.card_of_subtype
  intro c; simp [Proper]


private abbrev Colors (G : SimpleGraph V) (σ : Sym2 V → Bool) (τ : α → α) :=
  {c : V → α // Proper G σ τ c}

private def zeroSet [Fintype V] (c : V → Option α) : Finset V := univ.filter (fun x => (c x).isNone)

private lemma zero_mem [Fintype V] (c : V → Option α) (x : V) : x ∈ zeroSet c ↔ c x = none := by
  simp [zeroSet]

private lemma act_some (τ : α → α) (s : Bool) (z : α) :
    some (act τ s z) = act (Option.map τ) s (some z) := by cases s <;> rfl
private lemma act_none (τ : α → α) (s : Bool) : act (Option.map τ) s none = none := by
  cases s <;> rfl
private lemma zero_indep [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → Bool) (τ : α → α)
    (f : Colors G σ (Option.map τ)) : G.IsIndepSet (zeroSet f.val : Set V) := by
  intro u hu v hv _ edge; have no := f.prop edge
  exact no (by rw [(zero_mem ..).mp hu, (zero_mem ..).mp hv, act_none])

private abbrev Rest (G : SimpleGraph V) (S : Finset V) (σ : Sym2 V → Bool) (τ : α → α) :=
  Colors (G.induce (S : Set V)ᶜ) (fun e => σ (e.map Subtype.val)) τ

private noncomputable def zeroFiber [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (ind : G.IsIndepSet (S : Set V)) (σ : Sym2 V → Bool) (τ : α → α) :
    {f : Colors G σ (Option.map τ) // zeroSet f.val = S} ≃ Rest G S σ τ := by
  classical
  let extract (f : {f : Colors G σ (Option.map τ) // zeroSet f.val = S}) (v : ↥((S : Set V)ᶜ)) :=
    (f.val.val v.val).get (Option.isSome_iff_ne_none.mpr fun eq => v.prop
      ((congrArg (fun A : Finset V => v.val ∈ A) f.prop).mp ((zero_mem ..).mpr eq)))
  have atV (f) (v : ↥((S : Set V)ᶜ)) : some (extract f v) = f.val.val v.val := Option.some_get _
  let put (g : Rest G S σ τ) (x : V) : Option α := if hx : x ∈ S then none else some (g.val ⟨x, hx⟩)
  have off (g) (x : ↥((S : Set V)ᶜ)) : put g x.val = some (g.val x) := dite_eq_right x.prop
  have valid (g) : Proper G σ (Option.map τ) (put g) := by
    intro x y e; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact (ind hx hy e.ne e).elim
    · simp [put, hx, hy, act_none]
    · simp [put, hx, hy, ← act_some]
    · let u : ↥((S : Set V)ᶜ) := ⟨x, hx⟩; let v : ↥((S : Set V)ᶜ) := ⟨y, hy⟩
      have no := g.prop (show (G.induce (S : Set V)ᶜ).Adj u v from e)
      rw [off g u, off g v, ← act_some]; exact fun eq => no (Option.some.inj eq)
  have zeros (g) : zeroSet (put g) = S := by
    ext x; rw [zero_mem]; by_cases m : x ∈ S <;> simp [put, m]
  refine ⟨fun f => ⟨extract f, ?_⟩, fun g => ⟨⟨put g, valid g⟩, zeros g⟩, ?_, ?_⟩
  · intro u v e eq; have same := congrArg some eq
    have adj : G.Adj u.val v.val := e
    change some (extract f v) = some (act τ (σ s(u.val, v.val)) (extract f u)) at same
    rw [act_some, atV, atV] at same; exact f.val.prop adj same
  · intro f; apply Subtype.ext; apply Subtype.ext; funext x
    by_cases mem : x ∈ S
    · have zero := (zero_mem f.val.val x).mp ((congrArg (fun A : Finset V => x ∈ A) f.prop).mpr mem)
      simp [put, mem, zero]
    · exact (off _ (⟨x, mem⟩ : ↥((S : Set V)ᶜ))).trans (atV f ⟨x, mem⟩)
  · intro g; apply Subtype.ext; funext x; apply Option.some.inj
    exact (atV _ x).trans (off g x)

open scoped Classical in
/-- **Expansion by the independent zero-color class.** With a new fixed color adjoined, its
vertex set must be independent. Summing the remaining coloring counts over independent sets
recovers the whole count. For the standard opposite-pair palette these summands are exactly
the zero-free coloring counts of induced complements.

Source: Zaslavsky, [*Chromatic invariants of signed graphs*, Theorem 1.1, equation (1.1) and proof, pp. 290–291](https://people.math.binghamton.edu/zaslav/Tpapers/cisg.dm-online.pdf#page=4), for the standard palette. Here the distinguished color is split off for any remaining involution. -/
public theorem zero_class_sum [Fintype V] [Finite α] (G : SimpleGraph V) (σ : Sym2 V → Bool)
    (τ : α → α) : Nat.card {c : V → Option α // Proper G σ (Option.map τ) c} =
      ∑ S ∈ (univ : Finset (Finset V)).filter (fun S : Finset V => G.IsIndepSet (S : Set V)),
        Nat.card {c : ↥((S : Set V)ᶜ) → α // Proper (G.induce (S : Set V)ᶜ)
          (fun e => σ (e.map Subtype.val)) τ c} := by
  classical
  let f (c : Colors G σ (Option.map τ)) := zeroSet c.val
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma, sum_filter]
  apply sum_congr rfl; intro S _; split_ifs with h
  · exact Nat.card_congr (zeroFiber G S h σ τ)
  · have : IsEmpty {c // f c = S} := ⟨fun c => h (show G.IsIndepSet (S : Set V) from
      c.prop ▸ zero_indep G σ τ c.val)⟩
    simp


open scoped Classical in
/-- **Expanding the signed polynomial by the independent zero class.** Sum the zero-free
polynomials of the induced complements of independent vertex sets, evaluated formally at
`X - 1`. This is an identity of integer polynomials, not just a count for a specified palette.

Source: Zaslavsky, [*Chromatic invariants of signed graphs*, Theorem 1.1, (1.1), pp. 290–291](https://people.math.binghamton.edu/zaslav/Tpapers/cisg.dm-online.pdf#page=4),
specialized to finite simple graphs. -/
public theorem zero_class_polynomial [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Sym2 V → Bool) : polynomial G σ (1 : ℤ) =
      ∑ S ∈ (univ : Finset (Finset V)).filter (fun S : Finset V => G.IsIndepSet (S : Set V)),
        (polynomial (G.induce (S : Set V)ᶜ) (fun e => σ (e.map Subtype.val)) (0 : ℤ)).comp
          (Polynomial.X - 1) := by
  classical
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Injective (fun k : ℕ => 2 * (k : ℤ) + 1) := by
    intro a b eq; change 2 * (a : ℤ) + 1 = 2 * (b : ℤ) + 1 at eq; omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro t ⟨k, rfl⟩
  change (polynomial G σ (1 : ℤ)).eval (2 * (k : ℤ) + 1) = _
  rw [odd_eval, zero_class_sum G σ (@negatePair k), Polynomial.eval_finsetSum, Nat.cast_sum]
  apply sum_congr rfl; intro S _
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    add_sub_cancel_right, zero_free_eval]

open Polynomial in
/-- **Bivariate signed chromatic coefficients.** The coefficient indexed by balanced and
unbalanced component counts `(i,j)` is the alternating sum of the spanning subsets with that
pair of counts. The outer polynomial variable counts colors; the inner variable counts fixed
colors. This records the full expansion before either classical specialization.

Source: Zaslavsky, [Theorem 2.4, equations (2.3)–(2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8); the bivariate coefficient formula is derived here. -/
public theorem coefficient (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Sym2 V → Bool) (i j : ℕ) :
    ((polynomial G σ (X : Polynomial ℤ)).coeff i).coeff j = ∑ A ∈ G.edgeFinset.powerset,
      if balancedCount (fromEdgeSet (A : Set (Sym2 V))) σ = i ∧
        unbalancedCount (fromEdgeSet (A : Set (Sym2 V))) σ = j then (-1 : ℤ) ^ A.card else 0 := by
  classical
  rw [polynomial, finsetSum_coeff, finsetSum_coeff]; apply sum_congr rfl; intro A _
  let H := fromEdgeSet (A : Set (Sym2 V))
  have sign : (-1 : Polynomial ℤ) ^ A.card = C ((-1 : ℤ) ^ A.card) := by simp
  let b := balancedCount H σ; let u := unbalancedCount H σ
  change ((C ((-1 : Polynomial ℤ) ^ A.card * X ^ u) * X ^ b).coeff i).coeff j =
    if b = i ∧ u = j then _ else _
  rw [coeff_C_mul_X_pow]
  by_cases eq : i = b
  · rw [ite_eq_left eq, sign, coeff_C_mul_X_pow]; simp [eq, eq_comm (a := j)]
  · rw [ite_eq_right eq, coeff_zero]; simp [Ne.symm eq]



/-- **All-positive signing recovers ordinary vertex coloring.** No involution is applied
along a positive edge, so the proper signed assignments are in bijection with Mathlib's
ordinary colorings with the same palette, including unused colors.

Source: Zaslavsky, [§2.1, balanced and ordinary graphs, p. 220](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=6). -/
public def positiveEquiv (G : SimpleGraph V) (τ : α → α) :
    {c : V → α // Proper G (fun _ => false) τ c} ≃ G.Coloring α where
  toFun c := SimpleGraph.Coloring.mk c.val fun {_ _} e => Ne.symm (c.prop e)
  invFun c := ⟨c, fun {_ _} e => Ne.symm (c.valid e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Executable bivariate coefficient.** Sum the signs of the spanning edge subsets giving
exactly `i` balanced and `j` unbalanced components. This extracts coefficients without
interpolating from color counts or enumerating palettes.

Source: Zaslavsky, [Theorem 2.4, (2.3)–(2.4), p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8); the bivariate refinement is derived here. -/
@[expose] public def coeffEval [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) (i j : ℕ) : ℤ := ∑ A ∈ G.edgeFinset.powerset,
      if stats (fromEdgeSet (A : Set (Sym2 V))) σ = (i, j) then (-1 : ℤ) ^ A.card else 0

/-- **Correctness of coefficient extraction.** The direct signed edge-subset enumeration
gives the actual integer coefficient of the formal polynomial in the two palette parameters.

Source: Zaslavsky, [Theorem 2.4, p. 222](https://people.math.binghamton.edu/zaslav/Tpapers/sgc.dm-online.pdf#page=8), for the standard subset expansions; this is their fixed-color refinement. -/
public theorem coeffEval_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → Bool) (i j : ℕ) : coeffEval G σ i j =
      ((polynomial G σ (Polynomial.X : Polynomial ℤ)).coeff i).coeff j := by
  simp only [coefficient, coeffEval, stats_spec, Prod.mk.injEq]

end SimpleGraph.SignedChromatic
