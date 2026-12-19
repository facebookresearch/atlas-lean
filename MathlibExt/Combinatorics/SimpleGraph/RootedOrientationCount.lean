/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Ring

/-!
# Rooted acyclic orientations and the chromatic polynomial

Prove the Greene–Zaslavsky linear-coefficient theorem by removing a sink. During the
induction a set records the allowed sinks; on the coloring side the same set consists of
vertices forbidden to use one distinguished color. `exists_representative` gives a
genuine integer polynomial counting proper colorings. `signed_coeff` and `fixed_sink`
identify its linear coefficient; `coefficient_by_enumeration` verifies a finite counter
that counts orientations rather than topological orders.
-/
namespace SimpleGraph.RootedOrientation
open Finset Polynomial
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- **A sink of an orientation.** A sink has no outgoing arc; an isolated vertex is a sink.

Source: Greene and Zaslavsky, [§7, pp. 112–114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); reversing all arcs interchanges sources and sinks. -/
@[expose] public def Sink (D : Digraph V) (x : V) := ∀ y, ¬D.Adj x y

/-- **Acyclic orientations with allowed sinks.** Every sink must lie in the prescribed
set, but its members need not all be sinks. The direction of every original edge is chosen
exactly once and the resulting digraph has no positive-length directed cycle.

Source: Greene and Zaslavsky, [§7, Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), for the single prescribed pole; the allowed-set formulation is derived here. -/
@[expose] public def Allowed (B : Finset V) (D : Digraph V) : Prop :=
  G.IsOrientation D.Adj ∧ D.IsAcyclic ∧ ∀ x, Sink D x → x ∈ B

private abbrev Off (v : V) := {x : V // x ≠ v}
private abbrev cut (v : V) := G.induce {x | x ≠ v}
private def boundary [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) : Finset (Off b) :=
  univ.filter fun x => x.val ∈ B ∨ G.Adj x.val b
private def dropD (b : V) (D : Digraph V) : Digraph (Off b) := ⟨fun x y => D.Adj x.val y.val⟩
private def liftD [DecidableEq V] (b : V) (E : Digraph (Off b)) : Digraph V :=
  ⟨fun x y => if h : x = b then False else if k : y = b then G.Adj x b else E.Adj ⟨x, h⟩ ⟨y, k⟩⟩

private lemma exists_sink [Finite V] {D : Digraph V} (acyc : D.IsAcyclic) : V → ∃ y, Sink D y := by
  classical
  intro x; let _ : Nonempty V := ⟨x⟩; let _ := Fintype.ofFinite V
  obtain ⟨y, m⟩ := acyc.leaves_nonempty; exact ⟨y, Digraph.mem_leaves.mp m⟩

private lemma drop_good [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {b : V} {B : Finset V}
    {D : Digraph V} (good : Allowed G (insert b B) D) :
    Allowed (cut G b) (boundary G b B) (dropD b D) := by
  obtain ⟨ori, acyc, allowed⟩ := good
  refine ⟨⟨fun _ _ a => ori.1 _ _ a, fun x y a => ori.2 x.val y.val a⟩, ?_, ?_⟩
  · intro x cycle; exact acyc x.val (cycle.lift Subtype.val (fun a b h => h))
  · intro x ss; simp only [boundary, mem_filter, mem_univ, true_and]; by_cases e : G.Adj x.val b
    · exact Or.inr e
    · have sx : Sink D x.val := by
        intro y a; by_cases eq : y = b
        · exact e (by simpa only [eq] using ori.1 _ _ a)
        · exact ss ⟨y, eq⟩ a
      exact Or.inl ((mem_insert.mp (allowed _ sx)).resolve_left x.prop)

private lemma lift_good [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {b : V} {B : Finset V}
    {E : Digraph (Off b)} (good : Allowed (cut G b) (boundary G b B) E) :
    Allowed G (insert b B) (liftD G b E) := by
  obtain ⟨ori, acyc, allowed⟩ := good
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; by_cases eq : x = b
    · simp [liftD, eq] at a
    · by_cases ey : y = b
      · subst y; simpa [liftD, eq] using a
      · exact ori.1 ⟨x, eq⟩ ⟨y, ey⟩ (by simpa [liftD, eq, ey] using a)
  · intro x y e; by_cases eq : x = b
    · subst x; exact Or.inr ⟨by simpa [liftD, e.ne.symm] using e.symm, by simp [liftD]⟩
    by_cases ey : y = b
    · subst y; exact Or.inl ⟨by simpa [liftD, e.ne] using e, by simp [liftD]⟩
    simpa [liftD, eq, ey] using ori.2 ⟨x, eq⟩ ⟨y, ey⟩ e
  · have ac : E.IsAcyclic := acyc
    obtain ⟨q, top⟩ := ac.exists_isTopologicalOrder
    let f (x : V) : ℕ := if h : x = b then Fintype.card (Off b) else (q ⟨x, h⟩).val
    have inc {x y} (arc : (liftD G b E).Adj x y) : f x < f y := by
      by_cases eq : x = b; · simp [liftD, eq] at arc
      by_cases ey : y = b
      · simpa only [f, dite_eq_right eq, dite_eq_left ey] using (q ⟨x, eq⟩).isLt
      have step : (q ⟨x, eq⟩).val < (q ⟨y, ey⟩).val := top (by simpa [liftD, eq, ey] using arc)
      simpa [f, eq, ey] using step
    have strict {x y} (h : Relation.TransGen (liftD G b E).Adj x y) : f x < f y := by
      induction h with | single a => exact inc a | tail _ a ih => exact ih.trans (inc a)
    exact fun x c => lt_irrefl _ (strict c)
  · intro x sk; by_cases eq : x = b; · simp [eq]
    have sx : Sink E ⟨x, eq⟩ := fun y e => sk y.val (by simpa [liftD, eq, y.prop] using e)
    have m := (mem_filter.mp (allowed _ sx)).2
    exact mem_insert_of_mem (m.resolve_right (fun e => sk b (by simpa [liftD, eq] using e)))

private noncomputable def orientEquiv [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) :
    {D // Allowed G (insert b B) D ∧ Sink D b} ≃ {E // Allowed (cut G b) (boundary G b B) E} where
  toFun D := ⟨dropD b D.val, drop_good G D.prop.1⟩
  invFun E := ⟨liftD G b E.val, lift_good G E.prop, fun y => by simp [liftD]⟩
  right_inv E := by
    apply Subtype.ext; ext x y
    have hx : x.val ≠ b := x.prop; have hy : y.val ≠ b := y.prop
    simp [dropD, liftD, hx, hy]
  left_inv D := by
    apply Subtype.ext; ext x y; by_cases eq : x = b
    · subst x; simp [liftD, D.prop.2 y]
    by_cases ey : y = b
    · subst y; simp only [liftD, dite_eq_right eq]; constructor
      · intro e; rcases D.prop.1.1.2 x b e with ⟨yes, _⟩ | ⟨back, _⟩; · exact yes
        exact (D.prop.2 x back).elim
      · exact D.prop.1.1.1 _ _
    · simp [liftD, eq, ey, dropD]

private theorem partition_count {A : Type*} [Finite A] (p q : A → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬q x} := by
  classical
  let split := (Equiv.sumCompl (fun x : {x // p x} => q x.val)).symm.trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter p q).sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => ¬q x)))
  exact (Nat.card_congr split).trans Nat.card_sum

/-- **Counting acyclic orientations subject to a sink constraint.** For a finite graph this counts
distinct orientations, not their topological orders. A singleton gives the rooted count of
a nonempty finite graph; no connectivity assumption is built into the definition.

Source: Greene and Zaslavsky, [§7, Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), in the reversed orientation convention. -/
public noncomputable def allowedCount (B : Finset V) := Nat.card {D // Allowed G B D}

private lemma allowed_split [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) (out : b ∉ B) :
    allowedCount G (insert b B) = allowedCount (cut G b) (boundary G b B) + allowedCount G B := by
  rw [allowedCount, partition_count _ (fun D => Sink D b), Nat.card_congr (orientEquiv G b B)]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro D; constructor
  · rintro ⟨⟨ori, ac, h⟩, notSink⟩; refine ⟨ori, ac, fun x m => ?_⟩
    exact (mem_insert.mp (h x m)).resolve_left (fun eq => notSink (eq ▸ m))
  · rintro ⟨ori, ac, h⟩
    exact ⟨⟨ori, ac, fun x m => mem_insert_of_mem (h x m)⟩, fun m => out (h b m)⟩

private lemma allowed_empty [Finite V] (b : V) : allowedCount G ∅ = 0 := by
  have : IsEmpty {D // Allowed G ∅ D} := ⟨by
    rintro ⟨D, _, ac, h⟩; obtain ⟨x, sink⟩ := exists_sink ac b
    exact Finset.notMem_empty x (h x sink)⟩
  simp [allowedCount]

private def avoid {k : ℕ} (B : Finset V) (c : G.Coloring (Fin (k + 1))) := ∀ x ∈ B, c x ≠ 0
private noncomputable def colors (B : Finset V) (k : ℕ) := Nat.card {c // @avoid V G k B c}

private def restrictColor {K : Type*} (b : V) (c : G.Coloring K) : (cut G b).Coloring K :=
  .mk (fun x => c x.val) (fun h => c.valid h)
private def extendColor [DecidableEq V] {K : Type*} (b : V) (z : K) (c : (cut G b).Coloring K)
    (valid : ∀ x : Off b, G.Adj x.val b → c x ≠ z) : G.Coloring K :=
  .mk (fun x => if h : x = b then z else c ⟨x, h⟩) (by
    intro x y e; by_cases eq : x = b
    · subst x; simpa [e.ne.symm] using (valid ⟨y, e.ne.symm⟩ e.symm).symm
    by_cases ey : y = b
    · subst y; simpa [eq] using valid ⟨x, eq⟩ e
    have edge : (cut G b).Adj ⟨x, eq⟩ ⟨y, ey⟩ := e
    simpa only [dite_eq_right eq, dite_eq_right ey] using c.valid edge)

private def colorEquiv [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) (out : b ∉ B) (k : ℕ) :
    {c : G.Coloring (Fin (k + 1)) // avoid G B c ∧ c b = 0} ≃
      {d // @avoid _ (cut G b) k (boundary G b B) d} where
  toFun c := ⟨restrictColor G b c.val, by
    intro x m; rcases (mem_filter.mp m).2 with old | adj
    · exact c.prop.1 x.val old
    · exact fun zero => c.val.valid adj (zero.trans c.prop.2.symm)⟩
  invFun d := by
    let val := extendColor G b 0 d.val (fun x e => d.prop x (mem_filter.mpr ⟨mem_univ _, Or.inr e⟩))
    refine ⟨val, ?_, by simp [val, extendColor, Coloring.mk]⟩
    intro x m; have ne : x ≠ b := fun eq => out (eq ▸ m)
    simpa [val, extendColor, Coloring.mk, ne] using
      d.prop ⟨x, ne⟩ (mem_filter.mpr ⟨mem_univ _, Or.inl m⟩)
  left_inv c := by
    apply Subtype.ext; ext x; by_cases eq : x = b <;>
      simp [extendColor, restrictColor, Coloring.mk, eq, c.prop.2]
  right_inv d := by
    apply Subtype.ext; ext x; have ne : x.val ≠ b := x.prop
    simp [extendColor, restrictColor, Coloring.mk, ne]

private lemma color_split [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) (out : b ∉ B) (k : ℕ) :
    colors G B k = colors (cut G b) (boundary G b B) k + colors G (insert b B) k := by
  rw [colors, partition_count _ (fun c => c b = 0), Nat.card_congr (colorEquiv G b B out k)]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro c
  simp [avoid]; tauto

private def paletteEquiv {K : Type*} [DecidableEq K] (b : V) (z : K) :
    G.Coloring K ≃ K × {c : G.Coloring K // c b = z} where
  toFun c := ⟨c b, G.recolorOfEquiv (Equiv.swap z (c b)) c, Equiv.swap_apply_right ..⟩
  invFun p := G.recolorOfEquiv (Equiv.swap z p.1) p.2.val
  left_inv c := by ext x; exact Equiv.swap_apply_self ..
  right_inv := by
    rintro ⟨x, c, h⟩; have e : (G.recolorOfEquiv (Equiv.swap z x) c) b = x := by
      change Equiv.swap z x (c b) = x; rw [h, Equiv.swap_apply_left]
    apply Prod.ext e; apply Subtype.ext; ext y
    change Equiv.swap z ((G.recolorOfEquiv (Equiv.swap z x) c) b) (Equiv.swap z x (c y)) = c y
    rw [e, Equiv.swap_apply_self]

private lemma unrestricted (k : ℕ) : colors G ∅ k = Nat.card (G.Coloring (Fin (k + 1))) := by
  apply Nat.card_congr
  refine ⟨Subtype.val, fun c => ⟨c, fun x h => (notMem_empty x h).elim⟩, fun _ => rfl, fun _ => rfl⟩
private lemma color_factor [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (b : V) (k : ℕ) :
    colors G ∅ k = (k + 1) * colors (cut G b) (boundary G b ∅) k := by
  rw [unrestricted, Nat.card_congr (paletteEquiv G b (0 : Fin (k + 1))),
    Nat.card_prod, Nat.card_fin]
  congr 1
  unfold colors; rw [← Nat.card_congr (colorEquiv G b ∅ (notMem_empty _) k)]; apply Nat.card_congr
  apply Equiv.subtypeEquivRight; simp [avoid]

private lemma off_card [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (Off v) + 1 = Fintype.card V := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have eq : Fintype.card (Off v) = Fintype.card V - 1 := by
    change Fintype.card {x // ¬x = v} = _; rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

private lemma empty_counts [IsEmpty V] (B : Finset V) (k : ℕ) :
    colors G B k = 1 ∧ allowedCount G B = 1 := by
  constructor
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext (by ext x; exact isEmptyElim x)⟩, ?_⟩
    exact ⟨⟨Coloring.mk isEmptyElim (fun {x} => isEmptyElim x), fun x => isEmptyElim x⟩⟩
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext (by ext x; exact isEmptyElim x)⟩, ?_⟩
    exact ⟨⟨⊥, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩

private def Fits [Fintype V] (B : Finset V) (P : ℤ[X]) :=
  (∀ k : ℕ, P.eval ((k : ℤ) + 1) = colors G B k)
    ∧ P.coeff 0 = (-1 : ℤ) ^ Fintype.card V * allowedCount G B

-- The two recurrences use the same smaller graph. On the color side its count is
-- subtracted; on the orientation side it is added. Removing one vertex reverses sign.
private theorem exists_fits (n : ℕ) : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → ∀ B : Finset W, ∃ P, Fits H B P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H size B; classical
    have smaller (b : W) (A : Finset (Off b)) : ∃ P, Fits (cut H b) A P := by
      have less := off_card b
      exact ih _ (by omega : Fintype.card (Off b) < n) (Off b) (cut H b) rfl A
    induction B using Finset.induction_on with
    | empty =>
      cases isEmpty_or_nonempty W with
      | inl h =>
        have := h
        exact ⟨1, fun k => by simp [(empty_counts H ∅ k).1], by simp [(empty_counts H ∅ 0).2]⟩
      | inr h =>
        obtain ⟨b⟩ := h; obtain ⟨P, eval, _⟩ := smaller b (boundary H b ∅)
        refine ⟨X * P, fun k => ?_, ?_⟩
        · rw [color_factor H b k, eval_mul, eval_X, eval]; push_cast; rfl
        · simp [allowed_empty H b]
    | insert b B out old =>
      obtain ⟨P, ep, cp⟩ := old; obtain ⟨Q, eq, cq⟩ := smaller b (boundary H b B)
      refine ⟨P - Q, fun k => ?_, ?_⟩
      · rw [eval_sub, ep, eq, color_split H b B out k]; push_cast; ring
      · have cards : Fintype.card ({x | x ≠ b} : Set W) = Fintype.card (Off b) :=
        Fintype.card_congr (Equiv.refl _)
        rw [cards] at cq
        rw [coeff_sub, cp, cq, allowed_split H b B out, Nat.cast_add, ← off_card b, pow_succ]; ring

/-- **Color-count specification of the chromatic polynomial.** For a finite simple graph,
the value at each natural number $k$ counts proper colorings with $k$ labelled colors;
not all colors need be used. The zero-color palette admits one coloring of the empty graph
and none of a nonempty graph. This specification does not choose a construction of the polynomial.

Source: Greene and Zaslavsky, [§7, p. 112](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=17), for the chromatic polynomial. -/
@[expose] public def Represents (P : ℤ[X]) : Prop :=
  ∀ k : ℕ, P.eval (k : ℤ) = Nat.card (G.Coloring (Fin k))

/-- **Uniqueness from coloring counts.** An integer polynomial representing these counts
is unique, since two such polynomials agree on all nonnegative integers.

Source: Greene and Zaslavsky, [§7, p. 112](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=17); uniqueness here uses polynomial extensionality. -/
public theorem unique {P Q : ℤ[X]} (h : Represents G P) (k : Represents G Q) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
  rintro _ ⟨n, rfl⟩; exact (h n).trans (k n).symm

private lemma anchored [Fintype V] (r : V) :
    ∃ P : ℤ[X], Represents G P
      ∧ P.coeff 1 = (-1 : ℤ) ^ (Fintype.card V - 1) * allowedCount G {r} := by
  classical
  let B := boundary G r ∅
  obtain ⟨P, eval, coeff⟩ := exists_fits (Fintype.card (Off r)) (Off r) (cut G r) rfl B
  refine ⟨X * P, ?_, ?_⟩
  · intro k; cases k with
    | zero =>
      have : IsEmpty (G.Coloring (Fin 0)) := ⟨fun c => Fin.elim0 (c r)⟩; simp
    | succ k =>
      rw [← unrestricted G k, color_factor G r k, eval_mul, eval_X, Nat.cast_succ, eval,
        Nat.cast_mul, Nat.cast_succ]
  · rw [coeff_X_mul, coeff]
    have count := allowed_split G r ∅ (notMem_empty _); rw [allowed_empty G r, add_zero] at count
    have num := off_card r; rw [show Fintype.card V - 1 = Fintype.card (Off r) by omega]; congr 1
    exact_mod_cast (by simpa [B] using count.symm :
      allowedCount (cut G r) B = allowedCount G {r})

/-- **Existence of the ordinary chromatic polynomial.** The proper-coloring counts of a
finite graph, including the empty graph, are represented by an integer polynomial. The
proof counts colorings that forbid one distinguished color on a varying set of vertices.

Source: Greene and Zaslavsky, [§7, p. 112](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=17), for the chromatic polynomial; the restricted-color proof is derived here. -/
public theorem exists_representative [Finite V] : ∃ P, Represents G P := by
  classical
  let _ := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inr ne => obtain ⟨r⟩ := ne; exact (anchored G r).imp fun _ h => h.1
  | inl emp =>
    have := emp; refine ⟨1, fun k => ?_⟩; simp only [eval_one]; symm; exact_mod_cast
      (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => by ext x; exact isEmptyElim x⟩,
        ⟨Coloring.mk isEmptyElim (fun {x} => isEmptyElim x)⟩⟩ : Nat.card (G.Coloring (Fin k)) = 1)

/-- **Fixed-sink orientations.** These are acyclic orientations of exactly the graph's
edges with the specified vertex as their unique sink. The root is not summed over.

Source: Greene and Zaslavsky, [§7, Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), by reversing the paper's unique-source orientation. -/
@[expose] public def Rooted (r : V) (D : Digraph V) :=
  G.IsOrientation D.Adj ∧ D.IsAcyclic ∧ ∀ x, Sink D x ↔ x = r

private lemma single_iff [Finite V] (r : V) (D : Digraph V) : Allowed G {r} D ↔ Rooted G r D := by
  constructor
  · rintro ⟨ori, ac, all⟩; obtain ⟨x, sx⟩ := exists_sink ac r
    have xr : x = r := mem_singleton.mp (all x sx); subst x
    exact ⟨ori, ac, fun x => ⟨fun h => mem_singleton.mp (all x h), fun e => e ▸ sx⟩⟩
  · rintro ⟨ori, ac, h⟩; exact ⟨ori, ac, fun x sx => mem_singleton.mpr ((h x).mp sx)⟩

/-- **Greene–Zaslavsky signed linear coefficient.** For a graph of order `n` with a
prescribed root, the coefficient of the linear term in any proper-color-count polynomial
is `(-1)^(n-1)` times the number of acyclic orientations with that unique sink. No
connectedness assumption is needed; the singleton graph has coefficient and count one.

Source: Curtis Greene and Thomas Zaslavsky, [*On the Interpretation of Whitney Numbers Through Arrangements of Hyperplanes, Zonotopes, Non-Radon Partitions, and Orientations of Graphs*, §7, pp. 112–114, Theorem 7.3](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19). The original states unique source; reversing every edge gives unique sink. -/
public theorem signed_coeff [Finite V] (r : V) {P : ℤ[X]} (h : Represents G P) :
    P.coeff 1 = (-1 : ℤ) ^ (Nat.card V - 1) * Nat.card {D // Rooted G r D} := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨Q, rep, coeff⟩ := anchored G r
  rw [unique G h rep, coeff, Nat.card_eq_fintype_card]; unfold allowedCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight (single_iff G r))]

/-- **Absolute coefficient counts orientations with one specified sink.** Taking the
absolute value removes the parity sign; in particular the count is independent of the
chosen vertex, even when that count vanishes.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), together with the chromatic-polynomial expansion on p. 112. -/
public theorem fixed_sink [Finite V] (r : V) {P : ℤ[X]} (h : Represents G P) :
    (P.coeff 1).natAbs = Nat.card {D // Rooted G r D} := by
  rw [signed_coeff G r h]; simp [Int.natAbs_mul, Int.natAbs_pow]

/-- **Root independence.** Choosing another prescribed sink changes the family of
orientations, but does not change its cardinality.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), independence of the prescribed pole. -/
public theorem root_independent [Finite V] (r t : V) :
    Nat.card {D // Rooted G r D} = Nat.card {D // Rooted G t D} := by
  obtain ⟨P, h⟩ := exists_representative G; exact (fixed_sink G r h).symm.trans (fixed_sink G t h)

private def reverse (D : Digraph V) : Digraph V := ⟨Function.swap D.Adj⟩
private lemma rev_ori {D : Digraph V} (h : G.IsOrientation D.Adj) :
    G.IsOrientation (reverse D).Adj := by
  refine ⟨fun _ _ e => (h.1 _ _ e).symm, fun x y e => ?_⟩
  exact (h.2 y x e.symm)
private lemma rev_ac {D : Digraph V} (h : D.IsAcyclic) : (reverse D).IsAcyclic :=
  fun _ c => h _ (Relation.transGen_swap.mp c)

/-- **Unique-source form of the count.** Reversing every arc is a bijection between the
unique-sink and unique-source families with the same specified vertex. Thus the two
orientation conventions give the same absolute linear coefficient.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), original unique-source formulation. -/
public theorem fixed_source [Finite V] (r : V) {P : ℤ[X]} (h : Represents G P) :
    (P.coeff 1).natAbs = Nat.card {D : Digraph V // G.IsOrientation D.Adj ∧ D.IsAcyclic ∧
      ∀ x, (∀ y, ¬D.Adj y x) ↔ x = r} := by
  rw [fixed_sink G r h]; apply Nat.card_congr
  exact ⟨fun ⟨D, ori, ac, sk⟩ => ⟨reverse D, rev_ori G ori, rev_ac ac, sk⟩,
    fun ⟨D, ori, ac, src⟩ => ⟨reverse D, rev_ori G ori, rev_ac ac, src⟩, fun _ => rfl, fun _ => rfl⟩

private lemma to_root [Fintype V] {r : V} {D : Digraph V} (h : Rooted G r D)
    (q : V ≃ Fin (Fintype.card V))
    (top : D.IsTopologicalOrder q) (x : V) : G.Reachable x r := by
  by_cases eq : x = r; · subst x; exact .refl _
  have ex : ∃ y, D.Adj x y := by by_contra! no; exact eq ((h.2.2 x).mp no)
  obtain ⟨y, arc⟩ := ex; have lt : (q x).val < (q y).val := top arc
  have dec : Fintype.card V - (q y).val < Fintype.card V - (q x).val := by have := (q y).isLt; omega
  exact (h.1.1 _ _ arc).reachable.trans (to_root h q top y)
termination_by Fintype.card V - (q x).val

private lemma orient_by [Finite V] (r : V) (conn : G.Connected) : ∃ D, Rooted G r D := by
  classical
  let _ := Fintype.ofFinite V; let q := Fintype.equivFin V
  let n := Fintype.card V; let f (v : V) := G.dist v r * n + (q v).val
  have inc {x y} (h : G.dist x r < G.dist y r) : f x < f y := by
    have le := Nat.mul_le_mul_right n (show G.dist x r + 1 ≤ G.dist y r from h)
    rw [Nat.add_mul, Nat.one_mul] at le; have lt : (q x).val < n := (q x).isLt; dsimp [f]; omega
  have inj : Function.Injective f := by
    intro x y eq; rcases lt_trichotomy (G.dist x r) (G.dist y r) with lt | same | gt
    · exact ((inc lt).ne eq).elim
    · dsimp [f] at eq; rw [same] at eq; exact q.injective (Fin.ext (Nat.add_left_cancel eq))
    · exact ((inc gt).ne eq.symm).elim
  let D : Digraph V := ⟨fun x y => G.Adj x y ∧ f y < f x⟩
  refine ⟨D, ⟨fun _ _ a => a.1, ?_⟩, ?_, ?_⟩
  · intro x y e; rcases lt_or_gt_of_ne (inj.ne e.ne) with l | l
    · exact Or.inr ⟨⟨e.symm, l⟩, fun back => l.asymm back.2⟩
    · exact Or.inl ⟨⟨e, l⟩, fun back => l.asymm back.2⟩
  · have strict {x y} (h : Relation.TransGen D.Adj x y) : f y < f x := by
      induction h with | single a => exact a.2 | tail _ a ih => exact a.2.trans ih
    exact fun _ cycle => lt_irrefl _ (strict cycle)
  · intro x; constructor
    · intro sink; by_contra ne; obtain ⟨p, len⟩ := conn.exists_walk_length_eq_dist x r
      cases p with
      | nil => contradiction
      | cons e p =>
        have le := G.dist_le p; simp only [Walk.length_cons] at len
        exact sink _ ⟨e, inc (by omega)⟩
    · intro eq y arc; subst x; have pos := conn.pos_dist_of_ne arc.1.ne.symm
      exact (inc (by simpa using pos : G.dist r r < G.dist y r)).asymm arc.2

/-- **Positivity detects connectivity.** In a finite graph with prescribed vertex $r$, an
acyclic orientation with unique sink $r$ exists exactly when the graph is connected. Every
vertex in such an orientation reaches the root. Conversely, orient a connected graph downward
by distance to the root, breaking ties within each layer by a vertex ordering.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); the explicit distance orientation is derived here. -/
public theorem positive_iff [Finite V] (r : V) :
    0 < Nat.card {D // Rooted G r D} ↔ G.Connected := by
  classical
  let _ := Fintype.ofFinite V; let _ : Nonempty V := ⟨r⟩; rw [Nat.card_pos_iff]; constructor
  · rintro ⟨⟨⟨D, h⟩⟩, _⟩; obtain ⟨q, top⟩ := h.2.1.exists_isTopologicalOrder
    exact ⟨fun x y => (to_root G h q top x).trans (to_root G h q top y).symm⟩
  · intro conn; obtain ⟨D, h⟩ := orient_by G r conn; exact ⟨⟨⟨D, h⟩⟩, inferInstance⟩

/-- **Disconnected graphs have vanishing linear coefficient.** For graphs with a
specified vertex, the coefficient is zero exactly when the graph is disconnected.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), including the disconnected case. -/
public theorem coeff_zero_iff [Finite V] (r : V) {P : ℤ[X]} (h : Represents G P) :
    P.coeff 1 = 0 ↔ ¬G.Connected := by
  rw [← positive_iff G r, ← fixed_sink G r h, Nat.not_lt, Nat.le_zero, Int.natAbs_eq_zero]

-- Encode directed edges as ordered pairs. Different topological orders that encode the
-- same directed edge set must contribute just once.
/-- **Directed-edge certificate of a vertex ordering.** For a list of all vertices,
orient each edge from the endpoint appearing first to the one appearing later. The result
stores directed edges, so compatible orders can give the same orientation.

Source: Greene and Zaslavsky, [§7, p. 112, (7.3)](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=17), for directing edges by vertex comparisons. -/
@[expose] public def arcSet [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (l : List V) :=
  (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ l.idxOf p.1 < l.idxOf p.2

/-- **Orientation decoded from directed edges.** The finite set is interpreted as a
digraph on the original vertices. The decoder alone does not assume a valid input.

Source: Greene and Zaslavsky, [§7, p. 112](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=17), for the directed-edge relation. -/
@[expose] public def decode (a : Finset (V × V)) : Digraph V := ⟨fun x y => (x, y) ∈ a⟩

/-- **Test for a specified unique sink.** Accept exactly when the named root has no
outgoing arc and every other vertex has at least one. The test is applied to acyclic
orientation certificates when enumerating rooted orientations.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); the finite test is derived here. -/
@[expose] public def rootTest [Fintype V] [DecidableEq V] (r : V) (a : Finset (V × V)) : Bool :=
  decide (∀ x, (∀ y, (x, y) ∉ a) ↔ x = r)

/-- **Enumerating distinct certificates for a specified sink.** Try the permutations of
the supplied list, project them to directed edge sets, remove repetitions, and retain those
passing the sink test. Supply every vertex exactly once to enumerate all rooted orientations.
This is a finite reference enumeration, not a polynomial-time algorithm.

Source: Greene and Zaslavsky, [§7, pp. 112–114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); the exhaustive certificate enumeration is derived here. -/
@[expose] public def enumerate [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (xs : List V) (r : V) :=
  (xs.permutations'.map (arcSet G)).toFinset.filter (fun a => rootTest r a)

private lemma byOrder [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (l : List V) (full : ∀ x, x ∈ l) :
    G.IsOrientation (decode (arcSet G l)).Adj ∧ (decode (arcSet G l)).IsAcyclic := by
  let D := decode (arcSet G l)
  have spec {x y} : D.Adj x y ↔ G.Adj x y ∧ l.idxOf x < l.idxOf y := by simp [D, decode, arcSet]
  have inj : Function.Injective (fun x => l.idxOf x) := by
    intro x y eq
    have e := List.getElem_idxOf (xs := l) (x := x) (List.idxOf_lt_length_iff.mpr (full x))
    simpa only [eq, List.getElem_idxOf] using e.symm
  refine ⟨⟨fun _ _ a => (spec.mp a).1, ?_⟩, ?_⟩
  · intro x y e; rcases lt_or_gt_of_ne (inj.ne e.ne) with lo | hi
    · exact Or.inl ⟨spec.mpr ⟨e, lo⟩, fun back => lo.asymm (spec.mp back).2⟩
    · exact Or.inr ⟨spec.mpr ⟨e.symm, hi⟩, fun back => hi.asymm (spec.mp back).2⟩
  · have inc {x y} (p : Relation.TransGen D.Adj x y) : l.idxOf x < l.idxOf y := by
      induction p with
      | single a => exact (spec.mp a).2
      | tail _ a ih => exact ih.trans (spec.mp a).2
    exact fun _ c => lt_irrefl _ (inc c)

/-- **Certificate soundness and completeness.** Given a duplicate-free list of all vertices,
a digraph decodes from an enumerated edge set exactly when it is an acyclic orientation
with the prescribed unique sink. In the reverse direction, any topological ordering gives
a certificate.

Source: Greene and Zaslavsky, [§7, pp. 112–114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); verification of the enumerator is derived here. -/
public theorem enumerate_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (xs : List V) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (r : V) (D : Digraph V) :
    (∃ a ∈ enumerate G xs r, decode a = D) ↔ Rooted G r D := by
  constructor
  · rintro ⟨a, mem, rfl⟩; obtain ⟨orders, ok⟩ := mem_filter.mp mem
    obtain ⟨l, perm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp orders)
    have p := List.mem_permutations'.mp perm
    exact ⟨(byOrder G l (fun x => p.mem_iff.mpr (full x))).1,
      (byOrder G l (fun x => p.mem_iff.mpr (full x))).2,
      (show ∀ x, (∀ y, (x, y) ∉ arcSet G l) ↔ x = r from of_decide_eq_true ok)⟩
  · rintro ⟨ori, ac, sinks⟩; obtain ⟨q, top⟩ := ac.exists_isTopologicalOrder
    let l := List.ofFn q.symm
    have nd' : l.Nodup := List.nodup_ofFn.mpr q.symm.injective
    have perm : l.Perm xs := (List.perm_ext_iff_of_nodup nd' nd).mpr
      (fun x => by simp [l, full x, q.symm.surjective x])
    have index (x : V) : l.idxOf x = (q x).val := by
      have h := List.get_idxOf nd' ⟨(q x).val, by simp [l]⟩; simpa [l] using h
    have eq : decode (arcSet G l) = D := by
      ext x y; simp only [decode, arcSet, mem_filter, mem_univ, true_and, index]; constructor
      · rintro ⟨e, lo⟩; rcases ori.2 x y e with ⟨a, _⟩ | ⟨back, _⟩; · exact a
        exact (lo.asymm (top back)).elim
      · intro a; exact ⟨ori.1 x y a, top a⟩
    have lm := List.mem_permutations'.mpr perm
    refine ⟨_, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, lm, rfl⟩), ?_⟩, eq⟩
    apply decide_eq_true; change ∀ x, Sink (decode (arcSet G l)) x ↔ _; rw [eq]; exact sinks

/-- **Verified count of distinct rooted orientations.** For a list containing every vertex
exactly once, taking the cardinality after deduplication counts orientations themselves,
not compatible permutations or choices of the root.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); correctness of the finite counter is derived here. -/
public theorem enumerate_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (xs : List V) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (r : V) :
    (enumerate G xs r).card = Nat.card {D // Rooted G r D} := by
  classical
  let f (a : ↥(enumerate G xs r)) : {D // Rooted G r D} :=
    ⟨decode a.val, (enumerate_spec G xs nd full r _).mp ⟨_, a.prop, rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq; apply Subtype.ext; ext ⟨x, y⟩
      exact Iff.of_eq (congrArg (fun z : {D // Rooted G r D} => z.val.Adj x y) eq)
    · intro D; obtain ⟨a, m, eq⟩ := (enumerate_spec G xs nd full r _).mpr D.prop
      exact ⟨⟨a, m⟩, Subtype.ext eq⟩
  have eq := Nat.card_congr (Equiv.ofBijective f bij)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using eq

/-- **Choosing a root versus prescribing it.** Counting all acyclic orientations with
exactly one sink, without specifying which vertex it is, multiplies the fixed-sink count
by the order of the graph. No orientation is counted for two different sinks.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), independence of the specified vertex; summation over vertices is derived here. -/
public theorem all_roots [Finite V] (r : V) : Nat.card {D // ∃ x, Rooted G x D} =
    Nat.card V * Nat.card {D // Rooted G r D} := by
  classical
  let _ := Fintype.ofFinite V
  let f (p : Σ x, {D // Rooted G x D}) : {D // ∃ x, Rooted G x D} := ⟨p.2.val, p.1, p.2.prop⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x, ⟨D, h⟩⟩ ⟨y, ⟨E, k⟩⟩ eq; have de : D = E := congrArg Subtype.val eq; subst E
      have xy : x = y := (k.2.2 x).mp ((h.2.2 x).mpr rfl); subst y; rfl
    · rintro ⟨D, x, h⟩; exact ⟨⟨x, D, h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have same (x : V) : Fintype.card {D // Rooted G x D} = Nat.card {D // Rooted G r D} := by
    rw [← Nat.card_eq_fintype_card]; exact root_independent G x r
  simp_rw [same]; simp [Nat.card_eq_fintype_card]

/-- **Signed linear coefficient by finite enumeration.** This executable counter gives
the integer coefficient with its sign, not just its magnitude. It suffices to enumerate
orientations for one root, provided the input lists all vertices without repetition.

Source: Greene and Zaslavsky, [§7, pp. 112–114, Theorem 7.3](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19); the computation is derived here. -/
public theorem coefficient_by_enumeration [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (xs : List V) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (r : V) {P : ℤ[X]} (h : Represents G P) :
    P.coeff 1 = (-1 : ℤ) ^ (Fintype.card V - 1) * (enumerate G xs r).card := by
  rw [enumerate_card G xs nd full r, signed_coeff G r h, Nat.card_eq_fintype_card]

/-- **Restricted-color polynomial with prescribed allowed sinks.** For every boundary
set `B`, count proper colorings in which its vertices avoid one reserved color. At palette
size `k+1` this count is polynomial, and its constant coefficient is the signed number
of acyclic orientations with every sink in `B`. This constant is not itself a count of
zero-colorings: the evaluation formula here is for positive palette sizes.

Source: Greene and Zaslavsky, [§7, pp. 112–114, Theorem 7.3](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), for the fixed-pole count. The restricted-color formulation and recurrence are derived here. -/
public theorem boundary_polynomial [Finite V] (B : Finset V) : ∃ P : ℤ[X],
    (∀ k : ℕ, P.eval ((k : ℤ) + 1) = Nat.card {c : G.Coloring (Fin (k + 1)) // ∀ v ∈ B, c v ≠ 0}) ∧
      P.coeff 0 = (-1 : ℤ) ^ Nat.card V * allowedCount G B := by
  classical
  let _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card]
  exact exists_fits (Fintype.card V) V G rfl B

/-- **Delete an allowed sink or forbid it.** On allowing one additional vertex `b`,
orientations with `b` not a sink are precisely the old ones. Those with `b` a sink restrict
bijectively to orientations of the graph with `b` removed, where the old allowed vertices
and the neighbors of `b` are permitted sinks.

Source: Greene and Zaslavsky, [Theorem 7.3, p. 114](https://people.math.binghamton.edu/zaslav/Tpapers/iwn.tams1983.pdf#page=19), for the rooted count; the allowed-set decomposition is proved here. -/
public theorem boundary_recurrence [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (b : V) (B : Finset V) (outside : b ∉ B) : allowedCount G (insert b B) =
      allowedCount (G.induce {v | v ≠ b}) (univ.filter fun x => x.val ∈ B ∨ G.Adj x.val b) +
      allowedCount G B := by
  have eq : (univ.filter fun x : ↥({v | v ≠ b} : Set V) => x.val ∈ B ∨ G.Adj x.val b) =
      boundary G b B := by ext; simp [boundary]
  rw [eq]; exact allowed_split G b B outside

end SimpleGraph.RootedOrientation
