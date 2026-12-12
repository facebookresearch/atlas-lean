/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ChromaticSymmetric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

/-!
# Whitney's spanning-subgraph expansion of the chromatic polynomial

Expand the indicator of being a proper coloring by inclusion–exclusion over the edges. Requiring
all edges of a spanning subgraph to be monochromatic amounts to choosing one color independently
for each connected component, including the isolated vertices.
-/

namespace SimpleGraph

open Finset Polynomial

variable {V : Type*} [Fintype V]

/-- **Whitney's chromatic polynomial.** For a finite simple graph $G=(V,E)$, the chromatic
polynomial is $\sum_{A\subseteq E}(-1)^{|A|}X^{c(V,A)}$, where $c(V,A)$ counts all connected
components of the spanning subgraph with edge set $A$.

Source: H. Whitney, *A Logical Expansion in Mathematics* (1932), as stated in R. P. Stanley,
*A Symmetric Function Generalization of the Chromatic Polynomial of a Graph*,
[Theorem 1.1(a), p. 167](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=1).
Stanley assumes that the vertex set is nonempty; here the empty graph has polynomial $1$. -/
@[expose] public noncomputable def chromaticPolynomial (G : SimpleGraph V) : ℤ[X] := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset,
    (-1) ^ A.card * X ^ Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent

private def MonoOn {K : Type*} (A : Finset (Sym2 V)) (f : V → K) : Prop :=
  ∀ e ∈ A, (e.map f).IsDiag

private def ProperOn {K : Type*} (E : Finset (Sym2 V)) (f : V → K) : Prop :=
  ∀ e ∈ E, ¬(e.map f).IsDiag

private def componentEquiv (A : Finset (Sym2 V)) (K : Type*) :
    {f : V → K // MonoOn A f} ≃ ((fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent → K) where
  toFun f := ConnectedComponent.lift f.val fun a b w hp => by
    clear hp
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have eq : f.val a = f.val b := f.property s(a,b) hadj.1
      exact eq.trans ih
  invFun c := ⟨fun v => c ((fromEdgeSet (A : Set (Sym2 V))).connectedComponentMk v), by
    intro e; induction e using Sym2.ind with
    | _ a b =>
      intro he; change c _ = c _
      by_cases h : a = b
      · subst b; rfl
      · apply congrArg c
        exact ConnectedComponent.connectedComponentMk_eq_of_adj
          (G := fromEdgeSet (A : Set (Sym2 V))) ⟨he, h⟩⟩
  left_inv _ := rfl
  right_inv c := funext fun t => t.ind fun _ => rfl

open Classical in
private def coloringEquiv (G : SimpleGraph V) (K : Type*) :
    {f : V → K // ProperOn G.edgeFinset f} ≃ G.Coloring K where
  toFun f := Coloring.mk f.val fun {u v} huv => f.property s(u,v) (mem_edgeFinset.mpr huv)
  invFun c := ⟨c, by
    intro e; induction e using Sym2.ind with
    | _ a b => exact fun h => c.valid (mem_edgeFinset.mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The chromatic polynomial counts proper colorings.** For every finite simple graph and every
integer $q\ge0$, evaluating the spanning-subgraph polynomial at $q$ counts all proper colorings
with $q$ labelled colors. Colors need not all be used.

Source: K. Dohmen and M. Trinks, *An Abstraction of Whitney's Broken Circuit Theorem*,
[§1, equation (1) and following paragraph, p. 2](https://arxiv.org/pdf/1404.5480v3#page=2),
crediting Birkhoff for the coloring interpretation and Whitney for the expansion. -/
public theorem eval_chromaticPolynomial (G : SimpleGraph V) (q : ℕ) :
    G.chromaticPolynomial.eval (q : ℤ) = Fintype.card (G.Coloring (Fin q)) := by
  classical
  let bad (e : Sym2 V) : Finset (V → Fin q) := univ.filter fun f => (e.map f).IsDiag
  have count (A : Finset (Sym2 V)) : (A.inf bad).card =
      q ^ Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
    let H := fromEdgeSet (A : Set (Sym2 V))
    let := Fintype.ofFinite H.ConnectedComponent
    calc _ = Fintype.card {f : V → Fin q // MonoOn A f} := by
           rw [← Fintype.card_coe]; apply Fintype.card_congr
           exact Equiv.subtypeEquivRight fun f => by simp [Finset.mem_inf, bad, MonoOn]
         _ = _ := by rw [Fintype.card_congr (componentEquiv A (Fin q)), Fintype.card_fun,
                          Fintype.card_fin, Nat.card_eq_fintype_card]
  have proper : (G.edgeFinset.inf fun e => (bad e)ᶜ).card = Fintype.card (G.Coloring (Fin q)) := by
    rw [← Fintype.card_coe]; apply Fintype.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans (coloringEquiv G (Fin q))
    intro f; simp [Finset.mem_inf, bad, ProperOn]
  rw [chromaticPolynomial, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_X]
  simpa only [proper, count, Nat.cast_pow] using
    (inclusion_exclusion_card_inf_compl G.edgeFinset bad).symm

private lemma profile_fiber {W : Type*} [Finite W] (G : SimpleGraph W) (q : ℕ)
    (m : Fin q → ℕ) : G.chromaticProfileCount q m = Nat.card {c : G.Coloring (Fin q) //
      (fun i => Nat.card {w : W // c w = i}) = m} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun _ => funext_iff.symm

/-- **The chromatic symmetric function determines the chromatic polynomial.** Finite simple
graphs having equal counts for every labelled color multiplicity profile have the same chromatic
polynomial in $\mathbb Z[X]$.

Source: R. P. Stanley, *A Symmetric Function Generalization of the Chromatic Polynomial of a Graph*,
[Proposition 2.2, p. 169](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf#page=2),
for specialization at a positive integer number of colors. Polynomial equality follows from
those specializations; the statement here also allows empty vertex sets. -/
public theorem SameChromaticSymmetricFunction.chromaticPolynomial_eq {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.SameChromaticSymmetricFunction H) :
    G.chromaticPolynomial = H.chromaticPolynomial := by
  classical
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Int.ofNat_injective)).mono
  rintro _ ⟨q, rfl⟩
  change G.chromaticPolynomial.eval (q : ℤ) = H.chromaticPolynomial.eval (q : ℤ)
  rw [eval_chromaticPolynomial, eval_chromaticPolynomial]
  congr 1
  apply Fintype.card_congr
  apply Equiv.ofFiberEquiv (f := fun (c : G.Coloring (Fin q)) i => Nat.card {v // c v = i})
    (g := fun (c : H.Coloring (Fin q)) i => Nat.card {w // c w = i})
  intro m
  apply Fintype.equivOfCardEq
  simpa only [profile_fiber, Nat.card_eq_fintype_card] using h q m

end SimpleGraph
