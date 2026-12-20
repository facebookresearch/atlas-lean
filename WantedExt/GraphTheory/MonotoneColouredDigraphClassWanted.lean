/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Basic

/-!
# Monotone classes of coloured digraphs

A relational signature with symbols of arity at most two, whose structures are
_coloured digraphs_; a class of such structures is _monotone_ when it contains
every structure admitting an injective homomorphism into a member. The
_underlying graph_ of a structure forgets directions and labels, and the class
of underlying graphs is the overline of the class.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.GraphTheory.MonotoneColouredDigraphClassWanted

universe u v w

structure ColouredDigraph (L : FirstOrder.Language.{u, v}) where
  carrier : Type w
  str : L.Structure carrier
  nonempty : Nonempty carrier

/-- Gaifman adjacency on a structure `M`: `underlyingAdj L hM a b` holds exactly when
`a ≠ b ∧ ∃ n R x, RelMap R x ∧ ∃ i j, x i = a ∧ x j = b`, i.e. `a` and `b` are
distinct and occur together in one relation tuple. Loops give no edge (`a ≠ b`);
a unary or nullary tuple cannot contain two distinct elements, so unary labels and
nullary symbols give no edge either. -/
def underlyingAdj (L : FirstOrder.Language.{u, v}) {M : Type w}
    (hM : L.Structure M) (a b : M) : Prop :=
  a ≠ b ∧ ∃ (n : ℕ) (R : L.Relations n) (x : Fin n → M),
    @FirstOrder.Language.Structure.RelMap L M hM n R x ∧ ∃ i j, x i = a ∧ x j = b

theorem underlyingAdj_symm (L : FirstOrder.Language.{u, v}) {M : Type w}
    (hM : L.Structure M) : Std.Symm (underlyingAdj L hM) := by
  constructor
  intro a b h
  obtain ⟨hne, n, R, x, hR, i, j, hi, hj⟩ := h
  exact ⟨Ne.symm hne, n, R, x, hR, j, i, hj, hi⟩

theorem underlyingAdj_irrefl (L : FirstOrder.Language.{u, v}) {M : Type w}
    (hM : L.Structure M) : Std.Irrefl (underlyingAdj L hM) := by
  constructor
  intro a h
  exact h.1 rfl

/-- The underlying (Gaifman) graph of a structure `M`: `SimpleGraph.mk` on the same
vertex type `M` with adjacency `underlyingAdj L hM` (symmetric by
`underlyingAdj_symm`, irreflexive by `underlyingAdj_irrefl`). -/
def underlyingGraph (L : FirstOrder.Language.{u, v}) {M : Type w}
    (hM : L.Structure M) : SimpleGraph M :=
  SimpleGraph.mk (underlyingAdj L hM) (underlyingAdj_symm L hM)
    (underlyingAdj_irrefl L hM)

/-- The class of underlying graphs of `C`: the image of
`fun M => ⟨M.carrier, underlyingGraph L M.str⟩` over `C`, denoted $\overline{C}$ in
the source. -/
def underlyingClass (L : FirstOrder.Language.{u, v})
    (C : Set (ColouredDigraph.{u, v, w} L)) :
    Set (Σ V : Type w, SimpleGraph V) :=
  C.image (fun M => ⟨M.carrier, underlyingGraph L M.str⟩)

def IsMonotone (L : FirstOrder.Language.{u, v})
    (C : Set (ColouredDigraph.{u, v, w} L)) : Prop :=
  ∀ M N : ColouredDigraph.{u, v, w} L, N ∈ C →
    (∃ _h : @FirstOrder.Language.Hom L M.carrier N.carrier M.str N.str,
      Function.Injective
        (@FirstOrder.Language.Hom.toFun L M.carrier N.carrier M.str N.str _h)) →
    M ∈ C

structure MonotoneColouredDigraphData (L : FirstOrder.Language.{u, v}) where
  pred : Set (ColouredDigraph.{u, v, w} L) → Prop
  underlying : (M : ColouredDigraph.{u, v, w} L) → Σ V : Type w, SimpleGraph V
  overline : Set (ColouredDigraph.{u, v, w} L) → Set (Σ V : Type w, SimpleGraph V)

/-- **Monotone classes of coloured digraphs.** Fix a relational signature `L` with symbols
of arity at most two (`hRel : L.IsRelational`,
`hArity : ∀ n, 2 < n → IsEmpty (L.Relations n)`); a structure in this signature is a
coloured digraph, with nonempty carrier (`ColouredDigraph`). The bundle `D` packages
the page's three notions for `L`, pinned by these equations: `D.pred = IsMonotone L`,
where `IsMonotone L C` is `∀ M N, N ∈ C → (∃ h : M →[L] N, Injective h) → M ∈ C`;
`D.underlying M = ⟨M.carrier, underlyingGraph L M.str⟩`, where `underlyingGraph` has
the same vertices and adjacency
`a ≠ b ∧ ∃ n R x, RelMap R x ∧ ∃ i j, x i = a ∧ x j = b` (`underlyingAdj`); and
`D.overline = underlyingClass L`, the image of the underlying-graph map over the class,
denoted $\overline{C}$ in the source. The homomorphism preserves each relation forward
(`FirstOrder.Language.Hom`) but need not reflect it.

Sources: H. Adler and I. Adler, "Interpreting nowhere dense graph classes as a classical
notion of model theory", _European Journal of Combinatorics_ 36 (2014), 322-330,
doi:10.1016/j.ejc.2013.06.048; accepted manuscript, §4 (Gaifman graph) and §5 (definition
before Theorem 9). Structures are nonempty following §3. -/
public def_wanted monotoneColouredDigraphClass
    (L : FirstOrder.Language.{u, v}) (hRel : L.IsRelational)
    (hArity : ∀ n : ℕ, 2 < n → IsEmpty (L.Relations n)) :
    {D : MonotoneColouredDigraphData.{u, v, w} L //
      D.pred = IsMonotone L ∧
      (∀ M, D.underlying M = ⟨M.carrier, underlyingGraph L M.str⟩) ∧
      D.overline = underlyingClass L}

end WantedExt.GraphTheory.MonotoneColouredDigraphClassWanted
