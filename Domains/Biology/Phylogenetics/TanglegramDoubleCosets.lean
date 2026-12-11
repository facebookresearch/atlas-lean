/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.GroupTheory.DoubleCosetCard
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Tactic.Group

/-!
# Tanglegrams on two fixed trees

The markings identify the two leaf sets with `Fin n`; a matching from the first tree to the
second is thus a permutation. Its isomorphism class depends on the symmetries of the actual
trees, not on arbitrary permutations of their vertices. For unordered tanglegrams a matching
can also be read backwards. If the trees have different shapes, reversing the matching exchanges
the two *different* presentations; it does not further identify matchings in one presentation.

The paper takes the root to have degree two and allows no other degree-two vertices. Neither
restriction is needed for the classification: we use the action on leaves of graph isomorphisms
preserving the distinguished vertex when one is present.
-/

@[expose] public section

namespace Phylogenetics.Tanglegram

open DoubleCoset

/-- A finite tree, with its degree-one vertices marked bijectively by `Fin n`. If `rooted` is
true a vertex is distinguished as the root; if false no vertex is distinguished. There is no
restriction on internal degrees or on the root's degree.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §2, with the degree restrictions dropped here. -/
structure MarkedTree (n : ℕ) (rooted : Bool) where
  /-- The vertices of the marked tree. Sources: Matsen et al., arXiv:1507.04784, §2. -/
  V : Type
  /-- The vertex set is finite. Sources: Matsen et al., arXiv:1507.04784, §2. -/
  [finite : Finite V]
  /-- The undirected simple graph on the vertices. Sources: Matsen et al., arXiv:1507.04784, §2. -/
  G : SimpleGraph V
  /-- The graph is connected and acyclic. Sources: Matsen et al., arXiv:1507.04784, §2. -/
  isTree : G.IsTree
  /-- The `n` marks biject with the vertices having exactly one neighbor.
  Sources: Matsen et al., arXiv:1507.04784, §§2, 2.3. -/
  label : Fin n ≃ {v : V // (G.neighborSet v).ncard = 1}
  /-- One distinguished vertex in the rooted case, none in the unrooted case.
  Sources: Matsen et al., arXiv:1507.04784, §2. -/
  root : Fin rooted.toNat → V

attribute [instance] MarkedTree.finite

variable {n : ℕ} {r : Bool}

/-- For finite trees `T, S` both rooted or both unrooted, each marked on `n` leaves,
`Induces T S p` means a graph isomorphism carries leaf `i` to leaf `p i` and the root to the
root if present. The marks are coordinates, not fixed labels.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §2.1, Lemma 3 and Definition 4. -/
def Induces (T S : MarkedTree n r) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ e : T.G ≃g S.G, (∀ i, e (T.label i) = (S.label (p i) : S.V)) ∧
    ∀ j, e (T.root j) = S.root j

/-- The identity permutation of the `n` marked leaves of a rooted or unrooted finite tree `T`
is induced by its identity graph automorphism, preserving the root when present.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §§2.1–2.2. -/
theorem induces_one (T : MarkedTree n r) : Induces T T 1 :=
  ⟨SimpleGraph.Iso.refl, fun _ => rfl, fun _ => rfl⟩

/-- If isomorphisms `T → S → U` of finite trees with the same rootedness and `n` marked leaves
induce `p` and `q`, respectively, their composite induces `q * p` (apply `p` first).

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §§2.1–2.2; composition follows from the definition. -/
theorem induces_mul {T S U : MarkedTree n r} {p q : Equiv.Perm (Fin n)}
    (hq : Induces S U q) (hp : Induces T S p) : Induces T U (q * p) := by
  obtain ⟨f, hf, hfroot⟩ := hp
  obtain ⟨g, hg, hgroot⟩ := hq
  exact ⟨f.trans g, fun i => (congrArg g (hf i)).trans (hg (p i)),
    fun j => (congrArg g (hfroot j)).trans (hgroot j)⟩

/-- If an isomorphism `T → S` of finite trees with the same rootedness and `n` marked leaves
induces `p`, the inverse isomorphism `S → T` induces the inverse permutation.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §§2.1–2.2; inversion follows from the definition. -/
theorem induces_inv {T S : MarkedTree n r} {p : Equiv.Perm (Fin n)}
    (hp : Induces T S p) : Induces S T p⁻¹ := by
  obtain ⟨e, he, hroot⟩ := hp
  refine ⟨e.symm, fun i => ?_, fun j => ?_⟩
  · apply e.injective
    rw [RelIso.apply_symm_apply, he]
    simp
  · apply e.injective
    rw [RelIso.apply_symm_apply, hroot]

/-- For a rooted or unrooted finite tree with `n` marked leaves, its leaf automorphism group
is the subgroup of `Sₙ` consisting of permutations induced by graph automorphisms, fixing the
root in the rooted case.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §§2.1–2.2. -/
def leafAut (T : MarkedTree n r) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | Induces T T p}
  one_mem' := induces_one T
  mul_mem' := induces_mul
  inv_mem' := induces_inv

/-- For fixed finite trees `T, S`, both rooted or both unrooted, with their `n` leaves marked,
the ordered tanglegrams with matching permutations `w, v` are isomorphic if automorphisms of
`T, S` induce permutations `g, h` of the leaves satisfying `h ∘ w = v ∘ g`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Definitions 1 and 4. -/
def Isomorphic (T S : MarkedTree n r) (w v : Equiv.Perm (Fin n)) : Prop :=
  ∃ g ∈ leafAut T, ∃ h ∈ leafAut S, h * w = v * g

/-- For two fixed finite trees with the same rootedness and `n` marked leaves, the matchings
isomorphic to the ordered matching `w` form exactly the double coset `Aut(S) w Aut(T)` in `Sₙ`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Proposition 14, first part. -/
theorem isomorphic_iff_mem_doubleCoset (T S : MarkedTree n r) (w v : Equiv.Perm (Fin n)) :
    Isomorphic T S w v ↔ v ∈ doubleCoset w (leafAut S) (leafAut T) := by
  rw [mem_doubleCoset]
  constructor
  · rintro ⟨g, hg, h, hh, e⟩
    exact ⟨h, hh, g⁻¹, (leafAut T).inv_mem hg, eq_mul_inv_iff_mul_eq.mpr e.symm⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨k⁻¹, (leafAut T).inv_mem hk, h, hh, by simp⟩

/-- For two fixed finite trees with the same rootedness and `n` marked leaves, sending an
ordered matching to its double coset gives a bijection from ordered tanglegrams modulo
isomorphism to `Aut(S) ∖ Sₙ / Aut(T)`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Proposition 14, first part. -/
def orderedClassesEquivDoubleCosets (T S : MarkedTree n r) :
    Quot (Isomorphic T S) ≃ DoubleCoset.Quotient (leafAut S : Set (Equiv.Perm (Fin n)))
      (leafAut T) :=
  Quot.congrRight fun w v =>
    (isomorphic_iff_mem_doubleCoset T S w v).trans (mem_doubleCoset.trans rel_iff.symm)

/-- For finite trees `T, S, U, V` with the same rootedness and `n` marked leaves apiece, the
presentations `(T, w, S)` and `(U, v, V)` are unordered-isomorphic if a pair of tree
isomorphisms intertwines `w` with `v` preserving the sides, or intertwines `w⁻¹` with `v`
exchanging the sides. Both isomorphisms preserve the roots when present.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Definitions 2 and 4 and Proposition 14. -/
def UnorderedIsoBetween (T S U V : MarkedTree n r) (w v : Equiv.Perm (Fin n)) : Prop :=
  (∃ g, Induces T U g ∧ ∃ h, Induces S V h ∧ h * w = v * g) ∨
    ∃ g, Induces S U g ∧ ∃ h, Induces T V h ∧ h * w⁻¹ = v * g

/-- For finite trees `T, S` with the same rootedness and `n` marked leaves, `(T, w, S)` and
`(S, w⁻¹, T)` present the same unordered tanglegram: exchange the sides and use the identity
on each tree. No isomorphism between `T` and `S` is assumed.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Definition 2 and Proposition 14, second part. -/
theorem unorderedIsoBetween_swap (T S : MarkedTree n r) (w : Equiv.Perm (Fin n)) :
    UnorderedIsoBetween T S S T w w⁻¹ :=
  Or.inr ⟨1, induces_one S, 1, induces_one T, by simp⟩

/-- Two matchings on the same pair `(T, S)` of finite trees, both rooted or both unrooted,
with `n` marked leaves apiece, are unordered-isomorphic if they are isomorphic in order or if
tree isomorphisms `g : S → T` and `h : T → S` satisfy `h ∘ w⁻¹ = v ∘ g`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Definition 2 and Proposition 14, second part. -/
abbrev UnorderedIsomorphic (T S : MarkedTree n r) := UnorderedIsoBetween T S T S

/-- For finite trees `T, S` with the same rootedness and `n` marked leaves, let `H = Aut(S)`
and `K = Aut(T)`. Two matchings `w, v` represent isomorphic unordered tanglegrams precisely
when `v ∈ H w K` or, in the opposite orientation, `p⁻¹ v p⁻¹ ∈ K w⁻¹ H` for a leaf map `p` of
an isomorphism `T → S`. The transports compare the two orientations in the *same* fixed pair;
when `T = S` with the same markings one can take `p = 1`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Proposition 14, second part (in marked coordinates). -/
theorem unorderedIsomorphic_iff (T S : MarkedTree n r) (w v : Equiv.Perm (Fin n)) :
    UnorderedIsomorphic T S w v ↔ v ∈ doubleCoset w (leafAut S) (leafAut T) ∨
      ∃ p, Induces T S p ∧ p⁻¹ * v * p⁻¹ ∈ doubleCoset w⁻¹ (leafAut T) (leafAut S) := by
  refine or_congr (isomorphic_iff_mem_doubleCoset T S w v) ⟨?_, ?_⟩
  · rintro ⟨g, hg, h, hh, e⟩
    have hv : v = h * w⁻¹ * g⁻¹ := eq_mul_inv_iff_mul_eq.mpr e.symm
    refine ⟨h, hh, mem_doubleCoset.mpr ⟨1, (leafAut T).one_mem, g⁻¹ * h⁻¹,
      induces_mul (induces_inv hg) (induces_inv hh), ?_⟩⟩
    rw [hv]
    group
  · rintro ⟨p, hp, hv⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset.mp hv
    refine ⟨(b * p)⁻¹, induces_inv (induces_mul hb hp), p * a, induces_mul hp ha, ?_⟩
    calc (p * a) * w⁻¹ = (p * (a * w⁻¹ * b) * p) * (b * p)⁻¹ := by group
         _ = v * (b * p)⁻¹ := by rw [← e]; group

/-- On two copies of the same finite tree with the same marking of its `n` leaves, rooted or
unrooted, two unordered matchings are isomorphic exactly when `v` lies in `H w H` or `H w⁻¹ H`,
where `H` is the leaf automorphism group. No choice of isomorphism between copies is needed.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Proposition 14, second part. -/
theorem unorderedIsomorphic_self_iff (T : MarkedTree n r) (w v : Equiv.Perm (Fin n)) :
    UnorderedIsomorphic T T w v ↔ v ∈ doubleCoset w (leafAut T) (leafAut T) ∨
      v ∈ doubleCoset w⁻¹ (leafAut T) (leafAut T) :=
  or_congr (isomorphic_iff_mem_doubleCoset T T w v) (isomorphic_iff_mem_doubleCoset T T w⁻¹ v)

/-- For fixed finite trees `T, S` with the same rootedness and `n` marked leaves, and matching
`w`, the number of matching bijections isomorphic to `w` in order is both
`|H| [K : K ∩ w⁻¹ H w]` and `|K| [H : H ∩ w K w⁻¹]`, where `H = Aut(S)` and `K = Aut(T)`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, Proposition 15. -/
theorem ncard_isomorphic (T S : MarkedTree n r) (w : Equiv.Perm (Fin n)) :
    let H := leafAut S
    let K := leafAut T
    let c := {v | Isomorphic T S w v}.ncard
    c = Nat.card H * (H.map (MulAut.conj w⁻¹).toMonoidHom).relIndex K ∧
    c = Nat.card K * (K.map (MulAut.conj w).toMonoidHom).relIndex H := by
  dsimp only
  have he : {v | Isomorphic T S w v} = doubleCoset w (leafAut S) (leafAut T) :=
    Set.ext (isomorphic_iff_mem_doubleCoset T S w)
  rw [he]
  refine ⟨?_, ncard_eq_card_mul_relIndex _ _ _⟩
  rw [← Set.ncard_inv, inv_doubleCoset]
  exact ncard_eq_card_mul_relIndex _ _ _

end Phylogenetics.Tanglegram
