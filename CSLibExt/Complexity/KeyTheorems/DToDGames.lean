/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.UniqueGames
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# d-to-d games and 2-to-2 constraints

A finite bipartite label-cover game has `U` left and `V` right vertices, the label sets `Fin L`
and `Fin R`, and finitely many edges, indexed so that parallel edges count separately, each
carrying a relation between the two label sets. This module constructs the label-cover theory of
such games: their value, the d-to-d games, the 2-to-2 constraints and the unique games.

## Main definitions

* `LabelCoverGame U V L R`: finite bipartite label-cover games.
* `satisfiedFraction G l r`: the fraction of the edges of `G` that the labellings `l` and `r`
  satisfy.
* `LabelCoverTheory`: the data and specifications of the value of a game, of d-to-d games, of
  2-to-2 constraints and of unique games.
* `dToDGames_wanted`: the label-cover theory.

## Implementation notes

The value of a game with at least one edge is the largest element of the finite set of the
satisfied fractions of all pairs of labellings, when that set is nonempty; otherwise the value is
undefined (`none`). The d-to-d property and the 2-to-2 property are defined by the formulas their
specifications give. For the unique games, with the right vertices numbered after the left ones,
the list encoding `IsUniqueGame` carries on each edge the list of the values of the bijection
whose graph is the edge's relation, and a permutation list of length `n` is the list of the
values of a bijection of `Fin n`.

The construction `dToDGames_wanted` keeps the full name of the statement it realizes, hence
`nolint defsWithUnderscore` on it.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.DToDGames

open MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

/-- A finite bipartite label-cover game. Edge indices distinguish parallel edges;
`left` and `right` take values in separate vertex sides, and each edge carries
an arbitrary relation between the two finite label sets. -/
structure LabelCoverGame (U V L R : ℕ) where
  edgeCount : ℕ
  left : Fin edgeCount → Fin U
  right : Fin edgeCount → Fin V
  constraint : Fin edgeCount → Set (Fin L × Fin R)

-- The docstring of `LabelCoverGame` describes its fields.
attribute [nolint docBlame] LabelCoverGame.edgeCount LabelCoverGame.left LabelCoverGame.right
  LabelCoverGame.constraint

/-- The fraction of edges satisfied by two labellings, counting edge indices.
For an empty edge set this rational quotient is zero. -/
noncomputable def satisfiedFraction {U V L R : ℕ} (G : LabelCoverGame U V L R)
    (l : Fin U → Fin L) (r : Fin V → Fin R) : ℚ :=
  (Nat.card {e : Fin G.edgeCount // (l (G.left e), r (G.right e)) ∈ G.constraint e} : ℚ) /
    (G.edgeCount : ℚ)

/-- Data and specifications for label-cover values and the d-to-d refinements.
The value is undefined exactly when there are no edges or no labellings. -/
structure LabelCoverTheory where
  value : ∀ {U V L R : ℕ}, LabelCoverGame U V L R → Option ℚ
  isDToD : ∀ {U V L R : ℕ}, ℕ → LabelCoverGame U V L R → Prop
  isTwoToTwo : ∀ m : ℕ, Set (Fin (2 * m) × Fin (2 * m)) → Prop
  value_spec : ∀ {U V L R : ℕ} (G : LabelCoverGame U V L R) (q : ℚ),
    value G = some q ↔ 0 < G.edgeCount ∧
      IsGreatest {s : ℚ | ∃ (l : Fin U → Fin L) (r : Fin V → Fin R),
        satisfiedFraction G l r = s} q
  dToD_spec : ∀ {U V L R : ℕ} (d : ℕ) (G : LabelCoverGame U V L R),
    isDToD d G ↔ L = R ∧
      (∀ (e : Fin G.edgeCount) (a : Fin L),
        Nat.card {b : Fin R // (a, b) ∈ G.constraint e} ≤ d) ∧
      (∀ (e : Fin G.edgeCount) (b : Fin R),
        Nat.card {a : Fin L // (a, b) ∈ G.constraint e} ≤ d)
  twoToTwo_spec : ∀ (m : ℕ) (Φ : Set (Fin (2 * m) × Fin (2 * m))),
    isTwoToTwo m Φ ↔
      ∃ (leftPairs : Fin (2 * m) ≃ Fin m × Fin 2)
        (rightPairs : Fin (2 * m) ≃ Fin m × Fin 2) (matching : Equiv.Perm (Fin m)),
        ∀ a b : Fin (2 * m), (a, b) ∈ Φ ↔
          matching (leftPairs a).1 = (rightPairs b).1
  unique_spec : ∀ {U V n : ℕ} (G : LabelCoverGame U V n n),
    (∃ p : Fin G.edgeCount → List ℕ,
      IsUniqueGame n (U + V)
        (List.ofFn fun e : Fin G.edgeCount =>
          ((G.left e).val, U + (G.right e).val, p e)) ∧
      ∀ (e : Fin G.edgeCount) (a b : Fin n),
        (a, b) ∈ G.constraint e ↔ (p e).getD a.val 0 = b.val) ↔
      isDToD 1 G ∧ ∀ e : Fin G.edgeCount, ∃ π : Equiv.Perm (Fin n),
        ∀ a b : Fin n, (a, b) ∈ G.constraint e ↔ π a = b

-- The docstring of `LabelCoverTheory` describes its fields.
attribute [nolint docBlame] LabelCoverTheory.value LabelCoverTheory.isDToD
  LabelCoverTheory.isTwoToTwo

/-! ### Lemmas for the construction -/

-- The guarded largest element of a finite set of rationals is `q` exactly when the guard holds
-- and `q` is the greatest element of the set.
private theorem dite_max'_eq_some_iff {P : Prop} [Decidable P] (S : Finset ℚ) (q : ℚ) :
    (if h : P ∧ S.Nonempty then some (S.max' h.2) else none) = some q ↔
      P ∧ IsGreatest (S : Set ℚ) q := by
  split_ifs with h
  · refine ⟨fun hq => ⟨h.1, ?_⟩, fun hq => ?_⟩
    · cases Option.some.inj hq
      exact S.isGreatest_max' h.2
    · exact congrArg some ((S.isGreatest_max' h.2).unique hq.2)
  · exact ⟨fun hq => absurd hq (by simp), fun hq => absurd ⟨hq.1, ⟨q, hq.2.1⟩⟩ h⟩

-- The satisfied fractions of all pairs of labellings form the image of a finite set.
private theorem setOf_satisfiedFraction {U V L R : ℕ} (G : LabelCoverGame U V L R) :
    {s : ℚ | ∃ (l : Fin U → Fin L) (r : Fin V → Fin R), satisfiedFraction G l r = s} =
      ((Finset.univ : Finset ((Fin U → Fin L) × (Fin V → Fin R))).image
        fun lr => satisfiedFraction G lr.1 lr.2 : Set ℚ) := by
  ext s
  simp

-- A relation that is the graph of a bijection has all left and right degrees equal to one.
private theorem card_eq_one_of_graph {n : ℕ} (Φ : Set (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ a b : Fin n, (a, b) ∈ Φ ↔ π a = b) :
    (∀ a : Fin n, Nat.card {b : Fin n // (a, b) ∈ Φ} = 1) ∧
      ∀ b : Fin n, Nat.card {a : Fin n // (a, b) ∈ Φ} = 1 := by
  refine ⟨fun a => Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨π a, (hπ a _).2 rfl⟩⟩⟩,
    fun b => Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext (π.injective ?_)⟩,
        ⟨⟨π.symm b, (hπ _ b).2 (π.apply_symm_apply b)⟩⟩⟩⟩
  · rw [← (hπ a x).1 x.2, ← (hπ a y).1 y.2]
  · rw [(hπ x b).1 x.2, (hπ y b).1 y.2]

-- The list of the values of a bijection of `Fin n` is a permutation list of length `n`.
private theorem ofFn_perm_props {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (List.ofFn fun a : Fin n => (π a).val).length = n ∧
      (∀ x ∈ List.ofFn fun a : Fin n => (π a).val, x < n) ∧
      (List.ofFn fun a : Fin n => (π a).val).Nodup ∧
      ∀ a : Fin n, (List.ofFn fun a : Fin n => (π a).val).getD a.val 0 = (π a).val := by
  refine ⟨List.length_ofFn, fun x hx => ?_, ?_, fun a => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (π i).isLt
  · exact List.nodup_ofFn.2 (Fin.val_injective.comp π.injective)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn]

-- A permutation list of length `n` is the list of the values of a bijection of `Fin n`.
private theorem exists_perm_of_list {n : ℕ} {p : List ℕ} (hlen : p.length = n)
    (hlt : ∀ x ∈ p, x < n) (hnd : p.Nodup) :
    ∃ π : Equiv.Perm (Fin n), ∀ a : Fin n, p.getD a.val 0 = (π a).val := by
  let f : Fin n → Fin n := fun a =>
    ⟨p[a.val]'(hlen ▸ a.isLt), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := fun a b hab =>
    Fin.ext ((hnd.getElem_inj_iff).1 (congrArg Fin.val hab))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun a => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ a.isLt), Option.getD_some]
  rfl

-- The unique-game specification, with the d-to-d predicate unfolded at `d = 1`.
private theorem unique_spec_aux {U V n : ℕ} (G : LabelCoverGame U V n n) :
    (∃ p : Fin G.edgeCount → List ℕ,
      IsUniqueGame n (U + V)
        (List.ofFn fun e : Fin G.edgeCount =>
          ((G.left e).val, U + (G.right e).val, p e)) ∧
      ∀ (e : Fin G.edgeCount) (a b : Fin n),
        (a, b) ∈ G.constraint e ↔ (p e).getD a.val 0 = b.val) ↔
      (n = n ∧
        (∀ (e : Fin G.edgeCount) (a : Fin n),
          Nat.card {b : Fin n // (a, b) ∈ G.constraint e} ≤ 1) ∧
        (∀ (e : Fin G.edgeCount) (b : Fin n),
          Nat.card {a : Fin n // (a, b) ∈ G.constraint e} ≤ 1)) ∧
      ∀ e : Fin G.edgeCount, ∃ π : Equiv.Perm (Fin n),
        ∀ a b : Fin n, (a, b) ∈ G.constraint e ↔ π a = b := by
  constructor
  · rintro ⟨p, hU, hrel⟩
    have hperm : ∀ e : Fin G.edgeCount, ∃ π : Equiv.Perm (Fin n),
        ∀ a b : Fin n, (a, b) ∈ G.constraint e ↔ π a = b := by
      intro e
      have he := List.forall_mem_ofFn_iff.1 hU e
      obtain ⟨π, hπ⟩ := exists_perm_of_list he.2.2.1 he.2.2.2.1 he.2.2.2.2
      exact ⟨π, fun a b => by rw [hrel, hπ, Fin.val_inj]⟩
    refine ⟨⟨rfl, fun e a => ?_, fun e b => ?_⟩, hperm⟩
    · obtain ⟨π, hπ⟩ := hperm e
      exact ((card_eq_one_of_graph _ π hπ).1 a).le
    · obtain ⟨π, hπ⟩ := hperm e
      exact ((card_eq_one_of_graph _ π hπ).2 b).le
  · rintro ⟨-, hperm⟩
    choose π hπ using hperm
    refine ⟨fun e => List.ofFn fun a : Fin n => (π e a).val,
      List.forall_mem_ofFn_iff.2 fun e => ⟨?_, ?_, (ofFn_perm_props (π e)).1,
        (ofFn_perm_props (π e)).2.1, (ofFn_perm_props (π e)).2.2.1⟩, fun e a b => ?_⟩
    · have := (G.left e).isLt
      dsimp only
      omega
    · have := (G.right e).isLt
      dsimp only
      omega
    · rw [hπ, (ofFn_perm_props (π e)).2.2.2, Fin.val_inj]

/-- **d-to-d games and 2-to-2 constraints.** Construct the label-cover theory
for finite bipartite games: its value is the maximum fraction of edges
satisfied by independent left and right labellings; a d-to-d game has equal
label-set sizes and every constraint has both degrees at most d; a 2-to-2
constraint consists of complete connections between perfectly matched pairs
of labels. The pair equivalences enumerate each partition into m pairs, and
`matching` gives its perfect matching, so the relation is precisely a disjoint
union of m copies of K₂,₂. The unique-game refinement is the 1-to-1 case
with permutation constraints, identified with the existing `IsUniqueGame`
encoding by placing the right vertices after the left vertices.

Finiteness is the source's finite game setting. For nonempty edge sets and
nonempty labelling spaces the value is rational and defined; `none` explicitly
extends the specification to empty games or absent labellings, where the
source's maximum satisfied fraction is undefined.

Sources: S. Khot, "On the power of unique 2-prover 1-round games", STOC (2002);
S. Khot, D. Minzer, M. Safra, "On independent sets, 2-to-2 games, and Grassmann
graphs", STOC (2017), ECCC TR16-124,
https://eccc.weizmann.ac.il/report/2016/124/. -/
@[nolint defsWithUnderscore]
noncomputable def dToDGames_wanted : LabelCoverTheory where
  value {U V L R} G :=
    let S := (Finset.univ : Finset ((Fin U → Fin L) × (Fin V → Fin R))).image
      fun lr => satisfiedFraction G lr.1 lr.2
    if h : 0 < G.edgeCount ∧ S.Nonempty then some (S.max' h.2) else none
  isDToD {U V L R} d G := L = R ∧
    (∀ (e : Fin G.edgeCount) (a : Fin L),
      Nat.card {b : Fin R // (a, b) ∈ G.constraint e} ≤ d) ∧
    (∀ (e : Fin G.edgeCount) (b : Fin R),
      Nat.card {a : Fin L // (a, b) ∈ G.constraint e} ≤ d)
  isTwoToTwo m Φ :=
    ∃ (leftPairs : Fin (2 * m) ≃ Fin m × Fin 2)
      (rightPairs : Fin (2 * m) ≃ Fin m × Fin 2) (matching : Equiv.Perm (Fin m)),
      ∀ a b : Fin (2 * m), (a, b) ∈ Φ ↔ matching (leftPairs a).1 = (rightPairs b).1
  value_spec G q := by
    rw [setOf_satisfiedFraction]
    exact dite_max'_eq_some_iff _ q
  dToD_spec _ _ := Iff.rfl
  twoToTwo_spec _ _ := Iff.rfl
  unique_spec G := by
    exact unique_spec_aux G

end MetaMathlibExt.Complexity.KeyTheorems.DToDGames
