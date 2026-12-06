/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import WantedExt.TheoryOfComputation.UniqueGamesConjectureWanted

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

/-- The fraction of edges satisfied by two labellings, counting edge indices.
The value specification below uses this fraction only for a nonempty edge set. -/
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
def_wanted dToDGames_wanted : LabelCoverTheory

end MetaMathlibExt.Complexity.KeyTheorems.DToDGames
