/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.NeighborhoodTwists
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph SimpleGraph.NeighborhoodReconstruction Equiv Finset

private abbrev C := cycleGraph 6
private def antipode : Perm (Fin 6) where
  toFun x := x + 3
  invFun x := x + 3
  left_inv := by decide +kernel
  right_inv := by decide +kernel
private def anti : Admissible C := ⟨antipode, by unfold Anti TwoFold; decide +kernel⟩
private abbrev T := twist C anti
private instance : DecidableRel T.Adj :=
  fun x y => inferInstanceAs (Decidable (C.Adj x (antipode.symm y)))

-- The antipodal twist of the hexagon consists of the two parity triangles.
example : ∀ x y : Fin 6, T.Adj x y ↔ x ≠ y ∧ x.val % 2 = y.val % 2 := by decide +kernel
example : deck C = deck T := (deck_eq_iff ..).mpr ⟨anti, rfl⟩
example : Nonempty (C.bipartiteDoubleCover ≃g T.bipartiteDoubleCover) := by
  apply (double_cover_iff ..).mpr; apply (twoFold_iff_twist ..).mpr; exact ⟨anti, ⟨Iso.refl⟩⟩
example : ¬Nonempty (C ≃g T) := by
  have triangleFree : ∀ x y z : Fin 6, C.Adj x y → C.Adj y z → ¬C.Adj z x := by decide +kernel
  rintro ⟨f⟩; apply triangleFree (f.symm 0) (f.symm 2) (f.symm 4)
  · exact f.symm.map_adj_iff.mpr (by decide +kernel : T.Adj 0 2)
  · exact f.symm.map_adj_iff.mpr (by decide +kernel : T.Adj 2 4)
  · exact f.symm.map_adj_iff.mpr (by decide +kernel : T.Adj 4 0)

-- Exhaustive count of labeled realizations, not just the two examples up to isomorphism.
private lemma noTwins : Function.Injective C.neighborSet := by
  have test : ∀ x y : Fin 6, (∀ j, C.Adj x j ↔ C.Adj y j) → x = y := by decide +kernel
  intro x y eq; exact test x y (Set.ext_iff.mp eq)
example : Nat.card (Realizations C) = 7 := by rw [twin_free_count C noTwins]; decide +kernel

-- All six permutations of the three leaves realize the very same labeled claw.
private abbrev S := starGraph (0 : Fin 4)
example : (candidates S).card = 6 := by decide +kernel
example {J : SimpleGraph (Fin 4)} (eq : deck S = deck J) : J = S := by
  obtain ⟨p, rfl⟩ := (deck_eq_iff ..).mp eq; apply (twist_eq_self_iff ..).mpr
  have fixes : p.val 0 = 0 := by
    by_contra bad; exact p.prop.2 0 (by simp [starGraph_adj, Ne.symm bad])
  intro x; ext y; change S.Adj (p.val x) y ↔ S.Adj x y
  by_cases root : x = 0
  · subst x; rw [fixes]
  · have off : p.val x ≠ 0 := fun hit => root (p.val.injective (hit.trans fixes.symm))
    by_cases dst : y = 0 <;> simp [starGraph_adj, root, off, dst]

-- The edge swap is anti on K₂ but would make loops: it is correctly rejected.
example : (candidates (⊤ : SimpleGraph Bool)).card = 1 := by decide +kernel

-- The edge hypothesis cannot be dropped: an edgeless factor erases every adjacency.
example : let emptyG := (⊥ : SimpleGraph Bool)
    let fullG := (⊤ : SimpleGraph Bool)
    let factor := (⊥ : SimpleGraph Unit)
    (emptyG.comap Prod.fst ⊓ factor.comap Prod.snd) =
        (fullG.comap Prod.fst ⊓ factor.comap Prod.snd) ∧
      ¬ ∃ p q : Bool ≃ Bool, TwoFold emptyG fullG p q := by
  intro emptyG fullG factor
  constructor
  · ext a b; simp [emptyG, fullG, factor]
  · rintro ⟨p, q, h⟩
    exact (h (p.symm false) (q.symm true)).mpr (by simp [fullG])
