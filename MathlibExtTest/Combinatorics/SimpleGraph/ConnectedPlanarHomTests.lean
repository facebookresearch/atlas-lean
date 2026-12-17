/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ConnectedPlanarHomTests
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Pi

open SimpleGraph MetaMathlibExt

-- The empty source contributes one homomorphism, even when the target is empty as well.
example {W : Type*} (G : SimpleGraph W) : Nat.card ((⊥ : SimpleGraph (Fin 0)) →g G) = 1 := by
  let K : SimpleGraph (Fin 0) := ⊥
  let : IsEmpty K.ConnectedComponent := ⟨fun C => Fin.elim0 C.out⟩
  rw [Nat.card_congr (K.homEquivPiConnectedComponent G)]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨fun C => isEmptyElim C⟩⟩

universe u

-- A hypothesis about connected tests alone applies to a disconnected test with two isolated
-- vertices. Its homomorphisms count ordered pairs of target vertices, repetitions allowed.

example (G H : FinGraph.{u}) (h : ∀ K : FinGraph.{0}, K.G.IsPlanar → K.G.Connected →
    Nat.card (K.G →g G.G) = Nat.card (K.G →g H.G)) : Nat.card G.V ^ 2 = Nat.card H.V ^ 2 := by
  let K : SimpleGraph (Fin 2) := ⊥
  have hp : K.IsPlanar := Or.inr ⟨fun i => ((i.val : ℝ), 0), fun i j hij => by
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from congrArg Prod.fst hij),
    fun {_ _} he => he.elim, fun {_ _ _ _} he => he.elim⟩
  have he := (FinGraph.planarIsomorphic_iff_connected_tests G H).mpr h 2 K hp
  let e (T : FinGraph.{u}) : (K →g T.G) ≃ (Fin 2 → T.V) :=
    ⟨fun f => f, fun f => ⟨f, fun he => he.elim⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [Nat.card_congr (e G), Nat.card_congr (e H), Nat.card_fun, Nat.card_fin] using he

private def pathThree : FinGraph := ⟨Fin 3, pathGraph 3⟩
private def pathFour : FinGraph := ⟨Fin 4, pathGraph 4⟩
private def claw : FinGraph := ⟨Fin 4, starGraph 0⟩

private lemma planar_pathThree : (pathGraph 3).IsPlanar := by
  let p (v : Fin 3) := ((v.val : ℝ), (0 : ℝ))
  have hi : Function.Injective p := by
    intro u v h
    apply Fin.ext
    have he : (u.val : ℝ) = v.val := congrArg Prod.fst h
    exact_mod_cast he
  refine Or.inr ⟨p, hi, fun {_ _} h => hi.ne h.ne, ?_⟩
  intro a b c d hab hcd hne q hq
  obtain ⟨⟨s, hs, hs', hx, hy⟩, ⟨t, ht, ht', hx', hy'⟩⟩ := hq
  change (pathGraph 3).Adj a b at hab
  change (pathGraph 3).Adj c d at hcd
  rw [pathGraph_adj] at hab hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [p, Set.pair_comm, Prod.ext_iff] at * <;> grind

-- Order and edge counts agree for the path and the claw. The connected planar three-vertex
-- path nevertheless distinguishes them: it counts 10 and 12 ordered walks of length two.
example : ¬pathFour.PlanarIsomorphic claw := by
  intro h
  have hc := (FinGraph.planarIsomorphic_iff_connected_tests pathFour claw).mp h pathThree
    planar_pathThree (connected_pathGraph_add_one 2)
  change Nat.card (pathGraph 3 →g pathGraph 4) =
    Nat.card (pathGraph 3 →g starGraph (0 : Fin 4)) at hc
  let pathDec (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ =>
    decidable_of_iff _ pathGraph_adj.symm
  let := pathDec 3
  let := pathDec 4
  let : DecidableRel (starGraph (0 : Fin 4)).Adj := fun _ _ => decidable_of_iff _ starGraph_adj.symm
  simp only [Nat.card_eq_fintype_card] at hc
  have hP : Fintype.card (pathGraph 3 →g pathGraph 4) = 10 := by decide +kernel
  have hC : Fintype.card (pathGraph 3 →g starGraph (0 : Fin 4)) = 12 := by decide +kernel
  omega
