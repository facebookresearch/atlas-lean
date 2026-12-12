/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.VertexTransitiveFractional
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum

open Finset SimpleGraph MetaMathlibExt

private lemma trans_cycle (n : ℕ) : (cycleGraph (n + 2)).IsVertexTransitive := by
  intro u v
  let shift := Equiv.addRight (v - u)
  refine ⟨{ toEquiv := shift, map_rel_iff' := ?_ }, ?_⟩
  · intro a b; simp [cycleGraph_adj, shift]
  · change u + (v - u) = v; abel

private abbrev independent {V} (G : SimpleGraph V) (s : Finset V) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬G.Adj x y

private lemma alpha {V} [Fintype V] {G : SimpleGraph V} (s : Finset V) (k : ℕ)
    (is : independent G s) (size : s.card = k) (ub : ∀ t : Finset V, independent G t → t.card ≤ k) :
    G.indepNum = k := by
  obtain ⟨t, ht⟩ := G.maximumIndepSet_exists
  exact ((G.maximumIndepSet_card_eq_indepNum _ ht).symm.trans_le (ub t ht.1)).antisymm
    (size ▸ (show G.IsIndepSet s from is).card_le_indepNum)

private lemma pentagon : (cycleGraph 5).indepNum = 2 :=
  alpha {0, 2} 2 (by decide +kernel) (by decide) (by decide +kernel)
private lemma heptagon : (cycleGraph 7).indepNum = 3 :=
  alpha {0, 2, 4} 3 (by decide +kernel) (by decide) (by decide +kernel)

-- A nonintegral optimum, with *both* the primal and dual certificates. No singleton
-- receives any mass in the regular coloring provided by the theorem.
example : (cycleGraph 5).fracChromaticNumber = 5 / 2 ∧ (cycleGraph 5).fracCliqueNumber = 5 / 2 ∧
    ∃ f : FracColouring (cycleGraph 5), f.IsRegular ∧ f.weight = 5 / 2 ∧ f.w {0} = 0 := by
  have trans : (cycleGraph 5).IsVertexTransitive := trans_cycle 3
  obtain ⟨a, b, ⟨f, reg, weight, support⟩, _⟩ := trans.fractional_optima
  norm_num [pentagon] at a b weight
  refine ⟨a, b, f, reg, weight, ?_⟩
  by_contra non; have h := (support {0}).mp non
  have := (cycleGraph 5).maximumIndepSet_card_eq_indepNum _ h; simp [pentagon] at this

-- Both odd cycles are 3-colorable, but the independence ratios obstruct this direction.
example : ¬Nonempty (cycleGraph 5 →g cycleGraph 7) := by
  rintro ⟨f⟩; have trans : (cycleGraph 7).IsVertexTransitive := trans_cycle 5
  have h := (trans.no_homomorphism f).1
  norm_num [pentagon, heptagon] at h

-- P₃ maps its center to 0 and its two leaves to 1 in K₂. Both singletons are maximum
-- in the target. Only one has a maximum preimage: checking just one would miss strictness.
private abbrev P := fromRel (fun x _ : Fin 3 => x = 0)
private def collapse : P →g (⊤ : SimpleGraph (Fin 2)) where
  toFun x := if x = 0 then 0 else 1
  map_rel' := by
    intro x y h; exact (by decide +kernel : ∀ x y : Fin 3, P.Adj x y →
      (if x = 0 then (0 : Fin 2) else 1) ≠ (if y = 0 then 0 else 1)) x y h

example : Fintype.card (Fin 3) * (⊤ : SimpleGraph (Fin 2)).indepNum <
    Fintype.card (Fin 2) * P.indepNum ∧
    (univ.filter fun x => collapse x = 0).card = 1 ∧
    (univ.filter fun x => collapse x = 1).card = 2 := by
  have p : P.indepNum = 2 := alpha {1, 2} 2 (by decide) (by decide) (by decide +kernel)
  have t : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := alpha {0} 1 (by decide) (by decide) (by decide)
  rw [p, t]; decide +kernel

-- Rotating the independent pair {0,2} of C₅ yields the optimal (5,2)-Kneser coloring.
example : Nonempty (cycleGraph 5 →g MetaMathlibExt.kneserGraph 5 2) := by
  let : Fintype (Multiplicative (Fin 5)) := inferInstanceAs (Fintype (Fin 5))
  let : MulAction (Multiplicative (Fin 5)) (Fin 5) := {
    smul := fun g x => g.toAdd + x
    one_smul := fun x => zero_add x
    mul_smul := fun g h x => add_assoc g.toAdd h.toAdd x }
  have trans (x y : Fin 5) : ∃ g : Multiplicative (Fin 5), g • x = y :=
    ⟨Multiplicative.ofAdd (y - x), sub_add_cancel ..⟩
  have preserve (g : Multiplicative (Fin 5)) {x y : Fin 5} (adj : (cycleGraph 5).Adj x y) :
      (cycleGraph 5).Adj (g • x) (g • y) := by
    change (cycleGraph 5).Adj (g.toAdd + x) (g.toAdd + y); simpa [cycleGraph_adj] using adj
  obtain ⟨b, _, eq, hom⟩ := exists_kneser_hom_of_transitive_action trans preserve
    (S := {0, 2}) (by decide) (by decide : independent (cycleGraph 5) {0, 2})
  have five : Fintype.card (Multiplicative (Fin 5)) = 5 := by decide
  rw [five] at eq hom; norm_num at eq; have : b = 2 := by omega
  exact this ▸ hom

-- P₄ → K₂ has two vertices in each fiber. Equality of the ratios forces every maximum
-- target independent set to pull back to a maximum source independent set.
private abbrev path4 := fromRel (fun x y : Fin 4 => x.val + 1 = y.val)
private def bip : path4 →g (⊤ : SimpleGraph (Fin 2)) where
  toFun x := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
  map_rel' := by
    intro x y h; exact (by decide +kernel : ∀ x y : Fin 4, path4.Adj x y →
      (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠ ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩) x y h

example : ∀ s : Finset (Fin 2), (⊤ : SimpleGraph (Fin 2)).IsMaximumIndepSet s →
    path4.IsMaximumIndepSet (univ.filter fun x => bip x ∈ s) := by
  have topTrans : (⊤ : SimpleGraph (Fin 2)).IsVertexTransitive := by
    rw [← cycleGraph_two_eq_top]; exact trans_cycle 0
  have p : path4.indepNum = 2 := alpha {0, 2} 2 (by decide) (by decide) (by decide +kernel)
  have t : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := alpha {0} 1 (by decide) (by decide) (by decide)
  apply (topTrans.no_homomorphism bip).2.mp; rw [p, t]; decide
