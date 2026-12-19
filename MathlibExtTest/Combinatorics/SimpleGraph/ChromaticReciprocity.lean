/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChromaticReciprocity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open SimpleGraph Finset Polynomial

-- Compute the four-cycle polynomial independently. Fix the colors a,b on the two
-- nonadjacent left vertices. Each right vertex has q-1 choices if a=b and q-2 otherwise.
private abbrev square := completeBipartiteGraph Bool Bool
private instance : DecidableRel square.Adj := fun x y => by
  cases x <;> cases y
  · exact isFalse (by simp)
  · exact isTrue (by simp)
  · exact isTrue (by simp)
  · exact isFalse (by simp)

private abbrev available {q : ℕ} (a b : Fin q) := ({a, b} : Finset (Fin q))ᶜ

private def squareColorings (q : ℕ) : square.Coloring (Fin q) ≃
    Σ a : Fin q, Σ b : Fin q, Bool → available a b where
  toFun c := ⟨c (.inl false), c (.inl true), fun d => ⟨c (.inr d), by
    have a := c.valid (show square.Adj (.inr d) (.inl false) by simp)
    have b := c.valid (show square.Adj (.inr d) (.inl true) by simp)
    simp [available, a, b]⟩⟩
  invFun := fun ⟨a, b, f⟩ => Coloring.mk
    (Sum.elim (fun d => if d then b else a) (fun d => (f d).val))
    (by
      have miss (d) : (f d).val ≠ a ∧ (f d).val ≠ b := by simpa [available] using (f d).prop
      rintro (x | x) (y | y) adj
      · simp at adj
      · cases x; exact (miss y).1.symm; exact (miss y).2.symm
      · cases y; exact (miss x).1; exact (miss x).2
      · simp at adj)
  left_inv c := by ext (b | d); cases b <;> rfl; rfl
  right_inv := fun ⟨a, b, f⟩ => by rfl

private lemma squareCount (q : ℕ) : Nat.card (square.Coloring (Fin q)) =
    q * ((q - 1)^2 + (q - 1) * (q - 2)^2) := by
  rw [Nat.card_congr (squareColorings q), Nat.card_sigma]
  have row (a : Fin q) : Nat.card (Σ b : Fin q, Bool → available a b) =
      (q - 1)^2 + (q - 1) * (q - 2)^2 := by
    rw [Nat.card_sigma, ← sum_erase_add _ _ (mem_univ a)]
    have cnt (b : Fin q) : Nat.card (Bool → available a b) = (q - ({a, b} : Finset _).card)^2 := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe, card_compl, Fintype.card_fin]
      simp
    have diag : ({a, a} : Finset (Fin q)).card = 1 := by simp
    rw [cnt a, diag]
    have off : ∀ b ∈ (univ.erase a), Nat.card (Bool → available a b) = (q - 2)^2 := by
      intro b hb; rw [cnt]; simp [card_pair (mem_erase.mp hb).1.symm]
    rw [sum_congr rfl off, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_id, add_comm]
  simp only [row, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_id]

private noncomputable abbrev squarePoly : ℤ[X] := (X - 1)^4 + X - 1
private lemma squareEval (q : ℕ) :
    squarePoly.eval (q : ℤ) = Nat.card (square.Coloring (Fin q)) := by
  rw [squareCount]; simp only [squarePoly, eval_sub, eval_add, eval_pow, eval_one, eval_X]
  rcases q with _ | _ | q
  · norm_num
  · norm_num
  · simp only [Nat.add_one_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_one]; push_cast; ring

-- The ordinary chromatic polynomial comes with an evaluation formula using Fintype.card.
-- Accept that interface directly and test it below on the independently counted four-cycle.
open Classical in
private theorem reciprocity_of_eval_chromaticPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℤ[X]) (evalχ : ∀ m : ℕ, χ.eval (m : ℤ) = Fintype.card (G.Coloring (Fin m))) (q : ℕ) :
    (-1 : ℤ) ^ Fintype.card V * χ.eval (-(q : ℤ)) = Nat.card (G.CompatibleColoringPairs q) :=
  chromatic_reciprocity χ (fun m _ => by
    simpa only [Nat.card_eq_fintype_card] using evalχ m) q

example : Nat.card (square.Coloring (Fin 2)) = 2 ∧ Nat.card square.AcyclicOrientation = 14 ∧
    Nat.card (square.CompatibleColoringPairs 2) = 78 := by
  refine ⟨squareCount 2, ?_, ?_⟩
  · have h := chromatic_eval_neg_one squarePoly (fun m _ => squareEval m)
    norm_num [squarePoly, Fintype.card_sum] at h; exact_mod_cast h.symm
  · have h := reciprocity_of_eval_chromaticPolynomial square squarePoly (fun m => by
      simpa only [Nat.card_eq_fintype_card] using squareEval m) 2
    norm_num [squarePoly, Fintype.card_sum] at h; exact_mod_cast h.symm

-- In a proper fixed coloring every arc must point to the larger color. In particular
-- the two alternating colorings of the square each contribute just one pair, not 14.
example : ∃ c : square.Coloring (Fin 2),
    Nat.card {o : square.AcyclicOrientation // ∀ ⦃x y⦄, o.val.Adj x y → c x ≤ c y} = 1 := by
  let c : square.Coloring (Fin 2) := Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) (by
    rintro (_ | _) (_ | _) h <;> simp_all)
  exact ⟨c, card_compatible_orientations_of_proper c⟩

-- Color left/right false by 0, left/right true by 1. Each of the two induced color
-- classes now contains a single edge. The choices on them really are independent.
private def stripes : Bool ⊕ Bool → Fin 2 := Sum.elim (fun b => if b then 1 else 0)
  (fun b => if b then 1 else 0)

private def completeColors {V : Type*} (q : ℕ) :
    (⊤ : SimpleGraph V).Coloring (Fin q) ≃ (V ↪ Fin q) where
  toFun c := ⟨c, fun _ _ eq => by_contra (fun ne => c.valid ((top_adj ..).mpr ne) eq)⟩
  invFun f := Coloring.mk f (fun h => f.injective.ne h.ne)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma oneEdge {V : Type*} [Fintype V] (size : Fintype.card V = 2) :
    Nat.card (⊤ : SimpleGraph V).AcyclicOrientation = 2 := by
  classical
  have positive (q : ℕ) (hq : 0 < q) : (X * (X - 1) : ℤ[X]).eval (q : ℤ) =
      Nat.card ((⊤ : SimpleGraph V).Coloring (Fin q)) := by
    rw [Nat.card_congr (completeColors q), Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      size, Fintype.card_fin]
    cases q with
    | zero => omega
    | succ q => simp [Nat.descFactorial_succ]; ring
  have count := chromatic_eval_neg_one (X * (X - 1)) positive
  norm_num [size] at count; exact_mod_cast count.symm

example : Nat.card {o : square.AcyclicOrientation //
    ∀ ⦃x y⦄, o.val.Adj x y → stripes x ≤ stripes y} = 4 := by
  rw [Nat.card_congr (compatibleOrientationsEquiv (G := square) stripes), Nat.card_pi]
  have count (i : Fin 2) : Nat.card (square.induce {v | stripes v = i}).AcyclicOrientation = 2 := by
    have top : square.induce {v | stripes v = i} = ⊤ := by
      ext x y; exact (by decide +kernel : ∀ (i : Fin 2) (x y : {v // stripes v = i}),
        square.Adj x.val y.val ↔ x ≠ y) i x y
    rw [top]; apply oneEdge
    exact (by decide +kernel : ∀ i : Fin 2, Fintype.card {v // stripes v = i} = 2) i
  simp only [count, prod_const, card_univ, Fintype.card_fin]; decide

-- The sign matters on odd orders: the triangle has no proper two-coloring, but
-- has 24 compatible orientation–coloring pairs, the negative of P(-2).
example : Nat.card ((⊤ : SimpleGraph (Fin 3)).CompatibleColoringPairs 2) = 24 := by
  classical
  let T : ℤ[X] := X * (X - 1) * (X - 2)
  have positive (q : ℕ) (_ : 0 < q) : T.eval (q : ℤ) =
      Nat.card ((⊤ : SimpleGraph (Fin 3)).Coloring (Fin q)) := by
    rw [Nat.card_congr (completeColors q), Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
    rcases q with _ | _ | q <;> simp [T, Nat.descFactorial_succ]; ring
  have h := chromatic_reciprocity T positive 2
  norm_num [T] at h; exact_mod_cast h.symm

-- The empty palette distinguishes the graph with no vertices from a nonempty graph.
example : Nat.card ((⊥ : SimpleGraph (Fin 0)).CompatibleColoringPairs 0) = 1 ∧
    Nat.card (square.CompatibleColoringPairs 0) = 0 := by
  have emptyEval (m : ℕ) (_ : 0 < m) : (1 : ℤ[X]).eval (m : ℤ) =
      Nat.card ((⊥ : SimpleGraph (Fin 0)).Coloring (Fin m)) := by
    let : Nonempty ((⊥ : SimpleGraph (Fin 0)).Coloring (Fin m)) := ⟨Coloring.ofIsEmpty⟩
    simp
  have empty := chromatic_reciprocity 1 emptyEval 0
  have nonempty := chromatic_reciprocity squarePoly (fun m _ => squareEval m) 0
  norm_num [squarePoly, Fintype.card_sum] at empty nonempty
  exact ⟨by exact_mod_cast empty.symm, by exact_mod_cast nonempty.symm⟩
