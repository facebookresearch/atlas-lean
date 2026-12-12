/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ConvenienceEnzymeCost
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of reversible rates, orientations and denominator signatures -/

open MetabolicNetwork.SpecificFlux Real

noncomputable section

-- With fixed external product and one variable substrate, this is a signed reversible
-- Michaelis–Menten rate: -(exp(y)-1)/(1+exp(y)). The two denominator terms are 1 and exp(y).
private def reversible : ConvenienceRate ℝ where
  scale := -1
  substrate := LinearMap.id
  product := 0
  equilibrium := 1
  extraTerms := 1
  term i := (⟨1, by norm_num⟩, if i.val = 0 then 0 else LinearMap.id)

private theorem reversible_apply (y : ℝ) :
    reversible.rateAtLog y = -(exp y - 1) / (1 + exp y) := by
  change -1 * (exp y - 1 * exp 0) /
    (∑ i : Fin 2, 1 * exp ((if i.val = 0 then (0 : ℝ →ₗ[ℝ] ℝ) else LinearMap.id) y)) = _
  rw [Fin.sum_univ_two]
  simp

-- The positive flux uses the opposite orientation to the stored negative scale. The compatible
-- domain really is nonempty: at substrate concentration 1/2 the signed rate is positive.
example : Compatible (fun _ : Unit => reversible.rateAtLog (log (1 / 2))) (fun _ => 1) ∧
    ConvexOn ℝ {y | Compatible (fun _ : Unit => reversible.rateAtLog y) (fun _ => 1)}
      (fun y => enzymeCost (fun _ : Unit => reversible.rateAtLog y) (fun _ => 1)) := by
  constructor
  · intro _ _
    rw [reversible_apply, exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  · exact convexOn_enzymeCost_convenience (fun _ : Unit => reversible) (fun _ => 1)

-- The fixed negative flux matches the negative scale. The zeroth series term of the constant
-- denominator monomial already separates every distinct pair of substrate log concentrations.
example : StrictConvexOn ℝ {y | Compatible (fun _ : Unit => reversible.rateAtLog y) (fun _ => -1)}
    (fun y => enzymeCost (fun _ : Unit => reversible.rateAtLog y) (fun _ => -1)) := by
  apply strictConvexOn_enzymeCost_convenience (fun _ : Unit => reversible) (fun _ => -1)
  · intro j _
    norm_num [reversible]
  · intro x _ y _ hxy
    refine ⟨(), by norm_num, 0, 0, by norm_num, ?_⟩
    simpa [reversible] using hxy

namespace MechanismTests

private abbrev Form (I : Type) := (I → ℝ) →ₗ[ℝ] ℝ

private def ofTerms {I : Type} (s p : List (Option I)) (first : Form I) (rest : List (Form I)) :
    ConvenienceRate (I → ℝ) where
  scale := 1
  equilibrium := 1
  substrate := reactantExponent s
  product := reactantExponent p
  extraTerms := rest.length
  term i := (⟨1, by norm_num⟩, (first :: rest)[i.val]'i.isLt)

private theorem occurs {I : Type} {s p : List (Option I)} {first L : Form I} {rest : List (Form I)}
    (h : L ∈ first :: rest) : ∃ i, ((ofTerms s p first rest).term i).2 = L := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h
  exact ⟨⟨n, hn⟩, he⟩

-- A denominator with every substrate and product subproduct includes, in particular, the
-- ordered prefix/suffix terms. The extra reversed sublists simply repeat positive terms.
private def subproductLaw {I : Type} (s p : List (Option I)) : ConvenienceRate (I → ℝ) :=
  ofTerms s p 0 ((s.sublists ++ p.sublists ++ p.reverse.sublists).map reactantExponent)

private theorem subproduct_mem {I : Type} {s p w : List (Option I)}
    (h : w.Sublist s ∨ w.Sublist p ∨ w.Sublist p.reverse) :
    ∃ i, ((subproductLaw s p).term i).2 = reactantExponent w := by
  apply occurs
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  simpa only [List.mem_append, List.mem_sublists, or_assoc] using h

example {I : Type} (s p : List (Option I)) :
    (subproductLaw s p).HasFamilyTerms .ordered s p ∧
    (subproductLaw s p).HasFamilyTerms .thorellChance s p ∧
    (subproductLaw s p).HasFamilyTerms .rapidEquilibriumRandom s p := by
  have pref (n : ℕ) := subproduct_mem (s := s) (p := p) (Or.inl (List.take_sublist n s))
  have suff (n : ℕ) := subproduct_mem (s := s) (p := p) (Or.inr (Or.inr (List.take_sublist n _)))
  have hk : 0 < (subproductLaw s p).equilibrium := by norm_num [subproductLaw, ofTerms]
  exact ⟨⟨rfl, rfl, hk, pref, suff⟩, ⟨rfl, rfl, hk, pref, suff⟩,
    ⟨rfl, rfl, hk, fun _ h => subproduct_mem (Or.inl h),
      fun _ h => subproduct_mem (Or.inr (Or.inl h))⟩⟩

example {I : Type} (a b : Option I) :
    (ofTerms [a] [b] 0 [reactantCoordinate a, reactantCoordinate b]).HasFamilyTerms
      .michaelisMenten [a] [b] := by
  exact ⟨rfl, rfl, by norm_num [ofTerms], a, b, rfl, rfl,
    occurs (by simp), occurs (by simp), occurs (by simp)⟩

-- Bi-bi ping-pong has no constant denominator term. All four concentrations vary independently.
private abbrev subs : List (Option (Fin 4)) := [some 0, some 1]
private abbrev prods : List (Option (Fin 4)) := [some 2, some 3]
private def subOmit (i : Fin 4) := reactantExponent subs - reactantCoordinate (some i)
private def prodOmit (i : Fin 4) := reactantExponent prods - reactantCoordinate (some i)
private def ping : ConvenienceRate (Fin 4 → ℝ) :=
  ofTerms subs prods (subOmit 0) [subOmit 1, prodOmit 2, prodOmit 3]

private theorem ping_signature : ping.HasFamilyTerms .pingPong subs prods := by
  refine ⟨rfl, rfl, by norm_num [ping, ofTerms], by decide, rfl, ?_, ?_⟩
  · intro a ha
    simp only [subs, List.mem_cons, List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact occurs (L := subOmit 0) (by simp)
    · exact occurs (L := subOmit 1) (by simp)
  · intro a ha
    simp only [prods, List.mem_cons, List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact occurs (L := prodOmit 2) (by simp)
    · exact occurs (L := prodOmit 3) (by simp)

example : StrictConvexOn ℝ {y | Compatible (fun _ : Unit => ping.rateAtLog y) (fun _ => -1)}
    (fun y => enzymeCost (fun _ : Unit => ping.rateAtLog y) (fun _ => -1)) := by
  apply strictConvexOn_enzymeCost_reversibleFamilies (fun _ : Unit => ping) (fun _ => -1)
    (fun _ => .pingPong) (fun _ => subs) (fun _ => prods) (fun _ _ => ping_signature)
  intro i
  refine ⟨(), by norm_num, ?_⟩
  fin_cases i <;> simp [subs, prods]

end MechanismTests
