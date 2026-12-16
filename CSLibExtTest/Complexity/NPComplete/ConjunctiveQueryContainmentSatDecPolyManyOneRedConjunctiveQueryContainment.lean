/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment

/-!
# Tests for the SAT reduction to conjunctive query containment

Checks nonidentity homomorphisms, infeasible containment, malformed schemas and heads, and
undecodable inputs. A corollary of the reduction distinguishes satisfiable and unsatisfiable
CNF encodings and malformed SAT input.

Source:
A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational
data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397;
S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995),
Theorem 6.2.10(a).
-/

namespace CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment

open MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
open MetaMathlibExt.BitstringEncoding Cslib.Databases.ConjunctiveQueries
open Cslib.CookLevin

private def positive : ConjunctiveQueryContainmentInstance :=
  (([4], [(0, [4, 5]), (0, [5, 4])]), ([8], [(0, [8, 9])]))

private theorem positive_wellFormed : WellFormed positive := by
  simp [WellFormed, query₁, query₂, positive]

private theorem positive_feasible : ConjunctiveQueryContainmentFeasible positive := by
  rw [ConjunctiveQueryContainmentFeasible, contained_iff_hom]
  refine ⟨fun v => if v = 8 then 4 else 5, ?_⟩
  simp [Hom, query₁, query₂, positive]

private theorem positive_accepted :
    conjunctiveQueryContainmentDec (bitEncode positive) = true := by
  classical
  simp [conjunctiveQueryContainmentDec, positive_wellFormed, positive_feasible]

private def negative : ConjunctiveQueryContainmentInstance :=
  (([], [(0, [0, 1])]), ([], [(0, [2, 2])]))

private theorem negative_wellFormed : WellFormed negative := by
  simp [WellFormed, query₁, query₂, negative]

private theorem negative_infeasible : ¬ ConjunctiveQueryContainmentFeasible negative := by
  rw [ConjunctiveQueryContainmentFeasible, contained_iff_hom]
  rintro ⟨h, _, hb⟩
  have hloop := hb (0, [2, 2]) (by simp [negative, query₂])
  simp only [negative, query₁, List.map_cons, List.map_nil, List.mem_singleton,
    Prod.mk.injEq, List.cons.injEq, and_true] at hloop
  omega

private theorem negative_rejected :
    conjunctiveQueryContainmentDec (bitEncode negative) = false := by
  classical
  simp [conjunctiveQueryContainmentDec, negative_infeasible]

private theorem arity_mismatch_rejected : conjunctiveQueryContainmentDec
    (bitEncode ((([4], [(0, [4, 5])]), ([8, 9], [(0, [8, 9])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp [conjunctiveQueryContainmentDec, WellFormed, query₁, query₂]

private theorem schema_mismatch_rejected : conjunctiveQueryContainmentDec
    (bitEncode ((([4], [(0, [4, 5])]), ([8], [(0, [8])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp [conjunctiveQueryContainmentDec, WellFormed, query₁, query₂]

private theorem first_head_unbound_rejected : conjunctiveQueryContainmentDec
    (bitEncode ((([4], [(0, [5, 6])]), ([8], [(0, [8, 9])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp [conjunctiveQueryContainmentDec, WellFormed, query₁, query₂]

private theorem second_head_unbound_rejected : conjunctiveQueryContainmentDec
    (bitEncode ((([4], [(0, [4, 5])]), ([8], [(0, [9, 10])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp [conjunctiveQueryContainmentDec, WellFormed, query₁, query₂]

private theorem undecodable_rejected : conjunctiveQueryContainmentDec [] = false := rfl

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      conjunctiveQueryContainmentDec (f (encodeCNF satFormula)) = true ∧
      conjunctiveQueryContainmentDec (f (encodeCNF unsatFormula)) = false ∧
      conjunctiveQueryContainmentDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_conjunctiveQueryContainment
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment
