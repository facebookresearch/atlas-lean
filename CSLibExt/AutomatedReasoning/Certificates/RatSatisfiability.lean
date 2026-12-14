/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.Certificates.RupRat

/-!
# Adding a RAT clause preserves satisfiability

A RUP clause is implied: an assignment satisfying `F` and falsifying `C` satisfies `F` together
with the negated units of `C`, against the soundness of unit propagation. If `C` is RAT on `p`
with respect to `F` and a model of `F` falsifies `C`, making `p` true gives a model of `F` and
`C`: a clause of `F` made false would contain `p̄`, and its resolvent with `C`, a RUP clause and
hence true in the original model, supplies one of its other literals, still true.

Source: B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, "Simulating strong practical
proof systems with extended resolution", *Journal of Automated Reasoning* 64:1247–1267, 2020,
Section 3.2: the statement after Example 1 (with its proof idea).
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation

/-- A RUP clause is true in every model of the formula. -/
private theorem satisfies_of_isRUP {F : CNF} {C : CNFClause} (h : F.IsRUP C) {v : Nat → Bool}
    (hv : ∀ D ∈ F, ∃ (x : Nat) (b : Bool), (x, b) ∈ D ∧ v x = b) :
    ∃ l ∈ C, v l.1 = l.2 := by
  by_contra hC
  push Not at hC
  refine not_cnfSat_of_upConflict h ⟨v, fun D hD => ?_⟩
  rcases List.mem_append.mp hD with hD | hD
  · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    obtain ⟨x, b, hxb, hvx⟩ := hv E hE
    exact ⟨x, b, List.mem_dedup.mpr hxb, hvx⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hD
    refine ⟨l.1, !l.2, List.mem_singleton_self _, ?_⟩
    have := hC l hl
    cases h1 : v l.1 <;> cases h2 : l.2 <;> simp_all

private theorem mem_resolvent_pivot {p l : Nat × Bool} {C D : CNFClause} :
    l ∈ (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C) ↔
      (l ∈ C ∧ l ≠ p) ∨ (l ∈ D ∧ l ≠ (p.1, !p.2)) := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [CNFClause.mem_resolvent, or_comm]

/-- **Adding a RAT clause preserves satisfiability.** If a clause `C` is RAT on its literal `p`
with respect to a CNF formula `F`, then `F` and `F ∧ C` are both satisfiable or both
unsatisfiable.

Source: B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, "Simulating strong practical
proof systems with extended resolution", *Journal of Automated Reasoning* 64:1247–1267, 2020,
Section 3.2: the statement after Example 1. -/
theorem cnfSat_cons_iff_of_isRAT {F : CNF} {C : CNFClause} {p : Nat × Bool} (h : F.IsRAT C p) :
    CNFSat (C :: F) ↔ CNFSat F := by
  classical
  refine ⟨fun ⟨v, hv⟩ => ⟨v, fun D hD => hv D (List.mem_cons_of_mem C hD)⟩, fun ⟨v, hv⟩ => ?_⟩
  obtain ⟨hpC, hres⟩ := h
  by_cases hvC : ∃ l ∈ C, v l.1 = l.2
  · refine ⟨v, fun D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD
    · obtain ⟨l, hl, hvl⟩ := hvC
      exact ⟨l.1, l.2, hl, hvl⟩
    · exact hv D hD
  push Not at hvC
  let v' := Function.update v p.1 p.2
  have hv'p : v' p.1 = p.2 := Function.update_self _ _ _
  have hv'l : ∀ l : Nat × Bool, l.1 ≠ p.1 → v' l.1 = v l.1 := fun l hl =>
    Function.update_of_ne hl _ _
  refine ⟨v', fun D hD => ?_⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · exact ⟨p.1, p.2, hpC, hv'p⟩
  obtain ⟨x, b, hxb, hvx⟩ := hv D hD
  by_cases hx : x = p.1
  · subst hx
    by_cases hb : b = p.2
    · exact ⟨p.1, b, hxb, by rw [hv'p, hb]⟩
    · -- `D` contains `p̄`: its resolvent with `C` is RUP, hence true under `v`.
      have hbp : b = !p.2 := by cases b <;> cases h : p.2 <;> simp_all
      obtain ⟨t, ht, hvt⟩ := satisfies_of_isRUP (hres D hD (hbp ▸ hxb)) hv
      rcases mem_resolvent_pivot.mp ht with ⟨htC, -⟩ | ⟨htD, htne⟩
      · exact absurd hvt (hvC t htC)
      · by_cases ht1 : t.1 = p.1
        · have htp : t = p := by
            obtain ⟨y, c⟩ := t
            obtain ⟨z, d⟩ := p
            simp only at ht1
            subst ht1
            cases c <;> cases d <;> simp_all
          exact ⟨t.1, t.2, htD, by rw [htp, hv'p]⟩
        · exact ⟨t.1, t.2, htD, by rw [hv'l t ht1, hvt]⟩
  · exact ⟨x, b, hxb, by rw [hv'l (x, b) hx, hvx]⟩

end Cslib.Logic.LegacyPL.CNF
