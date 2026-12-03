/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.ChineseWallAccess

/-!
# At most one company dataset per conflict class in the Chinese Wall model

Brewer and Nash's Theorem 2 for the basic Chinese Wall model
`Cslib.Security.AccessControl.ChineseWall.model`: in every history reachable from the all-false
initial history, any two objects that a subject has accessed in the same conflict-of-interest
class lie in the same company dataset (`company_eq_of_canReach_of_coi_eq`).

The proof is an induction along the run, with reachability carried in the invariant. The initial
history records no access (Axiom 3), and a denial leaves the history unchanged. A grant of an
object `r` to a subject `v` changes no cell but `(v, r)`, which it sets to true, and Theorem 1
(`coi_ne_or_company_eq_of_canReach_of_granted`), applied at the reachable history that the grant
starts from, puts `r` in a different class from each object that `v` has accessed, or in that
object's company dataset.

## References

* David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, *Proceedings of the
  1989 IEEE Symposium on Security and Privacy*, pp. 206–214 (1989), Annex A, “Basic model”,
  p. 212, Theorem 2 and its proof.
-/

public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Subject Object ConflictClass Dataset : Type*}

-- Theorem 2's invariant, together with reachability, is preserved by every transition. A denial
-- leaves the history unchanged. A grant of `r` to `v` changes no cell but `(v, r)`, and Theorem 1,
-- applied at the reachable history `N` that the grant starts from, puts `r` in a different
-- conflict-of-interest class from each object `c` with `N v c` true, or in `c`'s company dataset.
private theorem trInv_canReach_and_company_eq {coi : Object → ConflictClass}
    {company : Object → Dataset} (sameClass : coi.FactorsThrough company) :
    (model Subject coi company sameClass).2.TrInv fun N =>
      (model Subject coi company sameClass).2.CanReach (model Subject coi company sameClass).1 N ∧
        ∀ u a b, N u a = true → N u b = true → coi a = coi b → company a = company b := by
  rintro N μ N' htr ⟨hN, hinv⟩
  refine ⟨hN.trans ⟨[μ], LTS.MTr.single _ htr⟩, ?_⟩
  obtain ⟨v, r, _ | _⟩ := μ
  · obtain ⟨-, rfl⟩ := htr
    exact hinv
  · have ⟨_, _, hrest⟩ := htr
    have hcell : ∀ w c, N' w c = true → N w c = true ∨ (w, c) = (v, r) := by
      intro w c hc
      by_cases hwc : (w, c) = (v, r)
      · exact Or.inr hwc
      · exact Or.inl ((hrest w c hwc).symm.trans hc)
    have hT1 : ∀ c, N v c = true → coi c = coi r → company c = company r := fun c hc hcr =>
      (coi_ne_or_company_eq_of_canReach_of_granted hN hc htr).resolve_left fun hne => hne hcr
    intro u a b ha hb hab
    rcases hcell u a ha with ha' | hua <;> rcases hcell u b hb with hb' | hub
    · exact hinv u a b ha' hb' hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hub
      exact hT1 a ha' hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hua
      exact (hT1 b hb' hab.symm).symm
    · rw [(Prod.mk.inj hua).2, (Prod.mk.inj hub).2]

/-- **At most one company dataset per conflict class in the Chinese Wall model.** Fix labels `coi`
and `company` such that objects in the same company dataset belong to the same conflict-of-interest
class, and let the history `N` be reachable from the all-false initial history (Axiom 3) along the
transitions of the Chinese Wall model `model`. These grant a request exactly when the
simple-security rule (Axiom 2) allows it, as it always does for a subject with no recorded access
(Axiom 4); a grant sets only the requested cell to true, and a denial leaves the history
unchanged. If `N u a` and `N u b` are true, that is, subject `u` has accessed objects `a` and `b`,
and `coi a = coi b`, then `company a = company b`. So in every such history, each subject has
accessed objects of at most one company dataset in each conflict-of-interest class.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Basic model”, p. 212, Theorem 2 and its proof, which starts from the all-false history of
Axiom 3 and confines the later accesses in a class by Theorem 1. -/
theorem company_eq_of_canReach_of_coi_eq {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company}
    {N : Subject → Object → Bool}
    (hN : (model Subject coi company sameClass).2.CanReach
      (model Subject coi company sameClass).1 N)
    {u : Subject} {a b : Object} (ha : N u a = true) (hb : N u b = true) (hab : coi a = coi b) :
    company a = company b :=
  have ⟨μs, hrun⟩ := hN
  (LTS.mtrInv_of_trInv (trInv_canReach_and_company_eq sameClass) _ μs N hrun
    ⟨LTS.CanReach.refl _ _, fun _ _ _ hinit => absurd hinit Bool.false_ne_true⟩).2 u a b ha hb hab

end Cslib.Security.AccessControl.ChineseWall
