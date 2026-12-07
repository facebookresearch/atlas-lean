/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.ChineseWall

/-!
# Grants after an access in the Chinese Wall model

Brewer and Nash's Theorem 1, in its prospective form, for the basic Chinese Wall model
`Cslib.Security.AccessControl.ChineseWall.model`: in a history reachable from the all-false
initial history, once a subject has accessed an object `a`, a request by that subject for an
object `b` is granted only if `a` and `b` lie in different conflict-of-interest classes or in the
same company dataset. The conclusion is the simple-security rule (Axiom 2) applied to the request
and the earlier access, so it holds in every history, reachable or not
(`coi_ne_or_company_eq_of_granted`).

## References

* David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, *Proceedings of the
  1989 IEEE Symposium on Security and Privacy*, pp. 206–214 (1989), Annex A, “Basic model”,
  p. 212, Theorem 1 and its proof.
-/

public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Subject Object ConflictClass Dataset : Type*}

-- The simple-security rule for one recorded access, in any history `N`: a grant to `u` for `b`
-- puts `b` in a different conflict-of-interest class from each object `a` in `u`'s row, or in
-- `a`'s company dataset.
theorem coi_ne_or_company_eq_of_granted {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company}
    {N N' : Subject → Object → Bool} {u : Subject} {a b : Object} (ha : N u a = true)
    (hgrant : (model Subject coi company sameClass).2.Tr N (u, b, true) N') :
    coi a ≠ coi b ∨ company a = company b :=
  hgrant.1.mp rfl a ha

/-- **After a Chinese Wall access, a request is granted only in the dataset or across classes.**
Fix labels `coi` and `company` such that objects in the same company dataset belong to the same
conflict-of-interest class, and let the history `N` be reachable from the all-false initial
history along the transitions of the Chinese Wall model `model`, which grant a request exactly
when the simple-security rule (Axiom 2) allows it and leave the history unchanged on a denial.
If `N u a` is true, that is, subject `u` has accessed object `a`, and some transition from `N`
grants a request by `u` for an object `b` (its label is `(u, b, true)`), then `coi a ≠ coi b` or
`company a = company b`. Reachability is not needed for this conclusion: it is the
simple-security rule applied to the request and the earlier access.

Source: David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A,
“Basic model”, p. 212, Theorem 1 and the step of its proof that applies Axiom 2 to the later
grant. -/
theorem coi_ne_or_company_eq_of_canReach_of_granted {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company}
    {N N' : Subject → Object → Bool} {u : Subject} {a b : Object}
    (_hN : (model Subject coi company sameClass).2.CanReach
      (model Subject coi company sameClass).1 N)
    (ha : N u a = true) (hgrant : (model Subject coi company sameClass).2.Tr N (u, b, true) N') :
    coi a ≠ coi b ∨ company a = company b :=
  coi_ne_or_company_eq_of_granted ha hgrant

end Cslib.Security.AccessControl.ChineseWall
