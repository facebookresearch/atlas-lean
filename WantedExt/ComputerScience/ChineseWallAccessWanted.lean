/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.AccessControl.ChineseWall

@[expose] public section

namespace Cslib.Security.AccessControl.ChineseWall

/-- **An earlier access restricts subsequent grants.** Fix conflict-of-interest and company
labels such that objects in the same company dataset belong to the same conflict-of-interest
class. Let `N` be a history reachable from the Chinese Wall model's all-false initial history.
If subject `u` has accessed object `a` in `N` and a request by `u` for object `b` is granted,
then `a` and `b` belong to different conflict-of-interest classes or the same company dataset.
This is a necessary condition for a grant; no finiteness or nonemptiness is required.

Source: David F. C. Brewer and Michael J. Nash, “The Chinese Wall security policy”,
*Proceedings of the 1989 IEEE Symposium on Security and Privacy*, pp. 206–214 (1989),
Annex A, Theorem 1 and its proof, p. 212. -/
theorem_wanted different_class_or_same_dataset_of_granted_transition
    {Subject Object ConflictClass Dataset : Type*}
    {coi : Object → ConflictClass} {company : Object → Dataset}
    (sameClass : coi.FactorsThrough company) {N N' : Subject → Object → Bool}
    {u : Subject} {a b : Object}
    (hreachable : (model Subject coi company sameClass).2.CanReach
      (model Subject coi company sameClass).1 N)
    (haccessed : N u a = true)
    (hgranted : (model Subject coi company sameClass).2.Tr N (u, b, true) N') :
    coi a ≠ coi b ∨ company a = company b

end Cslib.Security.AccessControl.ChineseWall

end
