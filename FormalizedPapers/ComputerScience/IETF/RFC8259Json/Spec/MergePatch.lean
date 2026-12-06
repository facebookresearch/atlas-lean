/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Pointer

/-!
# JSON Merge Patch (RFC 7396)

`mergePatch target patch` follows the §2 pseudocode. Objects are member lists;
setting a member replaces it in place or appends it, so on objects with
unique names the result is the RFC's object (member order is not significant
in JSON). A member the target lacks is read as `null`, which, like any
non-object, the patch replaces.
-/

namespace Rfc8259Json.Spec.MergePatch

open Pointer

variable {N : Type}

/-- Replaces the member named `k`, or appends it. -/
def setMember (k : List Char) (v : Value N) : List (List Char × Value N) → List (List Char × Value N)
  | [] => [(k, v)]
  | (k', v') :: ms => if k' = k then (k, v) :: ms else (k', v') :: setMember k v ms

/-- Removes the member named `k`, if any. -/
def removeMember (k : List Char) : List (List Char × Value N) → List (List Char × Value N)
  | [] => []
  | (k', v') :: ms => if k' = k then ms else (k', v') :: removeMember k ms

/-- The members of a target: none unless it is an object (§2: "Ignore the
contents and set it to an empty Object"). -/
def targetMembers : Value N → List (List Char × Value N)
  | .obj ms => ms
  | _ => []

mutual
/-- §2 `MergePatch(Target, Patch)`. -/
def mergePatch (t : Value N) : Value N → Value N
  | .obj ps => .obj (mergeMembers (targetMembers t) ps)
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr xs
/-- The loop over the patch's members. -/
def mergeMembers (ms : List (List Char × Value N)) : List (List Char × Value N) → List (List Char × Value N)
  | [] => ms
  | (k, v) :: ps =>
    match v with
    | .null => mergeMembers (removeMember k ms) ps
    | _ => mergeMembers (setMember k (mergePatch ((lookup k ms).getD .null) v) ms) ps
end

/-- A patch that is not an object replaces the target (§2). -/
theorem mergePatch_non_object (t p : Value N) (h : ∀ ps, p ≠ .obj ps) : mergePatch t p = p := by
  cases p with
  | obj ps => exact absurd rfl (h ps)
  | _ => rfl

end Rfc8259Json.Spec.MergePatch
