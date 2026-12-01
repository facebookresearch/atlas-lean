/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted

/-!
# Checked output for an approval committee election

The caller supplies JSON text and a path. A successful write/readback returns
that path and text, and the caller's transport receives the checked path.
Filesystem durability and receiver acceptance are external to the kernel.
-/

@[expose] public section

namespace MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted

/-- A submission path together with its observed file contents. -/
structure SubmissionFile where
  /-- The path supplied to the file writer. -/
  path : System.FilePath
  /-- The text observed by the file reader. -/
  contents : String

/-- The file text parses as the JSON object for this same election. -/
def SubmissionFile.ValidFor (file : SubmissionFile) (e : Election) : Prop :=
  Lean.Json.parse file.contents = .ok e.submissionJson

/-- Write the supplied text and check its readback before returning the path.
The return type records equality of the supplied and observed path and text;
it does not assert a kernel specification of the operating system. -/
def writeCheckedSubmission (contents : String) (path : System.FilePath) :
    IO {file : SubmissionFile // file.path = path ∧ file.contents = contents} := do
  IO.FS.writeFile path contents
  let observed ← IO.FS.readFile path
  if h : observed = contents then
    pure ⟨⟨path, observed⟩, rfl, h⟩
  else
    throw (IO.userError "Submission file readback differs from the supplied text")

/-- Invoke a caller's transport on the checked path after a successful readback.
The transport does not determine the election predicates or certify acceptance. -/
def deliverSubmission {α : Type} (submit : System.FilePath → IO α)
    (contents : String) (path : System.FilePath) : IO α := do
  let file ← writeCheckedSubmission contents path
  submit file.val.path

/-- Existing parser equality transfers through the checked file's byte equality. -/
theorem checkedSubmission_validFor {e : Election} {contents : String}
    {path : System.FilePath}
    (hparse : Lean.Json.parse contents = .ok e.submissionJson)
    (file : {file : SubmissionFile // file.path = path ∧ file.contents = contents}) :
    file.val.ValidFor e := by
  change Lean.Json.parse file.val.contents = .ok e.submissionJson
  rw [file.property.2]
  exact hparse

/-! ## Runtime checks

These checks run in a fresh temporary directory whenever this module is built, so the
repository build fails if the write/readback sequencing changes. A successful call returns the
supplied path and text and passes that path to the callback exactly once; a write into a
missing directory inside the temporary directory fails before the callback runs. Every path
used is inside that directory, so the checks never touch the working tree.
-/

/--
info: success: path ok, contents ok, readback ok, callback calls 1, received path ok
missing parent: write failed, callback calls 0
-/
#guard_msgs in
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let text := "{\"k\":2,\"m\":4,\"ballots\":[]}"
  let calls ← IO.mkRef (0 : Nat)
  let seen ← IO.mkRef (none : Option System.FilePath)
  let submit : System.FilePath → IO Unit := fun path => do
    calls.modify (· + 1)
    seen.set (some path)
  let good := dir / "submission.json"
  let file ← writeCheckedSubmission text good
  let stored ← IO.FS.readFile good
  deliverSubmission submit text good
  IO.println s!"success: path {if file.val.path == good then "ok" else "wrong"}, \
    contents {if file.val.contents == text then "ok" else "wrong"}, \
    readback {if stored == text then "ok" else "wrong"}, callback calls {← calls.get}, \
    received path {if (← seen.get) == some good then "ok" else "wrong"}"
  calls.set 0
  let failed ← try
      deliverSubmission submit text (dir / "absent" / "submission.json")
      pure false
    catch _ => pure true
  IO.println s!"missing parent: {if failed then "write failed" else "write succeeded"}, \
    callback calls {← calls.get}"

end MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted
