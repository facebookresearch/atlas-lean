/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnpack

/-!
# Relate fixed unpacking schedules across stack layouts

A schedule can be embedded into a larger verifier without changing the
fields it reads or writes. The other stacks remain untouched. A separate
bound accounts for all of the resulting physical word lengths.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt BitstringEncoding

variable {J K : Type} [DecidableEq J] [DecidableEq K]

private theorem update_pull (k : J ↪ K) (S : Store K) (i : J) (w : List Bool) :
    update S (k i) w ∘ k = update (S ∘ k) i w := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.comp_apply, update_self]
  · simp only [Function.comp_apply, update_of_ne h, update_of_ne (k.injective.ne h)]

/-- **The embedded field splits agree with the local schedule on the projected store.**

Source: derived here. -/
theorem splitFieldsSpec_pull (k : J ↪ K) (src : J) (ds : List J) (S : Store K) :
    (splitFieldsSpec (k src) (ds.map k) S).map (fun T => T ∘ k) =
      splitFieldsSpec src ds (S ∘ k) := by
  induction ds generalizing S with
  | nil => rfl
  | cons d ds ih =>
    cases h : undelimit (S (k src)) with
    | none =>
      simp only [List.map_cons, splitFieldsSpec, Function.comp_apply, h, Option.bind,
        Option.map_none]
    | some pr =>
      obtain ⟨p, r⟩ := pr
      simp only [List.map_cons, splitFieldsSpec, Function.comp_apply, h, Option.bind]
      rw [ih]
      change splitFieldsSpec src ds ((setTwo S (k src) (k d) r (p ++ S (k d))) ∘ k) = _
      simp only [setTwo, update_pull]

/-- **A fixed unpacking schedule commutes with embedding its stack layout.**

Source: derived here. -/
theorem unpackFieldsSpec_pull (k : J ↪ K) (jobs : FieldJobs J) (S : Store K) :
    (unpackFieldsSpec (jobs.map (fun (i, ds) => (k i, ds.map k))) S).map (fun T => T ∘ k) =
      unpackFieldsSpec jobs (S ∘ k) := by
  induction jobs generalizing S with
  | nil => rfl
  | cons j jobs ih =>
    obtain ⟨src, ds⟩ := j
    simp only [List.map_cons, unpackFieldsSpec]
    have hs := splitFieldsSpec_pull k src ds S
    cases he : splitFieldsSpec (k src) (ds.map k) S with
    | none =>
      rw [he, Option.map_none] at hs
      rw [← hs]
      rfl
    | some T =>
      rw [he, Option.map_some] at hs
      rw [← hs]
      exact ih T

omit [DecidableEq J] in
private theorem splitFieldsSpec_outside (k : J ↪ K) (src : J) (ds : List J) (S T : Store K)
    (h : splitFieldsSpec (k src) (ds.map k) S = some T) (j : K) (hj : ∀ i, j ≠ k i) :
    T j = S j := by
  induction ds generalizing S with
  | nil => exact congrArg (fun U : Store K => U j) (Option.some.inj h).symm
  | cons d ds ih =>
    cases he : undelimit (S (k src)) with
    | none => simp only [List.map_cons, splitFieldsSpec, he, Option.bind, reduceCtorEq] at h
    | some pr =>
      obtain ⟨p, r⟩ := pr
      let U := setTwo S (k src) (k d) r (p ++ S (k d))
      have hU : splitFieldsSpec (k src) (ds.map k) U = some T := by
        simpa only [List.map_cons, splitFieldsSpec, he, Option.bind] using h
      have hTU := ih U hU
      exact hTU.trans (by simp only [U, setTwo, update_of_ne (hj src), update_of_ne (hj d)])

omit [DecidableEq J] in
/-- **The embedded schedule preserves every stack outside its layout.**

Source: derived here. -/
theorem unpackFieldsSpec_outside (k : J ↪ K) (jobs : FieldJobs J) (S T : Store K)
    (h : unpackFieldsSpec (jobs.map (fun (i, ds) => (k i, ds.map k))) S = some T)
    (j : K) (hj : ∀ i, j ≠ k i) : T j = S j := by
  induction jobs generalizing S with
  | nil => exact congrArg (fun U : Store K => U j) (Option.some.inj h).symm
  | cons job jobs ih =>
    obtain ⟨src, ds⟩ := job
    simp only [List.map_cons, unpackFieldsSpec] at h
    cases he : splitFieldsSpec (k src) (ds.map k) S with
    | none => simp only [he, Option.bind, reduceCtorEq] at h
    | some U =>
      rw [he, Option.bind] at h
      exact (ih U h).trans (splitFieldsSpec_outside k src ds S U he j hj)

/-- **A size factor depending only on the fixed field schedule.**

Source: derived here. -/
def FieldJobs.sizeFactor : FieldJobs K → ℕ
  | [] => 1
  | (_, ds) :: tail => FieldJobs.sizeFactor tail * 2 ^ ds.length

/-- **Every resulting word is bounded by the original bound times the schedule's factor.**

Source: derived here. -/
theorem unpackFieldsSpec_size (jobs : FieldJobs K) (tmp : K) (hv : jobs.Valid tmp)
    (S T : Store K) (B : ℕ) (hB : ∀ j, (S j).length ≤ B)
    (h : unpackFieldsSpec jobs S = some T) :
    T tmp = S tmp ∧ ∀ j, (T j).length ≤ jobs.sizeFactor * B := by
  induction jobs generalizing S B with
  | nil =>
    have hEq : T = S := (Option.some.inj h).symm
    subst T
    exact ⟨rfl, by simpa only [FieldJobs.sizeFactor, Nat.one_mul] using hB⟩
  | cons job jobs ih =>
    obtain ⟨src, ds⟩ := job
    obtain ⟨hst, _, htmp⟩ := hv (src, ds) List.mem_cons_self
    have hv' : FieldJobs.Valid tmp jobs := fun j hj => hv j (List.mem_cons_of_mem _ hj)
    simp only [unpackFieldsSpec] at h
    cases he : splitFieldsSpec src ds S with
    | none => simp only [he, Option.bind, reduceCtorEq] at h
    | some U =>
      rw [he, Option.bind] at h
      obtain ⟨hU, hu⟩ := splitFieldsSpec_frame src tmp ds S U B hst htmp he hB
      obtain ⟨hT, ht⟩ := ih hv' U (2 ^ ds.length * B) hu h
      refine ⟨hT.trans hU, fun j => ?_⟩
      simpa only [FieldJobs.sizeFactor, Nat.mul_assoc] using ht j

end Cslib.Complexity.PolynomialEncoding.StackWords
