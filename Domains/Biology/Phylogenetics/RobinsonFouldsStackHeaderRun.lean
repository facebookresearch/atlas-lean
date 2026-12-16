/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsHeaderDecode
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackCheckedTrees

/-!
# The exact raw header run on the full verifier stack space

The embedded schedule puts each payload in the original field's stack and
leaves every other stack empty. The fixed schedule costs only a constant
multiple of the raw total length. Its output length bound is uniform in
the raw input, including nested payloads that fail subsequent decoding.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type}

-- Install the local payload layout on a larger, otherwise empty set of stacks.
noncomputable def rfUnpackedStore (k : Fin 16 ↪ K) (a : RFHeaderPayloads) : Store K :=
  open Classical in
  fun j => if h : ∃ i, k i = j then a.localStore h.choose else []

theorem rfUnpackedStore_at (k : Fin 16 ↪ K) (a : RFHeaderPayloads) (i : Fin 16) :
    rfUnpackedStore k a (k i) = a.localStore i := by
  let h : ∃ j, k j = k i := ⟨i, rfl⟩
  rw [rfUnpackedStore, dite_eq_left h, k.injective h.choose_spec]

theorem rfUnpackedStore_outside (k : Fin 16 ↪ K) (a : RFHeaderPayloads) (j : K)
    (h : ∀ i, j ≠ k i) : rfUnpackedStore k a j = [] := by
  unfold rfUnpackedStore
  rw [dite_eq_right (fun ⟨i, hi⟩ => h i hi.symm)]

private theorem rfHeaderSizeFactor (k : Fin 16 ↪ K) : (rfHeaderJobs k).sizeFactor = 8192 := by
  simp only [rfHeaderJobs, rfHeaderLayout, List.map_cons, List.map_nil, FieldJobs.sizeFactor,
    List.length_cons, List.length_nil]
  decide

variable [DecidableEq K]

/-- **Actual bounded header extraction with the exact enlarged-layout result on all inputs.**
The second conclusion bounds every word of that result when the product frames are valid.

Source: derived here. -/
theorem rfHeaderMachine_exact (k : Fin 16 ↪ K) (x w : List Bool) :
    let S : Store K := update (update (fun _ => []) (k 0) x) (k 1) w
    let B := x.length + w.length
    Works (rfHeaderMachine k) (500000 * (B + 1)) S
      ((parseRFHeaderPayloads x w).map fun a => ((), rfUnpackedStore k a)) ∧
    ∀ a, parseRFHeaderPayloads x w = some a → ∀ j, (rfUnpackedStore k a j).length ≤ 8192 * B := by
  let S : Store K := update (update (fun _ => []) (k 0) x) (k 1) w
  let B := x.length + w.length
  have hP := rfHeaderMachine_run k x w
  change Works (rfHeaderMachine k) (500000 * (B + 1)) S
    ((unpackFieldsSpec (rfHeaderJobs k) S).map fun T => ((), T)) at hP
  have hS : S ∘ k = rfLocalInput x w := by
    funext i
    by_cases h₀ : i = 0
    · subst i
      simp only [S, Function.comp_apply, rfLocalInput, update_self,
        update_of_ne (k.injective.ne (by decide : (0 : Fin 16) ≠ 1)),
        update_of_ne (by decide : (0 : Fin 16) ≠ 1)]
    by_cases h₁ : i = 1
    · subst i
      simp only [S, Function.comp_apply, rfLocalInput, update_self]
    simp only [S, Function.comp_apply, rfLocalInput, update_of_ne h₀, update_of_ne h₁,
      update_of_ne (k.injective.ne h₀), update_of_ne (k.injective.ne h₁)]
  have hProj := unpackFieldsSpec_pull k rfHeaderLayout S
  change (unpackFieldsSpec (rfHeaderJobs k) S).map (fun T => T ∘ k) = _ at hProj
  rw [hS, rfLocalHeader_eq] at hProj
  have hLen (j : K) : (S j).length ≤ B := by
    by_cases h₀ : j = k 0 <;> by_cases h₁ : j = k 1 <;> simp [S, h₀, h₁, B]
  change Works (rfHeaderMachine k) (500000 * (B + 1)) S
    ((parseRFHeaderPayloads x w).map fun a => ((), rfUnpackedStore k a)) ∧ _
  cases hRun : unpackFieldsSpec (rfHeaderJobs k) S with
  | none =>
    have hParse : parseRFHeaderPayloads x w = none := by
      rw [hRun, Option.map_none] at hProj
      exact Option.map_eq_none_iff.mp hProj.symm
    rw [hParse, Option.map_none]
    refine ⟨?_, ?_⟩
    · rwa [hRun, Option.map_none] at hP
    · intro a h
      cases h
  | some T =>
    rw [hRun, Option.map_some] at hProj
    obtain ⟨a, hParse, hLoc⟩ := Option.map_eq_some_iff.mp hProj.symm
    have hT : T = rfUnpackedStore k a := by
      funext j
      classical
      by_cases h : ∃ i, k i = j
      · obtain ⟨i, rfl⟩ := h
        rw [rfUnpackedStore_at]
        exact (congrFun hLoc i).symm
      · have hOut (i : Fin 16) : j ≠ k i := fun hi => h ⟨i, hi.symm⟩
        rw [rfUnpackedStore_outside k a j hOut]
        have hKeep := unpackFieldsSpec_outside k rfHeaderLayout S T hRun j hOut
        exact hKeep.trans (by simp only [S, update_of_ne (hOut 0), update_of_ne (hOut 1)])
    have hSize := (unpackFieldsSpec_size (rfHeaderJobs k) (k 15) (rfHeaderJobs_valid k)
      S T B hLen hRun).2
    rw [rfHeaderSizeFactor] at hSize
    rw [hParse, Option.map_some]
    refine ⟨?_, ?_⟩
    · rwa [hRun, Option.map_some, hT] at hP
    · intro a' h j
      obtain rfl := Option.some.inj h
      rw [← hT]
      exact hSize j

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
