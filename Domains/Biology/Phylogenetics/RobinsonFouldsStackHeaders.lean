/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnpack

/-!
# Unpack the RF verifier's raw instance and witness products

The component starts with the raw instance on stack 0 and the raw witness on
stack 1. After parsing, the magnitude and match table are on those same
stacks. Stacks 2–3 hold the edge lists, 4 the sign, 5–6 the label lists,
7–8 the mask lists, 9–11 and 12–14 the two root, depth and parent records.
Stack 15 is delimiter scratch. This stage validates product frames, not the
lists or records carried by those frames.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

/-- **The fixed schedule describing the original input and audit products.**

Source: derived here. -/
def rfHeaderLayout : FieldJobs (Fin 16) :=
  [(0, [2, 3, 4]), (2, [5]), (3, [6]), (1, [7, 8]), (7, [9, 10, 11]), (8, [12, 13, 14])]

private theorem rfHeaderLayout_valid : rfHeaderLayout.Valid (15 : Fin 16) := by
  intro job h
  simp only [rfHeaderLayout, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Place the header fields in the caller's stacks.**

Source: derived here. -/
def rfHeaderJobs {K : Type} (k : Fin 16 ↪ K) : FieldJobs K :=
  rfHeaderLayout.map fun (src, ds) => (k src, ds.map k)

-- The embedded fixed schedule visits distinct source, destination and scratch stacks.
theorem rfHeaderJobs_valid {K : Type} (k : Fin 16 ↪ K) :
    (rfHeaderJobs k).Valid (k 15) := by
  intro p hp
  obtain ⟨⟨src, ds⟩, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₀, h₁, h₂⟩ := rfHeaderLayout_valid (src, ds) hm
  refine ⟨k.injective.ne h₀, ?_, ?_⟩
  · intro hs
    obtain ⟨dst, hd, he⟩ := List.mem_map.mp hs
    exact h₁ (k.injective he ▸ hd)
  · intro hs
    obtain ⟨dst, hd, he⟩ := List.mem_map.mp hs
    exact h₂ (k.injective he ▸ hd)

/-- **Unpack all leading product fields of an RF instance and audit.**

Source: derived here. -/
noncomputable def rfHeaderMachine {K : Type} [DecidableEq K] (k : Fin 16 ↪ K) : Program K Unit :=
  unpackFields (k 15) (rfHeaderJobs k)

private theorem rfHeaderBudget {K : Type} (k : Fin 16 ↪ K) (N : ℕ) :
    (rfHeaderJobs k).time N ≤ 500000 * (N + 1) := by
  simp only [rfHeaderJobs, rfHeaderLayout, List.map_cons, List.map_nil, FieldJobs.time,
    List.length_cons, List.length_nil]
  omega

/-- **The actual header run on every raw pair.** Malformed product frames give the machine's
failure exit. No binary natural payload is converted to an iteration count.

Source: derived here. -/
theorem rfHeaderMachine_run {K : Type} [DecidableEq K] (k : Fin 16 ↪ K)
    (x w : List Bool) :
    let S : Store K := update (update (fun _ => []) (k 0) x) (k 1) w
    Works (rfHeaderMachine k) (500000 * (x.length + w.length + 1)) S
      ((unpackFieldsSpec (rfHeaderJobs k) S).map fun T => ((), T)) := by
  let S : Store K := update (update (fun _ => []) (k 0) x) (k 1) w
  have hTmp : S (k 15) = [] := by
    simp only [S, update_of_ne (k.injective.ne (by decide : (15 : Fin 16) ≠ 1)),
      update_of_ne (k.injective.ne (by decide : (15 : Fin 16) ≠ 0))]
  have hL (i : K) : (S i).length ≤ x.length + w.length := by
    by_cases h₀ : i = k 0 <;> by_cases h₁ : i = k 1 <;> simp [S, h₀, h₁]
  exact (unpackFields_run (rfHeaderJobs k) (k 15) (rfHeaderJobs_valid k)
    S (x.length + w.length) hTmp hL).mono (rfHeaderBudget k _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
