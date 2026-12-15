/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackZeroPadding
public import Mathlib.Data.Fin.VecNotation

/-!
# Pad a raw natural table without consuming its physical bound

The scratch copy of the bound is consumed by the zero-frame writer. Both
original inputs remain available for the next table.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The padding kernel consumes only the private copy of the fuel.
def keepPaddingSlots : Fin 4 ↪ Fin 5 := ⟨![0, 4, 2, 3], by decide⟩

/-- **Copy a raw table with the exact suffix of default-zero frames.** The table on 0
and the physical size on 1 remain intact; the padded output is on 2.

Source: derived here. -/
noncomputable def padNatTableKeepingFuel (k : Fin 5 ↪ K) : Program K Unit :=
  bind (copy (k 1) (k 4) (k 3)) fun _ => padNatTable (keepPaddingSlots.trans k)

/-- **Actual linear run with exact padding and both original words preserved.**

Source: derived here. -/
theorem padNatTableKeepingFuel_run (k : Fin 5 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) :
    let n := (S (k 1)).length
    let L := (S (k 0)).length
    Works (padNatTableKeepingFuel k) (5 * n + 2 * L + 6) S
      (some ((), update S (k 2) (S (k 0) ++ List.replicate n false))) := by
  let P := copy (k 1) (k 4) (k 3)
  let Q := padNatTable (keepPaddingSlots.trans k)
  let T := update S (k 4) (S (k 1))
  let n := (S (k 1)).length
  let L := (S (k 0)).length
  have hp : Works P (2 * n + 2) S (some ((), T)) := by
    have H := copy_run (k 1) (k 4) (k 3) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h3
    simpa only [h4, List.append_nil] using H
  have hT {i : Fin 5} (hi : i ≠ 4) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hT0 : T (k 0) = S (k 0) := hT (by decide)
  have hT2 : T (k 2) = [] := (hT (by decide)).trans h2
  have hT3 : T (k 3) = [] := (hT (by decide)).trans h3
  have hT4 : T (k 4) = S (k 1) := update_self _ _ _
  have hq := padNatTable_run (keepPaddingSlots.trans k) T hT3
  change Works Q (3 * (T (k 4)).length + 2 * (T (k 0)).length + 4) T
    (some ((), setTwo T (k 4) (k 2) []
      (T (k 0) ++ (List.replicate (T (k 4)).length false ++ T (k 2))))) at hq
  rw [hT0, hT2, hT4, List.append_nil] at hq
  have hStore (w : List Bool) : setTwo T (k 4) (k 2) [] w = update S (k 2) w := by
    unfold T setTwo
    rw [update_idem, ← h4, update_eq_self]
  rw [hStore] at hq
  have h := bind_some (q := fun _ : Unit => Q) hp hq
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
