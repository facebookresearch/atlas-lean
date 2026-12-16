/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackNatOrder

/-!
# Compare two raw natural fields without consuming them

The verifier can use the same rank and vertex-count words for multiple
comparisons. This wrapper compares copies, then leaves all scratch empty.
It still uses the exact total Nat decoder rather than raw word order.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the destructive comparison on the disposable copies and scratch.**

Source: derived here. -/
def preservedOrderStacks (k : Fin 7 ↪ K) : Fin 5 ↪ K where
  toFun i := k ⟨2 + i.val, by omega⟩
  inj' := by
    intro a b h
    have he := congrArg (fun q : Fin 7 => q.val) (k.injective h)
    change 2 + a.val = 2 + b.val at he
    exact Fin.ext (by omega)

/-- **Compare raw naturals on stacks 0 and 1 and preserve both.**

Source: derived here. -/
noncomputable def preservedNatOrder (k : Fin 7 ↪ K) : Program K Ordering :=
  bind (copy (k 0) (k 2) (k 6)) fun _ =>
    bind (copy (k 1) (k 3) (k 6)) fun _ => orderNatWords (preservedOrderStacks k)

/-- **Actual linear run for a preserved comparison, including noncanonical inputs.**

Source: derived here. -/
theorem preservedNatOrder_run (k : Fin 7 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = [])
    (h5 : S (k 5) = []) (h6 : S (k 6) = []) :
    Works (preservedNatOrder k) (5 * ((S (k 0)).length + (S (k 1)).length) + 13) S
      (some (compare (decodeNat (S (k 0))) (decodeNat (S (k 1))), S)) := by
  let a := k 0
  let b := k 1
  let p := k 2
  let q := k 3
  let t := k 6
  let U := update S p (S a)
  let V := update U q (S b)
  let P := copy a p t
  let Q := copy b q t
  let R := orderNatWords (preservedOrderStacks k)
  have hU {i : Fin 7} (hi : i ≠ 2) : U (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hV {i : Fin 7} (hi : i ≠ 3) : V (k i) = U (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hP : Works P (2 * (S a).length + 2) S (some ((), U)) := by
    have h := copy_run a p t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h6
    simpa only [show S p = [] from h2, List.append_nil] using h
  have hQ : Works Q (2 * (S b).length + 2) U (some ((), V)) := by
    have hb : U b = S b := hU (by decide)
    have hq : U q = [] := (hU (by decide)).trans h3
    have h := copy_run b q t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) U ((hU (by decide)).trans h6)
    simpa only [hb, hq, List.append_nil] using h
  have hp : V p = S a := (hV (by decide)).trans (update_self _ _ _)
  have hq : V q = S b := update_self _ _ _
  have ht (i : Fin 7) (hi : i ≠ 2) (hj : i ≠ 3) : V (k i) = S (k i) :=
    (hV hj).trans (hU hi)
  have hR := orderNatWords_run (preservedOrderStacks k) V
    ((ht 4 (by decide) (by decide)).trans h4) ((ht 5 (by decide) (by decide)).trans h5)
    ((ht 6 (by decide) (by decide)).trans h6)
  change Works R (3 * ((V p).length + (V q).length) + 9) V
    (some (compare (decodeNat (V p)) (decodeNat (V q)), setTwo V p q [] [])) at hR
  have hs : setTwo V p q [] [] = S := by
    have hpq : p ≠ q := k.injective.ne (by decide)
    funext i
    by_cases hin : i = p
    · subst i
      simp only [setTwo, update_of_ne hpq, update_self, show S p = [] from h2]
    by_cases hq' : i = q
    · subst i
      simp only [setTwo, update_self, show S q = [] from h3]
    simp only [V, U, setTwo, update_of_ne hin, update_of_ne hq']
  rw [hp, hq, hs] at hR
  have h := bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
    (bind_some (q := fun _ : Unit => R) hQ hR)
  change Works (bind P (fun _ => bind Q (fun _ => R)))
    (5 * ((S a).length + (S b).length) + 13) S _
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
