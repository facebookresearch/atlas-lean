/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Separation of ordered rows by monotone keys

If a threshold bounds a separation exactly when two sorted rows have the same key at that
threshold, adjacent separations suffice for every range query.
-/

@[expose] public section

namespace Fin

/-- Let `d` assign a natural separation to pairs of ranks in `Fin n`. Suppose that for each
natural threshold `t`, rows have keys in a partial order, nondecreasing with rank, and
`d a b ≤ t` holds exactly when the threshold keys of `a` and `b` agree. For `i ≤ j`, the
separation of the endpoints equals the maximum of the separations across the intervening
edges `(r-1,r)`, `i < r ≤ j`. The empty maximum is zero.

Sources: Derived here by abstracting the interval-maximum identity in R. Durbin,
*Efficient haplotype matching and storage using the positional Burrows–Wheeler transform*,
§2.1, https://doi.org/10.1093/bioinformatics/btu014. -/
theorem separation_eq_sup_adjacent {n : ℕ} {α : Type*} [PartialOrder α]
    (key : ℕ → Fin n → α) (d : Fin n → Fin n → ℕ) (mono : ∀ t, Monotone (key t))
    (spec : ∀ a b t, d a b ≤ t ↔ key t a = key t b) {i j : Fin n} (hij : i ≤ j) :
    d i j = (Finset.Ioc i j).sup fun r => d ⟨r.val - 1, by omega⟩ r := by
  let pred (r : Fin n) : Fin n := ⟨r.val - 1, by omega⟩
  change d i j = (Finset.Ioc i j).sup (fun r => d (pred r) r)
  have cut (t : ℕ) : d i j ≤ t ↔ (Finset.Ioc i j).sup (fun r => d (pred r) r) ≤ t := by
    rw [spec, Finset.sup_le_iff]
    constructor
    · intro he r hr
      obtain ⟨hil, hrj⟩ := Finset.mem_Ioc.mp hr
      apply (spec _ _ _).mpr
      have h₁ : i ≤ pred r := by change i.val ≤ r.val - 1; omega
      have h₂ : pred r ≤ r := Nat.sub_le _ _
      exact le_antisymm (mono t h₂) ((mono t hrj).trans (he.symm.le.trans (mono t h₁)))
    · intro hedges
      have walk (b : ℕ) (hb : b < n) (lo : i.val ≤ b) (hi : b ≤ j.val) :
          key t i = key t ⟨b, hb⟩ := by
        induction b with
        | zero => exact congrArg (key t) (Fin.ext (show i.val = 0 by omega))
        | succ b ih =>
          by_cases h : i.val = b + 1
          · exact congrArg (key t) (Fin.ext h)
          · have hprev := ih (by omega) (by omega) (by omega)
            refine hprev.trans ((spec (pred ⟨b + 1, hb⟩) ⟨b + 1, hb⟩ t).mp ?_)
            exact hedges _ (Finset.mem_Ioc.mpr ⟨show i.val < b + 1 by omega, hi⟩)
      exact walk j.val j.isLt hij le_rfl
  exact le_antisymm ((cut _).mpr le_rfl) ((cut _).mp le_rfl)

end Fin
