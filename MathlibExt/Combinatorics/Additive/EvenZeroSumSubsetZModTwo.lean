/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Even zero-sum subsets of binary vectors

Any `r + 2` vectors in `(ZMod 2) ^ r` contain a nonempty subset of even size at most `r + 2`
whose sum is zero: the augmented vectors `(x, 1)` live in a space of dimension `r + 1`, so `r + 2`
of them are linearly dependent, and a dependency is a zero-sum subset of even size.

## Main results

* `Finset.exists_even_card_sum_eq_zero_zmod_two`
-/

@[expose] public section

open Finset

namespace Finset

/-- If `S` is a finite set of vectors in `Fin r → ZMod 2` with `r + 2 ≤ #S`, then some nonempty
`T ⊆ S` of even size at most `r + 2` has `∑ x ∈ T, x = 0`. -/
theorem exists_even_card_sum_eq_zero_zmod_two {r : ℕ} (S : Finset (Fin r → ZMod 2))
    (hS : r + 2 ≤ S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ Even T.card ∧ T.card ≤ r + 2 ∧
      ∑ x ∈ T, x = 0 := by
  obtain ⟨S₀, hS₀, hS₀card⟩ := Finset.exists_subset_card_eq hS
  let incidence : (S₀ → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearMap.lsum (ZMod 2) (fun _ : S₀ => ZMod 2) (ZMod 2)
      (fun x => LinearMap.toSpanSingleton (ZMod 2) (Fin r → ZMod 2)
        (x : Fin r → ZMod 2))
  let aug : (S₀ → ZMod 2) →ₗ[ZMod 2] ((Fin r → ZMod 2) × ZMod 2) :=
    incidence.prod
      (Fintype.linearCombination (ZMod 2) (fun _ : S₀ => (1 : ZMod 2)))
  have htarget : Module.finrank (ZMod 2) ((Fin r → ZMod 2) × ZMod 2) = r + 1 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    norm_num
  have hsource : Module.finrank (ZMod 2) (S₀ → ZMod 2) = S₀.card := by
    simp
  have hker : aug.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [htarget, hsource, hS₀card]
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  let U := S₀.attach.filter fun x => c x ≠ 0
  let T : Finset (Fin r → ZMod 2) := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hU
    apply hc_ne
    ext x
    have hx : x ∉ U := by simp [hU]
    simp only [U, Finset.mem_filter, Finset.mem_attach, true_and] at hx
    exact Classical.not_not.mp hx
  have hTne : T.Nonempty := by
    simpa [T] using hUne
  have hTsub : T ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hS₀ y.2
  have hTcard : T.card = U.card := by simp [T]
  have hTle : T.card ≤ r + 2 := by
    calc
      T.card = U.card := hTcard
      _ ≤ S₀.attach.card := Finset.card_filter_le _ _
      _ = S₀.card := Finset.card_attach
      _ = r + 2 := hS₀card
  have hsumc : ∑ x : S₀, c x = 0 := by
    have ha := LinearMap.mem_ker.mp hc_mem
    have hsnd := congrArg Prod.snd ha
    simpa [aug, Fintype.linearCombination_apply] using hsnd
  have hchar (a : ZMod 2) : a = 0 ∨ a = 1 := by
    have hval : a.val ≤ 1 := by
      have := ZMod.val_lt a
      omega
    interval_cases hv : a.val
    · left
      rw [← a.natCast_zmod_val, hv]
      simp
    · right
      rw [← a.natCast_zmod_val, hv]
      simp
  have hcount : (U.card : ZMod 2) = 0 := by
    calc
      (U.card : ZMod 2) = ∑ x ∈ S₀.attach, if c x ≠ 0 then 1 else 0 := by
        rw [Finset.sum_boole]
      _ = ∑ x ∈ S₀.attach, c x := by
        apply Finset.sum_congr rfl
        intro x hx
        rcases hchar (c x) with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = 0 := by simpa using hsumc
  have hTeven : Even T.card := by
    rw [hTcard]
    exact ZMod.natCast_eq_zero_iff_even.mp hcount
  have hTsum : ∑ x ∈ T, x = 0 := by
    have ha := LinearMap.mem_ker.mp hc_mem
    have hfst := congrArg Prod.fst ha
    have hinc : incidence c = ∑ x ∈ U, (x : Fin r → ZMod 2) := by
      rw [show incidence c = ∑ x ∈ S₀.attach, c x • (x : Fin r → ZMod 2) by
        simp [incidence, LinearMap.lsum_apply]]
      calc
        (∑ x ∈ S₀.attach, c x • (x : Fin r → ZMod 2)) =
            ∑ x ∈ S₀.attach, if c x ≠ 0 then (x : Fin r → ZMod 2) else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              rcases hchar (c x) with h0 | h1
              · simp [h0]
              · simp [h1]
        _ = ∑ x ∈ U, (x : Fin r → ZMod 2) := by
              rw [Finset.sum_filter]
    rw [show ∑ x ∈ T, x = ∑ x ∈ U, (x : Fin r → ZMod 2) by simp [T]]
    rw [← hinc]
    simpa [aug] using hfst
  exact ⟨T, hTsub, hTne, hTeven, hTle, hTsum⟩

end Finset
