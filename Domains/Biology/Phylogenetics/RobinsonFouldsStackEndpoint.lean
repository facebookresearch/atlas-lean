/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames

/-!
# Check the endpoints of one edge on the RF verifier's stack machine

The endpoint words have been normalized by the pair-list decoder. Check
that they differ and that both are smaller than the vertex count. The
vertex count is reusable across edge rows. This is the local endpoint
check; repeated-edge checks are separate.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.TM2Recursive MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check canonical edge endpoints on the stack machine.** Stacks 0–2 hold the endpoints
and vertex count. The other four stacks are temporary; the vertex count is not consumed.

Source: derived here. -/
noncomputable def checkEndpointWords (k : Fin 7 ↪ K) : Program K Bool :=
  bind (equalWord (k 0) (k 1) (k 5) (k 6)) fun eq =>
    bind (copy (k 2) (k 3) (k 4)) fun _ =>
      bind (orderBits (k 0) (k 3)) fun lo =>
        bind (copy (k 2) (k 3) (k 4)) fun _ =>
          bind (orderBits (k 1) (k 3)) fun hi =>
            pure (!eq && decide (lo = .lt) && decide (hi = .lt))

private theorem encodedNat_inj {a b : ℕ} : encodeNat a = encodeNat b ↔ a = b := by
  constructor
  · intro h
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · exact congrArg encodeNat

/-- **Actual bounded check for one decoded edge.** Both endpoints are consumed, the vertex
count and unrelated stacks are preserved, and all scratch is empty on return.

Source: derived here. -/
theorem checkEndpointWords_run (k : Fin 7 ↪ K) (S : Store K) (u v n : ℕ)
    (h₀ : S (k 0) = encodeNat u) (h₁ : S (k 1) = encodeNat v)
    (h₂ : S (k 2) = encodeNat n) (h₃ : S (k 3) = []) (h₄ : S (k 4) = [])
    (h₅ : S (k 5) = []) (h₆ : S (k 6) = []) :
    Works (checkEndpointWords k)
      (4 * (S (k 0)).length + (S (k 1)).length + 6 * (S (k 2)).length + 10) S
      (some (decide (u < n ∧ v < n ∧ u ≠ v), setTwo S (k 0) (k 1) [] [])) := by
  let a := k 0
  let b := k 1
  let c := k 2
  let d := k 3
  let t := k 4
  let C := copy c d t
  let L := orderBits a d
  let R := orderBits b d
  let eq := decide (u = v)
  let lo := compare u n
  let hi := compare v n
  let S₀ := update S d (S c)
  let S₁ := update S a []
  let S₂ := update S₁ d (S c)
  let S₃ := setTwo S a b [] []
  let out (eq : Bool) (lo hi : Ordering) : Program K Bool :=
    pure (!eq && decide (lo = .lt) && decide (hi = .lt))
  let right (eq : Bool) (lo : Ordering) : Program K Bool :=
    bind C fun _ => bind R (out eq lo)
  let left (eq : Bool) : Program K Bool :=
    bind C fun _ => bind L (right eq)
  have hd : Distinct4 a b (k 5) (k 6) :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have hEq : Works (equalWord a b (k 5) (k 6)) (3 * (S a).length + 3) S (some (eq, S)) := by
    have h := equalWord_run a b (k 5) (k 6) hd S h₅ h₆
    have he : (S a = S b) ↔ u = v := by
      rw [show S a = encodeNat u from h₀, show S b = encodeNat v from h₁, encodedNat_inj]
    simpa only [he] using h
  have hSame₀ {i : Fin 7} (h : i ≠ 3) : S₀ (k i) = S (k i) :=
    update_of_ne (k.injective.ne h) _ _
  have hSame₁ {i : Fin 7} (h : i ≠ 0) : S₁ (k i) = S (k i) :=
    update_of_ne (k.injective.ne h) _ _
  have hSame₂ {i : Fin 7} (h : i ≠ 3) : S₂ (k i) = S₁ (k i) :=
    update_of_ne (k.injective.ne h) _ _
  have hS₀d : S₀ d = S c := update_self _ _ _
  have hS₂d : S₂ d = S c := update_self _ _ _
  have hS₀a : S₀ a = S a := hSame₀ (by decide)
  have hS₂b : S₂ b = S b := (hSame₂ (by decide)).trans (hSame₁ (by decide))
  have hC : Works C (2 * (S c).length + 2) S (some ((), S₀)) := by
    have h := copy_run c d t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h₄
    simpa only [show S d = [] from h₃, List.append_nil] using h
  have hC' : Works C (2 * (S c).length + 2) S₁ (some ((), S₂)) := by
    have h := copy_run c d t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S₁ ((hSame₁ (by decide)).trans h₄)
    have hSc : S₁ c = S c := hSame₁ (by decide)
    have hSd : S₁ d = [] := (hSame₁ (by decide)).trans h₃
    simpa only [hSc, hSd, List.append_nil] using h
  have hL : Works L ((S a).length + (S c).length + 1) S₀ (some (lo, S₁)) := by
    have h := orderBits_run a d (k.injective.ne (by decide)) S₀
    have hU : bitsVal (S a) = u := h₀ ▸ bitsVal_encodeNat u
    have hN : bitsVal (S c) = n := h₂ ▸ bitsVal_encodeNat n
    have hs : setTwo S₀ a d [] [] = S₁ := by
      funext j
      by_cases hj : j = d
      · subst j
        have hr : S₁ d = [] := (hSame₁ (by decide)).trans h₃
        simp only [setTwo, update_self, hr]
      by_cases hj' : j = a
      · subst j
        simp [S₀, S₁, setTwo, hj]
      simp [S₀, S₁, setTwo, hj, hj']
    rw [hS₀a, hS₀d, hs, hU, hN] at h
    exact h
  have hR : Works R ((S b).length + (S c).length + 1) S₂ (some (hi, S₃)) := by
    have h := orderBits_run b d (k.injective.ne (by decide)) S₂
    have hV : bitsVal (S b) = v := h₁ ▸ bitsVal_encodeNat v
    have hN : bitsVal (S c) = n := h₂ ▸ bitsVal_encodeNat n
    have hs : setTwo S₂ b d [] [] = S₃ := by
      funext j
      by_cases hj : j = d
      · subst j
        have hda : d ≠ a := k.injective.ne (by decide)
        have hdb : d ≠ b := k.injective.ne (by decide)
        simp [S₃, setTwo, hda, hdb, show S d = [] from h₃]
      by_cases hj' : j = b
      · subst j
        simp [S₂, S₃, S₁, setTwo, hj]
      simp [S₂, S₃, S₁, setTwo, hj, hj']
    rw [hS₂b, hS₂d, hs, hV, hN] at h
    exact h
  have ho : (!eq && decide (lo = .lt) && decide (hi = .lt)) =
      decide (u < n ∧ v < n ∧ u ≠ v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      eq, lo, hi, Nat.compare_eq_lt]
    tauto
  have hOut := pure_run (Γ := fun _ : K => Bool)
    (!eq && decide (lo = .lt) && decide (hi = .lt)) S₃
  have h := bind_some (q := left) hEq
    (bind_some (q := fun _ : Unit => bind L (right eq)) hC
      (bind_some (q := right eq) hL
        (bind_some (q := fun _ : Unit => bind R (out eq lo)) hC'
          (bind_some (q := out eq lo) hR hOut))))
  rw [ho] at h
  have hbound : 3 * (S a).length + 3 + (2 * (S c).length + 2 +
      ((S a).length + (S c).length + 1 + (2 * (S c).length + 2 +
        ((S b).length + (S c).length + 1 + 1)))) ≤
      4 * (S a).length + (S b).length + 6 * (S c).length + 10 := by omega
  exact h.mono hbound

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
