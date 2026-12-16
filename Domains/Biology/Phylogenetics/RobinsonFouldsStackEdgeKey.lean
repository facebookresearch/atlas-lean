/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeKeys
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPrepend

/-!
# Generate the canonical key of an undirected edge on TM2

The input endpoint words are canonical, as supplied by the pair-column
parser. Compare copies of the words, then encode the original payloads in
the order selected by the comparison. The machine does not bound or iterate
up to the endpoint values. Swapping the two input endpoints gives the same key.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Recursive
open MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Generate the canonical edge word.** Stacks 0–1 hold canonical endpoints, 2 receives
an unframed pair word above its previous contents, and 3–5 are empty scratch.

Source: derived here. -/
noncomputable def stackEdgeKey (k : Fin 6 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 3) (k 5)) fun _ =>
    bind (copy (k 1) (k 4) (k 5)) fun _ =>
      bind (orderBits (k 3) (k 4)) fun order =>
        if order = .gt then prependPair (k 1) (k 0) (k 2) (k 5)
        else prependPair (k 0) (k 1) (k 2) (k 5)

/-- **An actual linear TM2 bound for the canonical key.** The two input endpoints are consumed.
The key is exactly the canonical pair encoding of `undirectedEdgeKey`; all scratch and other
stacks are left unchanged.

Source: derived here. -/
theorem stackEdgeKey_run (k : Fin 6 ↪ K) (S : Store K) (u v : ℕ)
    (hu : S (k 0) = encodeNat u) (hv : S (k 1) = encodeNat v)
    (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (stackEdgeKey k) (6 * ((S (k 0)).length + (S (k 1)).length) + 10) S
      (some ((), update (setTwo S (k 0) (k 1) [] []) (k 2)
        (bitEncode (undirectedEdgeKey (u, v)) ++ S (k 2)))) := by
  let a := k 0
  let b := k 1
  let dst := k 2
  let l := k 3
  let r := k 4
  let t := k 5
  let P := copy a l t
  let Q := copy b r t
  let R := orderBits l r
  let cont (order : Ordering) :=
    if order = .gt then prependPair b a dst t else prependPair a b dst t
  let S₁ := update S l (S a)
  let S₂ := update S₁ r (S b)
  let c := compare u v
  change Works (bind P (fun _ => bind Q (fun _ => bind R cont)))
    (6 * ((S a).length + (S b).length) + 10) S _
  have hS₁ {i : Fin 6} (hi : i ≠ 3) : S₁ (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hS₂ {i : Fin 6} (hi : i ≠ 4) : S₂ (k i) = S₁ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hl : S₂ l = S a := (hS₂ (by decide)).trans (update_self _ _ _)
  have hr : S₂ r = S b := update_self _ _ _
  have hb : S₁ b = S b := hS₁ (by decide)
  have hr₁ : S₁ r = [] := (hS₁ (by decide)).trans h4
  have ht₁ : S₁ t = [] := (hS₁ (by decide)).trans h5
  have hP : Works P (2 * (S a).length + 2) S (some ((), S₁)) := by
    have h := copy_run a l t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h5
    simpa only [show S l = [] from h3, List.append_nil] using h
  have hQ : Works Q (2 * (S b).length + 2) S₁ (some ((), S₂)) := by
    have h := copy_run b r t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S₁ ht₁
    simpa only [hb, hr₁, List.append_nil] using h
  have hR : Works R ((S a).length + (S b).length + 1) S₂ (some (c, S)) := by
    have h := orderBits_run l r (k.injective.ne (by decide)) S₂
    have hU : bitsVal (S a) = u := by rw [show S a = encodeNat u from hu, bitsVal_encodeNat]
    have hV : bitsVal (S b) = v := by rw [show S b = encodeNat v from hv, bitsVal_encodeNat]
    have hs : setTwo S₂ l r [] [] = S := by
      have hlr : l ≠ r := k.injective.ne (by decide)
      funext j
      by_cases h₃ : j = l
      · subst j
        simp only [setTwo, update_of_ne hlr, update_self, show S l = [] from h3]
      by_cases h₄ : j = r
      · subst j
        simp only [setTwo, update_self, show S r = [] from h4]
      simp only [S₂, S₁, setTwo, update_of_ne h₃, update_of_ne h₄]
    rw [hl, hr, hU, hV, hs] at h
    exact h
  have hd₀ : Distinct4 a b dst t :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have hd₁ : Distinct4 b a dst t := ⟨hd₀.ab.symm, hd₀.bta, hd₀.btb, hd₀.ata, hd₀.atb, hd₀.tatb⟩
  have hPrefix (B : ℕ) (res : Store K) (h : Works (cont c) B S (some ((), res))) :
      Works (bind P (fun _ => bind Q (fun _ => bind R cont)))
        (2 * (S a).length + 2 + (2 * (S b).length + 2 + ((S a).length + (S b).length + 1 + B))) S
        (some ((), res)) :=
    bind_some (q := fun _ : Unit => bind Q (fun _ => bind R cont)) hP
      (bind_some (q := fun _ : Unit => bind R cont) hQ (bind_some (q := cont) hR h))
  by_cases ho : c = .gt
  · have hnot : ¬u ≤ v := (Nat.not_le).mpr (Nat.compare_eq_gt.mp ho)
    have key : undirectedEdgeKey (u, v) = (v, u) := by
      unfold undirectedEdgeKey
      rw [ite_eq_right hnot]
      rfl
    have hs : setTwo S b a [] [] = setTwo S a b [] [] := by
      funext j
      by_cases ha : j = a
      · subst j
        simp only [setTwo, update_self, update_of_ne hd₀.ab]
      by_cases hb : j = b
      · subst j
        simp only [setTwo, update_self, update_of_ne hd₀.ab.symm]
      simp only [setTwo, update_of_ne ha, update_of_ne hb]
    have hp := prependPair_run b a dst t hd₁ S h5
    have hk : bitEncode (undirectedEdgeKey (u, v)) = delimit (S b) ++ S a := by
      rw [key, show S a = encodeNat u from hu, show S b = encodeNat v from hv]
      rfl
    have hp' : Works (cont c) (3 * (S b).length + 2 * (S a).length + 5) S
        (some ((), update (setTwo S a b [] []) dst
          (bitEncode (undirectedEdgeKey (u, v)) ++ S dst))) := by
      simpa only [cont, ho, ite_true, hs, hk] using hp
    exact (hPrefix _ _ hp').mono (by omega)
  · have hle : u ≤ v := Nat.le_of_not_gt (fun h => ho (Nat.compare_eq_gt.mpr h))
    have key : undirectedEdgeKey (u, v) = (u, v) := by
      unfold undirectedEdgeKey
      rw [ite_eq_left hle]
    have hk : bitEncode (undirectedEdgeKey (u, v)) = delimit (S a) ++ S b := by
      rw [key, show S a = encodeNat u from hu, show S b = encodeNat v from hv]
      rfl
    have hp := prependPair_run a b dst t hd₀ S h5
    have hp' : Works (cont c) (3 * (S a).length + 2 * (S b).length + 5) S
        (some ((), update (setTwo S a b [] []) dst
          (bitEncode (undirectedEdgeKey (u, v)) ++ S dst))) := by
      simpa only [cont, ite_eq_right ho, hk] using hp
    exact (hPrefix _ _ hp').mono (by omega)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
