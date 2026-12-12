/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Disjointness

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol

/-- **Deterministic communication cost of disjointness.** For $n\ge1$, deciding whether two
subsets of an $n$-element universe are disjoint has deterministic communication complexity
exactly $n+1$ bits, with the answer fixed by the final transcript.

Source: A. Rao and A. Yehudayoff, *Communication Complexity*, author draft of 2016-02-22,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, Chapter 1, p. 22 (upper bound)
and Theorem 1.25, p. 26 (lower bound). -/
theorem commComplexity_disjointness {n : ℕ} (hn : 0 < n) :
    commComplexity (fun x y => !(disjFn n x y)) = n + 1 := by
  classical
  let f := fun x y => !(disjFn n x y)
  let send : Protocol (Fin n → Bool) (Fin n → Bool) := aliceSends n id
    (fun m => bob (f m) (output false) (output true))
  have computes : send.Computes f := by
    intro x y
    simp [send, eval_aliceSends, eval]
  have upper : commComplexity f ≤ n + 1 := (commComplexity_le_depth computes).trans
    (depth_aliceSends_le _ _ _ fun _ => by simp [depth])
  obtain ⟨p, hp, hd⟩ := exists_depth_eq_commComplexity f
  let comp (x : Fin n → Bool) := fun i => !(x i)
  have own (x : Fin n → Bool) : f x (comp x) = true := by simp [f, disjFn, comp]
  let names := Finset.univ.image fun x => p.transcript x (comp x)
  have inj : Function.Injective fun x => p.transcript x (comp x) := by
    intro x y e
    have hxy := (eq_of_transcript_eq hp e).1.trans (own x)
    have hyx := (eq_of_transcript_eq hp e.symm).1.trans (own y)
    simp only [f, disjFn, comp, Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at hxy hyx
    funext i
    have h₁ := hxy i
    have h₂ := hyx i
    cases hx : x i <;> cases hy : y i <;> simp_all
  have count : names.card = 2 ^ n := by simp [names, Finset.card_image_of_injective _ inj]
  let ones : Fin n → Bool := fun _ => true
  have fail : f ones ones = false := by simp [f, disjFn, ones, Fin.pos_iff_nonempty.mp hn]
  have absent : p.transcript ones ones ∉ names := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have e := (p.eval_eq_of_transcript_eq hx)
    rw [hp, hp, own, fail] at e
    contradiction
  have sub : insert (p.transcript ones ones) names ⊆ p.leaves := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact p.transcript_mem_leaves _ _
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
      exact p.transcript_mem_leaves _ _
  have lo := (Finset.card_le_card sub).trans p.card_leaves_le
  rw [Finset.card_insert_of_notMem absent, count, hd] at lo
  apply le_antisymm upper
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show commComplexity f ≤ n by omega)
  omega

end MathlibExt.Computability.CommunicationComplexity
