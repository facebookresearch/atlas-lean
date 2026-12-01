/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.SymbolicProtocols.Cascade

/-! # Cascade protocol regression tests -/

namespace Cslib.Security.SymbolicProtocols.CascadeProtocol

private def oneRound (w : List (Bool × Bool)) (h : (true, false) ∉ w ∧ FreeGroup.IsReduced w) :
    CascadeProtocol where
  alpha := [w]
  beta := []
  alpha_ne_nil := by simp
  length_beta := Or.inr rfl
  alpha_valid := by simpa using h
  beta_valid := by simp

private def oneEncryption : CascadeProtocol :=
  oneRound [(false, true)] ⟨by decide, FreeGroup.IsReduced.singleton⟩

private def emptyRound : CascadeProtocol :=
  oneRound [] ⟨by simp, FreeGroup.IsReduced.nil⟩

private def alternating : CascadeProtocol where
  alpha := [[(false, true)], [(true, true)]]
  beta := [[(true, false)]]
  alpha_ne_nil := by simp
  length_beta := Or.inr rfl
  alpha_valid := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl) <;> exact ⟨by decide, FreeGroup.IsReduced.singleton⟩
  beta_valid := by simp [FreeGroup.IsReduced.singleton]

private def evenTrace : CascadeProtocol where
  alpha := alternating.alpha
  beta := [[(true, false)], []]
  alpha_ne_nil := alternating.alpha_ne_nil
  length_beta := Or.inl rfl
  alpha_valid := alternating.alpha_valid
  beta_valid := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨by decide, FreeGroup.IsReduced.singleton⟩
    · exact ⟨by simp, FreeGroup.IsReduced.nil⟩

-- The empty protocol is rejected even though equal zero lengths satisfy the length condition.
example (T : CascadeProtocol) (h : T.alpha = []) : False := T.alpha_ne_nil h

-- Both letters are allowed on their own, but the adjacent pair cancels.
example (T : CascadeProtocol) (h : T.alpha = [[(false, true), (false, false)]]) : False := by
  have hr := (T.alpha_valid [(false, true), (false, false)] (by simp [h])).2
  simp [FreeGroup.isReduced_cons_cons] at hr

-- A responder decryption is not an initiator letter, even in a reduced singleton.
example (T : CascadeProtocol) (h : T.alpha = [[(true, false)]]) : False := by
  exact (T.alpha_valid [(true, false)] (by simp [h])).1 (by simp)

-- Conversely, a response cannot use the initiator's decryption.
example (T : CascadeProtocol) (h : T.beta = [[(false, false)]]) : False := by
  exact (T.beta_valid [(false, false)] (by simp [h])).1 (by simp)

-- A responder cannot have a second block when there is only one initiator block.
example (T : CascadeProtocol) (ha : T.alpha = [[]]) (hb : T.beta = [[], []]) : False := by
  simpa [ha, hb] using T.length_beta

-- Substitution preserves order and signs. It does not delete adjacent inverses.
example : instantiate (0 : Fin 3) 1 [(false, false), (true, true), (true, false)] =
    [(0, false), (1, true), (1, false)] := by simp

-- Cancel the middle pair first, then the exposed outer pair. Only the final letter remains.
example : FreeGroup.reduce ([(0, true), (1, true), (1, false), (0, false), (2, false)] :
    List (Fin 3 × Bool)) = [(2, false)] := by decide

private theorem oneEncryption_transcript :
    oneEncryption.transcript (0 : Fin 3) 1 = [FreeGroup.of 0] := by
  rw [transcript_eq_scanl oneEncryption 0 1 (a := [(false, true)]) (as := []) rfl]
  simp [show oneEncryption.beta = [] from rfl, FreeGroup.mk_eq_of]

-- The second coefficient is D₁ E₀, not E₀ D₁. The third is E₀, by E₁ D₁ = 1.
example : (alternating.transcript (0 : Fin 3) 1).map
    FreeGroup.toWord = [[(0, true)], [(1, false), (0, true)], [(0, true)]] := by
  rw [transcript_eq_scanl alternating 0 1 (a := [(false, true)]) (as := [[(true, true)]]) rfl]
  simp [show alternating.beta = [[(true, false)]] from rfl, FreeGroup.mul_mk,
    FreeGroup.toWord_mk]

-- The final responder word is empty, but still contributes a message.
example : (evenTrace.transcript (0 : Fin 3) 1).map FreeGroup.toWord =
    [[(0, true)], [(1, false), (0, true)], [(0, true)], [(0, true)]] := by
  rw [transcript_eq_scanl evenTrace 0 1 (a := [(false, true)]) (as := [[(true, true)]]) rfl]
  simp only [show evenTrace.beta = [[(true, false)], []] from rfl, List.cons_interleave,
    List.nil_interleave, List.scanl_cons, List.scanl_nil, instantiate_cons, instantiate_nil,
    Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil, FreeGroup.mul_mk,
    FreeGroup.toWord_mk]
  decide

private def generatorFixture : CascadeProtocol where
  alpha := [[(false, false)], [(false, false), (true, true)]]
  beta := [[(true, false), (true, false)]]
  alpha_ne_nil := by simp
  length_beta := Or.inr rfl
  alpha_valid := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨by decide, FreeGroup.IsReduced.singleton⟩
    · exact ⟨by decide, by simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton]⟩
  beta_valid := by
    simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton]

-- All four sources contribute. The last two instances use users other than the transcript pair.
example : ∀ g ∈ ([FreeGroup.of 3, (FreeGroup.of 2)⁻¹, FreeGroup.mk [(3, false), (2, true)],
    FreeGroup.mk [(3, false), (3, false)]] : List (FreeGroup (Fin 4))),
    g ∈ generatorFixture.generators 2 := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rw [mem_generators_iff]
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl
      ⟨3, 2, [(false, false), (true, true)], by decide, by decide, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨2, 3, [(true, false), (true, false)], by decide, by decide, by simp⟩))

-- Neither the first initiator block nor an instance at a repeated user is admitted.
-- A legitimate reply has two reduced letters, and a public letter is not D₀.
example : ∀ g ∈ generatorFixture.generators (2 : Fin 3),
    g.toWord ≠ [(0, false)] ∧ g.toWord ≠ [] := by
  intro g hg
  rw [mem_generators_iff] at hg
  rcases hg with ⟨a, rfl⟩ | rfl | ⟨a, b, w, hab, hw, rfl⟩ | ⟨a, b, w, _, hw, rfl⟩
  · simp [FreeGroup.toWord_of]
  · rw [← FreeGroup.mk_eq_inv_of, FreeGroup.toWord_mk]
    decide
  · have hw' : w = [(false, false), (true, true)] := by simpa [generatorFixture] using hw
    subst w
    simp only [instantiate_cons, instantiate_nil, Bool.cond_true, Bool.cond_false,
      FreeGroup.toWord_mk]
    rw [(FreeGroup.isReduced_iff_reduce_eq).mp (by
      simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton, hab] :
        FreeGroup.IsReduced [(a, false), (b, true)])]
    simp
  · have hw' : w = [(true, false), (true, false)] := by simpa [generatorFixture] using hw
    subst w
    simp only [instantiate_cons, instantiate_nil, Bool.cond_true, FreeGroup.toWord_mk]
    rw [(FreeGroup.isReduced_iff_reduce_eq).mp (by
      simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton] :
        FreeGroup.IsReduced [(b, false), (b, false)])]
    simp

private def weight : FreeGroup (Fin 3) →* Multiplicative ℤ :=
  FreeGroup.lift fun a : Fin 3 => Multiplicative.ofAdd (if a = 2 then 0 else 1)

private theorem weight_nonneg {g : FreeGroup (Fin 3)} (hg : g ∈ oneEncryption.generators 2) :
    0 ≤ (weight g).toAdd := by
  rw [mem_generators_iff] at hg
  rcases hg with ⟨a, rfl⟩ | rfl | ⟨a, b, w, _, hw, _⟩ | ⟨a, b, w, _, hw, _⟩
  · simp only [weight, FreeGroup.lift_apply_of]
    change 0 ≤ (if a = (2 : Fin 3) then (0 : ℤ) else 1)
    split <;> decide
  · rw [map_inv]
    decide
  · simp [oneEncryption, oneRound] at hw
  · simp [oneEncryption, oneRound] at hw

-- Every available product has nonnegative weight, whereas the inverse of E₀ has weight -1.
example : oneEncryption.Secure (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) := by
  rw [secure_iff_no_product, oneEncryption_transcript]
  intro n hn gs hg
  have hn' : n = FreeGroup.of 0 := by simpa using hn
  subst n
  have hnonneg : 0 ≤ (weight gs.prod).toAdd := by
    induction gs with
    | nil => simp
    | cons a as ih =>
      rw [List.prod_cons, map_mul]
      exact Int.add_nonneg (weight_nonneg (hg a (by simp)))
        (ih fun b hb => hg b (List.mem_cons_of_mem _ hb))
  intro h
  have hc : gs.prod = (FreeGroup.of (0 : Fin 3))⁻¹ := eq_inv_iff_mul_eq_one.mpr h
  rw [hc] at hnonneg
  exact (by decide : ¬ 0 ≤ (weight ((FreeGroup.of (0 : Fin 3))⁻¹)).toAdd) hnonneg

-- For the identity coefficient the empty product is enough; it is not an empty transcript.
example : ¬ emptyRound.Secure (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) := by
  have ht : emptyRound.transcript (0 : Fin 3) 1 = [1] := by
    rw [transcript_eq_scanl emptyRound 0 1 (a := []) (as := []) rfl]
    simp only [show emptyRound.beta = [] from rfl, List.nil_interleave, List.scanl_nil,
      instantiate_nil]
    rfl
  rw [secure_iff_no_product, ht]
  intro h
  exact h 1 (by simp) [] (by simp) (by simp)

private def twoDecryptions : CascadeProtocol :=
  oneRound [(false, false), (false, false)]
    ⟨by decide, by simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton]⟩

private def doubledCoefficient : FreeGroup (Fin 3) := FreeGroup.mk [(0, false), (0, false)]

-- D₀ D₀ is nontrivial, so the empty product does not cancel it.
example : doubledCoefficient ≠ 1 := by decide

-- Its inverse has two letters; with no replies each generator has only one letter.
example : ∀ g ∈ twoDecryptions.generators (2 : Fin 3), g * doubledCoefficient ≠ 1 := by
  intro g hg hc
  have hinv : g = doubledCoefficient⁻¹ := eq_inv_iff_mul_eq_one.mpr hc
  have hmem : doubledCoefficient⁻¹ ∈ twoDecryptions.generators 2 := hinv ▸ hg
  rw [mem_generators_iff] at hmem
  rcases hmem with ⟨a, ha⟩ | hz | ⟨a, b, w, _, hw, _⟩ | ⟨a, b, w, _, hw, _⟩
  · have hlen : (doubledCoefficient⁻¹).toWord.length = 2 := by decide
    have hag := congrArg (fun m : FreeGroup (Fin 3) => m.toWord.length) ha
    change (FreeGroup.of a).toWord.length = (doubledCoefficient⁻¹).toWord.length at hag
    rw [FreeGroup.toWord_of, hlen] at hag
    simp at hag
  · exact (by decide : doubledCoefficient⁻¹ ≠ (FreeGroup.of (2 : Fin 3))⁻¹) hz
  · simp [twoDecryptions, oneRound] at hw
  · simp [twoDecryptions, oneRound] at hw

-- Two copies of E₀ do cancel D₀ D₀. This uses closure under multiplication.
example : ¬ twoDecryptions.Secure (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) := by
  have ht : twoDecryptions.transcript (0 : Fin 3) 1 = [doubledCoefficient] := by
    rw [transcript_eq_scanl twoDecryptions 0 1 (a := [(false, false), (false, false)]) (as := []) rfl]
    simp [show twoDecryptions.beta = [] from rfl, doubledCoefficient]
  rw [secure_iff_no_product, ht]
  intro h
  let e : FreeGroup (Fin 3) := FreeGroup.of 0
  have he : e ∈ twoDecryptions.generators 2 := (mem_generators_iff _ _ _).mpr (Or.inl ⟨0, rfl⟩)
  exact h doubledCoefficient (by simp) [e, e] (by simpa using he) (by decide)

end Cslib.Security.SymbolicProtocols.CascadeProtocol
