/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeKRoot

/-! # Closest Size K Root Polynomial -/

@[expose] public section

namespace Cslib.Complexity.ClosestSizeKRoot

open Equiv Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding PolynomialEncoding

set_option autoImplicit false

/- Physical input size plus one, independent of any output suffix. -/
def wireSize (target : List Bool) (n k rad : ℕ) : ℕ :=
  (sharedContext target n rad).length + k.size + k + 1

private lemma repeated_length (a : List Bool) (k : ℕ) :
    (RepeatDelimited.bits a k).length = k * (2*a.length+1) := by
  induction k with
  | zero => simp [RepeatDelimited.bits]
  | succ k ih =>
    rw [RepeatDelimited.bits_succ, List.length_append, length_delimit, ih,
      Nat.succ_mul k (2*a.length+1)]
    exact Nat.add_comm ..

/- The exact phase clock rewritten in terms of the encoded target and generated tables. -/
lemma clock_formula (target : List Bool) (n k rad : ℕ) :
    clock target n k rad =
      27*(target.length+n.size+n+rad) + 23*n + 57*k + 11*k.size +
      9*(bitEncode (List.range k)).length + 9*(bitEncode (List.replicate k k)).length +
      7*k^2 + 5*(k*k.size) + 122 := by
  unfold clock leafTime frameTime PermutationIdentityTable.time RepeatDelimited.time
    root body sharedContext leafContext
  simp only [List.length_append, length_delimit, length_encodeNat, List.length_replicate]
  ring

/- Fixed quadratic bound in the physical input length, including binary and unary k separately. -/
lemma clock_le_quadratic (target : List Bool) (n k rad : ℕ) :
    clock target n k rad ≤ 350*(wireSize target n k rad)^2 := by
  let S := wireSize target n k rad
  let U := target.length+n.size+n+rad
  have hS : S = 2*U+4+k.size+k+1 := by
    unfold S U wireSize sharedContext
    simp only [List.length_append, length_delimit, length_encodeNat, List.length_replicate]
    omega
  have he : 1 ≤ S := by omega
  have h₁ : S ≤ S^2 := by simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left S he
  have h₂ : 1 ≤ S^2 := he.trans h₁
  have hk : k ≤ S := by omega
  have hks : k.size ≤ S := by omega
  have hn : n ≤ S := by unfold U at hS; omega
  have hu : U ≤ S := by omega
  have hid : (bitEncode (List.range k)).length ≤ 3*S^2 := by
    rw [← identity_code]
    exact (PermutationSuccessorSeed.table_length_le (Equiv.refl (Fin k))).trans
      ((Nat.mul_le_mul hk (show 2*k+1 ≤ 3*S by omega)).trans (by ring_nf; exact le_rfl))
  have hslots : (bitEncode (List.replicate k k)).length ≤ 3*S^2 := by
    rw [← slots_code, repeated_length, length_encodeNat]
    exact (Nat.mul_le_mul hk (show 2*k.size+1 ≤ 3*S by omega)).trans (by ring_nf; exact le_rfl)
  have hkk : k^2 ≤ S^2 := Nat.pow_le_pow_left hk _
  have hkv : k*k.size ≤ S^2 := by rw [pow_two]; exact Nat.mul_le_mul hk hks
  rw [clock_formula]
  change 27*U+23*n+57*k+11*k.size+9*(bitEncode (List.range k)).length+
    9*(bitEncode (List.replicate k k)).length+7*k^2+5*(k*k.size)+122 ≤ 350*S^2
  omega

/- Suffix-safe labelled call with the uniform quadratic clock. -/
theorem run_embedded_quadratic {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (initial (sharedContext target n rad) k out) S) :
    ∃ v' T, RunLe M (350*(wireSize target n k rad)^2) ⟨some (φ start), v, S⟩ ⟨some (φ .done), v',
      T⟩ ∧
      Agree E (initial (sharedContext target n rad) k (root target n k rad ++ out)) T ∧
        Frame E S T := by
  obtain ⟨v', T, hr, ha, hf⟩ := run_embedded E φ he target n k rad out v S hS
  exact ⟨v', T, hr.mono (clock_le_quadratic target n k rad), ha, hf⟩

end Cslib.Complexity.ClosestSizeKRoot
