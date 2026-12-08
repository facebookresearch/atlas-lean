/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

/-!
# Bitwise encryption `ℓ`-factor bound (tests)

Concrete checks of `Cslib.Crypto.PublicKey.pubCPASecure_bitwiseScheme_direct`: a scheme sending
the bit in the clear gives a two-bit distinguisher with advantage `1/2`, so the direct reduction
has advantage at least `1/4`; empty words have advantage `0`; and the asymptotic clause applies
to a blind family with word lengths `ℓ n = n` and all adversary families admissible.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey

/-! ### A scheme that sends the bit in the clear -/

private noncomputable def plain : PKEScheme Bool Unit Unit Bool where
  gen := PMF.pure ((), ())
  enc _ m := PMF.pure m
  dec _ c := some c

private noncomputable def distinguisher :
    PubCPAAdversary (Fin 2 → Bool) Unit (Fin 2 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (fun _ => false, fun _ => true)
  guess _ c _ := c 0

private theorem pubCpaExp_distinguisher (b : Bool) :
    pubCpaExp (bitwiseScheme plain 2) distinguisher b = PMF.pure b := by
  cases b <;> simp [pubCpaExp, bitwiseScheme, plain, distinguisher, Bitwise.piPMF_pure,
    PMF.pure_map]

private theorem pubCpaAdvantage_distinguisher :
    pubCpaAdvantage (bitwiseScheme plain 2) distinguisher = 1 / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_distinguisher, pubCpaExp_distinguisher]
  simp [advantage]

example : (1 : ℝ) / 4 ≤ pubCpaAdvantage plain
    (directBitwiseReduction (fun _ m (_ : Unit) => m) (PMF.pure ()) distinguisher) := by
  have hb := (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => plain) (fun _ => 2) (fun _ _ m _ => m) (fun _ => PMF.pure ())
    (fun _ _ m => (PMF.pure_map (fun _ => m) ()).symm) (fun _ => True) (fun _ => True)).1 0
    distinguisher
  rw [pubCpaAdvantage_distinguisher] at hb
  push_cast at hb
  linarith

/-! ### Empty words -/

private noncomputable def emptyAdversary :
    PubCPAAdversary (Fin 0 → Bool) Unit (Fin 0 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (Fin.elim0, Fin.elim0)
  guess _ _ _ := true

example : pubCpaAdvantage (bitwiseScheme plain 0) emptyAdversary = 0 := by
  have h := (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => plain) (fun _ => 0) (fun _ _ m _ => m) (fun _ => PMF.pure ())
    (fun _ _ m => (PMF.pure_map (fun _ => m) ()).symm) (fun _ => True) (fun _ => True)).1 0
    emptyAdversary
  simp only [Nat.cast_zero, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-! ### The asymptotic clause -/

private noncomputable def blind : PKEScheme Bool Unit Unit Unit where
  gen := PMF.pure ((), ())
  enc _ _ := PMF.pure ()
  dec _ _ := none

private theorem pubCpaAdvantage_blind {R : Type*} (B : PubCPAAdversary Bool Unit Unit R) :
    pubCpaAdvantage blind B = 0 := by
  rw [pubCpaAdvantage_eq]
  have h : pubCpaExp blind B true = pubCpaExp blind B false := rfl
  rw [h, advantage_self, zero_div]

example : PubCPASecure (fun n => bitwiseScheme blind n) (fun _ => Unit) fun _ => True := by
  refine (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => blind) (fun n => n) (fun _ _ _ _ => ()) (fun _ => PMF.pure ())
    (fun _ _ _ => (PMF.pure_map (fun _ => ()) ()).symm) (fun _ => True) (fun _ => True)).2
    ⟨1, 0, fun n _ => by simp⟩ (fun _ _ => trivial) ?_
  intro B _
  exact negligibleAdv_zero.mono fun n => (pubCpaAdvantage_blind (B n)).le

end CSLibExtTest.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

end
