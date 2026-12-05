/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hkdf
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hpke
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.DelegatedCredential
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.ExportedAuthenticator
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzHkdf
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzHpke
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzDelegatedCredential
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzExportedAuthenticator

/-!
# A concrete stand-in hash

`toy L B` returns the first `L` octets of its input padded with zeros. It is not a hash; it
only gives the opaque `H` concrete values so that `decide` can evaluate the definitions on
small inputs. Every theorem in `Hkdf` holds for any `H`, so instantiating them here checks
nothing about SHA-2.
-/

namespace HkdfTest

open Hkdf
open scoped Hkdf

/-- A stand-in hash with output length `L` and block length `B`: it pads or truncates its input. -/
def toy (L B : Nat) : HashFn := ⟨B, L, fun m => (m ++ zeros L).take L⟩

theorem toy_wf {L B : Nat} (h0 : 0 < L) (hLB : L ≤ B) : (toy L B).WF where
  len m := by simp [toy, zeros]
  pos := h0
  le := hLB

/-- SHA-256-shaped (`L = 32`, `B = 64`). -/
abbrev toy256 : HashFn := toy 32 64

/-- A family with SHA-2 output and block lengths. -/
def toyFamily : HashFamily := ⟨toy 32 64, toy 48 128, toy 64 128⟩

theorem toyFamily_wf : toyFamily.WF where
  sha256 := toy_wf (by decide) (by decide)
  sha384 := toy_wf (by decide) (by decide)
  sha512 := toy_wf (by decide) (by decide)
  len256 := rfl
  len384 := rfl
  len512 := rfl
  blk256 := rfl
  blk384 := rfl
  blk512 := rfl

end HkdfTest
