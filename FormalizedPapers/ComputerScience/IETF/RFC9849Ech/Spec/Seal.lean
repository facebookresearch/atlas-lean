/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hpke
import FormalizedPapers.ComputerScience.IETF.RFC9849Ech.Spec.OuterExtensions

/-!
# RFC 9849 §6.1 and §6.1.5: the HPKE context

The client seals EncodedClientHelloInner with `SetupBaseS(pkR, "tls ech" || 0x00 || ECHConfig)`
(§6.1). After HelloRetryRequest it seals the second ClientHelloInner with the same context
(§6.1.5), so that Seal uses the context's next nonce. HPKE itself is the RFC 9180 module of
the `RFC5869Hkdf` development (`Hkdf.Spec.Hpke`), at the nonce level.
-/

namespace Rfc9849.Ech

open Hkdf Hkdf.Spec.Hpke

/-- §4 `ECHConfig` for version `0xfe0d`: `uint16 version`, `uint16 length`, `contents`;
`none` when `contents` does not fit the `uint16` length (`i2osp` fails). -/
def echConfigBytes (contents : Bytes) : Option Bytes :=
  (i2osp contents.length 2).map fun len => be ECH 2 ++ len ++ contents

/-- §6.1 HPKE `info`: `"tls ech" || 0x00 || ECHConfig`. -/
def echInfo (echConfig : Bytes) : Bytes := utf8 "tls ech" ++ [0] ++ echConfig

/-- §6.1.5: the nonce of the Seal for the second ClientHelloInner, made with the context
that sealed the first one. -/
def secondSealNonce (nn : Nat) (c : Context) : Except Error Bytes := do
  let (_, c1) ← sealNonce nn c
  let (n2, _) ← sealNonce nn c1
  pure n2

/-- The `ECHConfig` framing exists exactly when `contents` fits the `uint16` length. -/
theorem echConfigBytes_isSome_iff (contents : Bytes) :
    (echConfigBytes contents).isSome = true ↔ contents.length < 65536 := by
  unfold echConfigBytes i2osp
  by_cases h : contents.length < 256 ^ 2
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun hf => absurd hf (by simp), fun hl => absurd hl h⟩

/-- §6.1.5 on the context §6.1 set up (sequence number 0): the second Seal uses the nonce for
sequence number 1, `xor(base_nonce, I2OSP(1, Nn))`. -/
theorem secondSealNonce_eq (nn : Nat) (c : Context) (hseq : c.seq = 0) (hnn : 1 ≤ nn) :
    secondSealNonce nn c = .ok (computeNonce { c with seq := 1 } nn) := by
  have h1 : ¬ (2 ^ (8 * nn) - 1 ≤ c.seq) := by
    have : 2 ^ 8 ≤ 2 ^ (8 * nn) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : ¬ (2 ^ (8 * nn) - 1 ≤ c.seq + 1) := by
    have : 2 ^ 8 ≤ 2 ^ (8 * nn) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold secondSealNonce sealNonce incrementSeq
  rw [ite_eq_right h1]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right h2, hseq]

/-- §6.1.5 with RFC 9180's `Nn`-octet base nonce: the second Seal's nonce differs from the
first Seal's, which used `computeNonce c nn`, so continuing the context reuses no nonce. -/
theorem secondSealNonce_ne_first (nn : Nat) (c : Context) (hseq : c.seq = 0) (hnn : 1 ≤ nn)
    (hlen : c.baseNonce.length = nn) :
    secondSealNonce nn c ≠ .ok (computeNonce c nn) := by
  rw [secondSealNonce_eq nn c hseq hnn]
  intro h
  have hn : computeNonce { c with seq := 1 } nn = computeNonce c nn := Except.ok.inj h
  have hpow : 2 ≤ 2 ^ (8 * nn) := by
    have : 2 ^ 1 ≤ 2 ^ (8 * nn) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have := computeNonce_inj (c₁ := { c with seq := 1 }) (c₂ := c) rfl hlen (by simp; omega)
    (by rw [hseq]; omega) hn
  simp [hseq] at this

end Rfc9849.Ech
