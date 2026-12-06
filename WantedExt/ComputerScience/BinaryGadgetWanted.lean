/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Lattice.GadgetMatrix

/-! # The binary gadget vector and gadget matrix -/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Lattice

open scoped Kronecker Matrix

/-- **The binary gadget vector and gadget matrix.** At modulus `q = 2 ^ w`, the gadget
vector has entries `2 ^ j`, and the gadget matrix is the Kronecker product of the identity
with its transpose, with columns indexed by `(block, bit)`. Bit decomposition lists exactly
`w` binary digits of each canonical representative, least significant first. Multiplication
by the gadget matrix reconstructs vectors and, columnwise, matrices. Right multiplication
of a row vector lists the powers-of-two multiples of its coordinates.

Sources: Daniele Micciancio and Chris Peikert, *Trapdoors for Lattices: Simpler, Tighter,
Faster, Smaller*, EUROCRYPT 2012, §2; Craig Gentry, Amit Sahai and Brent Waters,
*Homomorphic Encryption from Learning with Errors: Conceptually-Simpler,
Asymptotically-Faster, Attribute-Based*, CRYPTO 2013, §§1.3 and 2.3.

Here `G⁻¹` denotes bit decomposition, not a matrix inverse. The operations are the
power-of-two modulus specialization of GSW's `BitDecomp` and `Powersof2`, using `w` bits
and the transposed, columnwise convention; GSW uses `⌊log₂ q⌋ + 1` bits and works rowwise.
The identities also cover zero width and zero blocks, extending the positive dimensions
and modulus at least two of Micciancio–Peikert. No finiteness assumption on the column
index type is needed. -/
theorem_wanted binaryGadget (ℓ w : ℕ) {ι : Type*}
    (u s : Fin ℓ → ZMod (2 ^ w)) (U : Matrix (Fin ℓ) ι (ZMod (2 ^ w))) :
    (∀ j : Fin w, gadgetVector w j = (2 ^ (j : ℕ) : ℕ)) ∧
    gadgetMatrix ℓ w =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod (2 ^ w))) ⊗ₖ
        Matrix.replicateRow Unit (gadgetVector w)).submatrix (fun i ↦ (i, ())) id ∧
    (∀ (i k : Fin ℓ) (j : Fin w),
      gadgetMatrix ℓ w i (k, j) = if i = k then gadgetVector w j else 0) ∧
    (∀ (i : Fin ℓ) (j : Fin w),
      bitDecomp u (i, j) = ((u i).val / 2 ^ (j : ℕ) % 2 : ℕ)) ∧
    (∀ p : Fin ℓ × Fin w, bitDecomp u p = 0 ∨ bitDecomp u p = 1) ∧
    gadgetMatrix ℓ w *ᵥ bitDecomp u = u ∧
    gadgetMatrix ℓ w * Matrix.of (fun p j ↦ bitDecomp (U.col j) p) = U ∧
    (∀ (i : Fin ℓ) (j : Fin w),
      (s ᵥ* gadgetMatrix ℓ w) (i, j) = s i * 2 ^ (j : ℕ))

end Cslib.Crypto.PublicKey.Lattice

end
