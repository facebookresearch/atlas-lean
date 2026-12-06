/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.SymbolicProtocols.Cascade

public section

namespace Cslib.Security.SymbolicProtocols

/-- **Security of two-party cascade protocols.** Encryption and decryption for a user are
inverse generators of `FreeGroup User`; signed letters distinguish the two operators, and
free-group reduction supplies the unique reduced word. Operator occurrence is membership
in the list of signed letters. `CascadeProtocol` has a nonempty
initiator sequence and a responder sequence of the same length or one shorter. Its reduced
role templates allow both public encryptions and only the acting party's private decryption.
Substitution preserves signs and order and gives reduced words for distinct users.

For pairwise distinct initiator `x`, responder `y`, and saboteur `z`, the transcript starts
with the first initiator block and alternates responder and initiator blocks by left
multiplication. Available blocks comprise every public encryption, `z`'s own decryption,
every later initiator block, and every responder block, instantiated at any ordered pair of
distinct users. The protocol is secure exactly when no finite list of available blocks,
including the empty list, cancels any transcript coefficient to the identity. Individual
protocol blocks may be empty.

This is the characterization of security in Definition 3.
See D. Dolev and A. C. Yao, *On the Security of Public Key Protocols*, IEEE Transactions on
Information Theory 29(2):198–208 (1983), Section II-A and Section II-B, Definitions 1–3
(p. 200). The nonempty initiator sequence and distinct users are explicit model conditions. -/
theorem_wanted cascadeProtocol_secure_iff_no_cancelling_word {User : Type*}
    (T : CascadeProtocol) (x y z : User) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    T.Secure x y z hxy hxz hyz ↔
      ¬ ∃ gs : List (FreeGroup User),
        (∀ g ∈ gs, g ∈ T.generators z) ∧
        ∃ n ∈ T.transcript x y, gs.prod * n = 1

end Cslib.Security.SymbolicProtocols
