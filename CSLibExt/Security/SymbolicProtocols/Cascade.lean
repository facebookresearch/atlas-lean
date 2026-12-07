/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Batteries.Data.List.Interleave
import Mathlib.Algebra.Group.Submonoid.Membership

/-!
# Cascade protocols

A uniform two-party protocol specifies words of signed role placeholders. After substituting users
for the roles, `FreeGroup User` represents composition of the unary operators modulo the two
adjacent inverse cancellations. `FreeGroup.reduce` gives the reduced word, and membership in the
list of signed letters represents operator occurrence (the paper's $\mathrm{It}$).

The transcript records the operator applied to the original plaintext at each message, not the
plaintext itself. Security is a predicate for a triple of distinct users. It uses a submonoid,
not a subgroup: availability of an operator does not imply availability of its inverse.

## References

* Danny Dolev and Andrew C. Yao, *On the Security of Public Key Protocols*,
  *IEEE Transactions on Information Theory* 29(2):198–208, 1983,
  Section II-A and Section II-B, Definitions 1–3 (p. 200).
  <https://www.cs.huji.ac.il/~dolev/pubs/dolev-yao-ieee-01056650.pdf>
-/

@[expose] public section

namespace Cslib.Security.SymbolicProtocols

/-- **Two-party cascade protocol.** A nonempty list of initiator words $\bar\alpha_i$ and a
list of responder words $\bar\beta_j$ of the same length or one shorter. A letter `(role, sign)`
has role `false` for the initiator and `true` for the responder, and sign `true` for encryption
and `false` for decryption. Each word is reduced, and each party's words may use either encryption
placeholder but only its own decryption placeholder. Individual words may be empty. See Dolev
and Yao, *On the Security of Public Key Protocols*, Section II-B, Definition 1 (p. 200). -/
structure CascadeProtocol where
  alpha : List (List (Bool × Bool))
  beta : List (List (Bool × Bool))
  alpha_ne_nil : alpha ≠ []
  length_beta : beta.length = alpha.length ∨ beta.length + 1 = alpha.length
  alpha_valid : ∀ w ∈ alpha, (true, false) ∉ w ∧ FreeGroup.IsReduced w
  beta_valid : ∀ w ∈ beta, (false, false) ∉ w ∧ FreeGroup.IsReduced w

namespace CascadeProtocol

variable {User : Type*}

/-- **Role substitution.** Replace the initiator and responder placeholders in `w` by `x`
and `y`, respectively, preserving the signs and order; no cancellation is performed. This
operation also accepts equal users, but the protocol model uses distinct ones. See Dolev and
Yao, *On the Security of Public Key Protocols*, Section II-B, Definition 1 (p. 200). -/
def instantiate (x y : User) (w : List (Bool × Bool)) : List (User × Bool) :=
  w.map fun (role, sign) => (cond role y x, sign)

/-- **Substitution of the empty word.** Substitution for any two users leaves the empty word
empty. -/
@[simp] theorem instantiate_nil (x y : User) : instantiate x y [] = [] := rfl

/-- **Substitution at a leading letter.** Substitution preserves its sign and places it before
all letters of the substituted tail. -/
@[simp] theorem instantiate_cons (x y : User) (role sign : Bool) (w : List (Bool × Bool)) :
    instantiate x y ((role, sign) :: w) = (cond role y x, sign) :: instantiate x y w := rfl

/-- **Reduced words after substitution.** For distinct users, substitution preserves
reducedness of the placeholder word. -/
theorem instantiate_isReduced {x y : User} (hxy : x ≠ y) {w : List (Bool × Bool)}
    (hw : FreeGroup.IsReduced w) : FreeGroup.IsReduced (instantiate x y w) := by
  have hinj : Function.Injective (fun b : Bool => cond b y x) := by
    intro a b h
    cases a <;> cases b <;> simp_all [Ne.symm hxy]
  unfold instantiate FreeGroup.IsReduced at *
  rw [List.isChain_map]
  exact hw.imp fun _ _ h hab => h (hinj hab)

/-- **Cascade transcript.** The coefficients $N_1(X,Y),\ldots,N_{t+t'}(X,Y)$, with no
initial identity entry, for initiator `x` and responder `y`. Start with the first instantiated
initiator word and left-multiply by the later instantiated words in alternating order. This
list operation is defined even for equal users. See Dolev and Yao, *On the Security of Public
Key Protocols*, Section II-B, Definition 2 (p. 200). -/
def transcript (T : CascadeProtocol) (x y : User) : List (FreeGroup User) :=
  ((T.alpha.interleave T.beta).scanl (fun g w => FreeGroup.mk (instantiate x y w) * g) 1).tail

/-- **Cascade transcript from its first message.** If `a` is the first initiator word and
`as` is its remaining list, the transcript starts at the instantiation of `a` and scans the
responder words interleaved with `as`, left-multiplying by each successive word. -/
theorem transcript_eq_scanl (T : CascadeProtocol) (x y : User) {a : List (Bool × Bool)}
    {as : List (List (Bool × Bool))} (ha : T.alpha = a :: as) :
    T.transcript x y = (T.beta.interleave as).scanl
      (fun g w => FreeGroup.mk (instantiate x y w) * g) (FreeGroup.mk (instantiate x y a)) := by
  simp only [transcript, ha, List.cons_interleave, List.scanl_cons, List.tail_cons, mul_one]

/-- **Available operator blocks.** The generator set for a user `z`: every encryption, `z`'s
decryption, and all instantiated initiator words after the first and all instantiated responder
words, using any ordered pair of distinct users (which may include `z`). See Dolev and Yao,
*On the Security of Public Key Protocols*, Section II-B, Definition 3 (p. 200). -/
def generators (T : CascadeProtocol) (z : User) : Set (FreeGroup User) :=
  Set.range FreeGroup.of ∪ insert (FreeGroup.of z)⁻¹
    {g | ∃ a b : User, a ≠ b ∧
      g ∈ ((T.alpha.tail ++ T.beta).map fun w => FreeGroup.mk (instantiate a b w))}

/-- **Membership in the generator set.** A generator is an encryption, `z`'s decryption, a
later initiator block, or a responder block. In the last two cases the block is instantiated at
an ordered pair of distinct users. -/
theorem mem_generators_iff (T : CascadeProtocol) (z : User) (g : FreeGroup User) :
    g ∈ T.generators z ↔ (∃ a, FreeGroup.of a = g) ∨ g = (FreeGroup.of z)⁻¹ ∨
      (∃ a b w, a ≠ b ∧ w ∈ T.alpha.tail ∧ FreeGroup.mk (instantiate a b w) = g) ∨
      (∃ a b w, a ≠ b ∧ w ∈ T.beta ∧ FreeGroup.mk (instantiate a b w) = g) := by
  simp only [generators, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_ofPred_eq,
    List.mem_map, List.mem_append, or_and_right, and_or_left, exists_or]
  simp only [← exists_and_left]

/-- **Security of a cascade protocol.** For pairwise distinct users `x`, `y`, and `z`, the
protocol is secure if no transcript coefficient has its inverse in the submonoid generated by
`T.generators z`. In particular the empty product is allowed in this submonoid. See Dolev and
Yao, *On the Security of Public Key Protocols*, Section II-B, Definition 3 (p. 200). -/
def Secure (T : CascadeProtocol) (x y z : User) (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z) :
    Prop :=
  ∀ n ∈ T.transcript x y, n⁻¹ ∉ Submonoid.closure (T.generators z)

/-- **Security as absence of a cancelling word.** For the distinct users `x`, `y`, and `z`,
security says that no finite list of available blocks (including the empty list), composed in
order on the left of any transcript coefficient, reduces to the identity. -/
theorem secure_iff_no_product (T : CascadeProtocol) (x y z : User) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : T.Secure x y z hxy hxz hyz ↔
      ∀ n ∈ T.transcript x y, ∀ gs : List (FreeGroup User),
        (∀ g ∈ gs, g ∈ T.generators z) → gs.prod * n ≠ 1 := by
  simp only [Secure, ← SetLike.mem_coe, Submonoid.closure_eq_image_prod, Set.mem_image,
    Set.mem_ofPred_eq, not_exists, not_and, eq_inv_iff_mul_eq_one]

end CascadeProtocol
end Cslib.Security.SymbolicProtocols
