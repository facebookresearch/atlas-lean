/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Embedding.Basic
public import MathlibExt.InformationTheory.PrefixFree

/-!
# Prefix-free encoding of messages

An encoding from an arbitrary message type to lists of blocks over an arbitrary alphabet is
bounded prefix-free if it is injective, no output is a proper prefix of another, and the lengths
of all outputs are at most the given natural-number bound. The bound can be zero: the empty
list may be a codeword, but cannot coexist with a second message's codeword.

For lists of at most $n$ blocks, if the alphabet can represent each count from $0$ through $n$
by a distinct block, prepending that block gives such an encoding with bound $n+1$. This is the
single-block case of the length-prepending example in the reference.

## References

* Mihir Bellare, Ran Canetti and Hugo Krawczyk, *Pseudorandom Functions Revisited: The Cascade
  Construction and its Concrete Security*, Proceedings of the 37th Annual Symposium on Foundations
  of Computer Science (FOCS 1996), IEEE, 1996, pp. 514–523, Sections 3–4.
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey

open MathlibExt.InformationTheory (IsPrefixFree)

/-- **Prefix-free encoding of messages.** For arbitrary message type $M$, block alphabet $X$
 and natural-number bound $\ell$, an encoding $M \to \operatorname{List}(X)$ is bounded prefix-free
 if it is injective, no codeword is a proper prefix of another, and every codeword has length at
 most $\ell$. Empty codewords are allowed, but by `IsPrefixFree.eq_of_mem_nil` an empty
 codeword precludes any other message.

See Bellare, Canetti and Krawczyk (FOCS 1996), Sections 3–4. -/
def IsBoundedPrefixFreeEncoding {M X : Type*} (ℓ : ℕ) (encode : M → List X) : Prop :=
  IsPrefixFree encode ∧ ∀ m, (encode m).length ≤ ℓ

/-- **Injectivity, proper prefixes and the length bound.** An encoding is bounded prefix-free
 with bound $\ell$ exactly when it is injective, any two codewords related by the prefix relation
 are equal, and every codeword has length at most $\ell$. -/
theorem isBoundedPrefixFreeEncoding_iff {M X : Type*} {ℓ : ℕ} {encode : M → List X} :
    IsBoundedPrefixFreeEncoding ℓ encode ↔
      Function.Injective encode ∧
        (∀ ⦃a b : M⦄, encode a <+: encode b → encode a = encode b) ∧
        ∀ m, (encode m).length ≤ ℓ := by
  constructor
  · rintro ⟨hprefix, hlength⟩
    refine ⟨hprefix.injective, ?_, hlength⟩
    intro a b h
    exact congrArg encode (hprefix.eq_of_isPrefix h)
  · rintro ⟨hinj, hprefix, hlength⟩
    refine ⟨?_, hlength⟩
    intro a b hne h
    exact hne (hinj (hprefix h))

/-- **Prepending the block count.** Suppose each count in $\{0,\ldots,n\}$ is represented by a
 distinct block of an alphabet $X$. On lists of at most $n$ blocks, prepending the corresponding
 count block gives a bounded prefix-free encoding with bound $n+1$, including the header block.
 The empty list is encoded as the single block representing $0$.

This is the one-block length-header example of Bellare, Canetti and Krawczyk (FOCS 1996),
Sections 3–4. -/
theorem isBoundedPrefixFreeEncoding_prepend_block_count {X : Type*} {n : ℕ}
    (header : Fin (n + 1) ↪ X) :
    IsBoundedPrefixFreeEncoding (n + 1) (fun xs : {xs : List X // xs.length ≤ n} =>
      header ⟨xs.val.length, Nat.lt_succ_of_le xs.property⟩ :: xs.val) := by
  refine ⟨?_, fun xs => Nat.succ_le_succ xs.property⟩
  intro xs ys hne hprefix
  obtain ⟨hhead, htail⟩ := List.cons_prefix_cons.mp hprefix
  have hlength : xs.val.length = ys.val.length := congrArg Fin.val (header.injective hhead)
  exact hne (Subtype.ext (htail.eq_of_length hlength))

end Cslib.Crypto.SymmetricKey
