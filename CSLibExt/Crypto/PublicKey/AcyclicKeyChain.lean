/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Computability.Encoding
public import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Acyclic chains of encrypted secret keys

For a public-key bit-encryption scheme and a binary encoding of its secret keys, draw one
key pair at each of `L + 1` positions. At each of the `L` links, encrypt the bits of the
current secret key independently under the next public key. The public law forgets the
unencrypted secrets. Validity tests the support of each link for the given key pairs;
membership in the joint support additionally requires each pair to be in the key generator's
support. No correctness, security, or bootstrappability hypothesis is used.

The chain runs towards increasing indices, reversing the indices in Gentry's key generation.
Only the key-chain component is modeled. The PMF retains all the base key pairs and allows
zero depth and a binary encoding whose length can vary with the key.

## References

* Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing (STOC 2009), pp. 169–178,
  key generation for the leveled scheme, p. 171. https://doi.org/10.1145/1536414.1536440
* Craig Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University,
  2009, §4.1, key generation for the leveled scheme, pp. 46–47.
  https://crypto.stanford.edu/craig/craig-thesis.pdf
-/

public section

namespace Cslib.Crypto.Homomorphic

open Cslib.Crypto.Framework Computability
open scoped BigOperators ENNReal

variable {PK SK C : Type*}

private noncomputable def finProduct {α : Type*} : {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p =>
    ((p 0).bind fun x => (finProduct (Fin.tail p)).bind fun xs => PMF.pure (x, xs)).map
      (fun z => Fin.cons z.1 z.2)

private theorem map_apply_injective {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [Ne.symm (hf.ne ha')]

private theorem finProduct_apply {α : Type*} {n : ℕ} (p : Fin n → PMF α) (xs : Fin n → α) :
    finProduct p xs = ∏ i, p i (xs i) := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → α) = xs := Subsingleton.elim _ _
    simp [finProduct, h, PMF.pure_apply]
  | succ n ih =>
    let f : α × (Fin n → α) → (Fin (n + 1) → α) := fun z => Fin.cons z.1 z.2
    have hf : Function.Injective f := fun _ _ h =>
      Prod.ext (Fin.cons_inj.mp h).1 (Fin.cons_inj.mp h).2
    have hx : f (xs 0, Fin.tail xs) = xs := Fin.cons_self_tail xs
    rw [finProduct, Fin.prod_univ_succ]
    change ((p 0).bind fun x => (finProduct (Fin.tail p)).bind
      fun ys => PMF.pure (x, ys)).map f xs = _
    conv_lhs => rw [← hx]
    rw [map_apply_injective _ hf, Cslib.Probability.PMF.bind_pair_apply, ih]
    rfl

private theorem mem_support_finProduct_iff {α : Type*} {n : ℕ} (p : Fin n → PMF α)
    (xs : Fin n → α) : xs ∈ (finProduct p).support ↔ ∀ i, xs i ∈ (p i).support := by
  simp only [PMF.mem_support_iff, finProduct_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies]

private noncomputable def wordLaw (enc : Bool → PMF C) (bits : List Bool) : PMF (List C) :=
  (finProduct fun j : Fin bits.length => enc (bits.get j)).map List.ofFn

private theorem mem_support_wordLaw_iff (enc : Bool → PMF C) (bits : List Bool) (cs : List C) :
    cs ∈ (wordLaw enc bits).support ↔ List.Forall₂ (fun b c => c ∈ (enc b).support) bits cs := by
  rw [wordLaw, PMF.mem_support_map_iff, List.forall₂_iff_get]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.length_ofFn.symm, fun j hb hc => ?_⟩
    rw [List.get_ofFn]
    exact (mem_support_finProduct_iff ..).mp hf ⟨j, hb⟩
  · rintro ⟨h, hc⟩
    refine ⟨fun j => cs.get (Fin.cast h j), (mem_support_finProduct_iff ..).mpr ?_, ?_⟩
    · exact fun j => hc j j.isLt (Fin.cast h j).isLt
    · calc
        _ = List.ofFn cs.get := List.ofFn_inj'.mpr (Fin.sigma_eq_of_eq_comp_cast h rfl)
        _ = cs := cs.ofFn_get

/-- **Acyclic chain of encrypted secret keys.** Given a public-key bit-encryption scheme and
 a binary secret-key encoding, draw `L + 1` independent key pairs from key generation.
 Conditional on those draws, independently encrypt each bit of each of the first `L` secret
 keys under the next public key. Return the key pairs and the links in index order. A link is
 empty if its encoded secret is empty; depth zero gives one key pair and no links. This is the
 key-chain component of Gentry (STOC 2009, p. 171, leveled key generation; thesis §4.1,
 pp. 46–47), with the direction of indexing reversed. -/
noncomputable def acyclicKeyChain (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    (L : ℕ) : PMF ((Fin (L + 1) → PK × SK) × (Fin L → List C)) :=
  (finProduct fun _ => S.gen).bind fun keys =>
    (finProduct fun i =>
      wordLaw (S.enc (keys i.succ).1) (secretCode.encode (keys i.castSucc).2)).map
        fun links => (keys, links)

/-- **Public acyclic key chain.** The law of the public keys and links obtained by discarding
 the unencrypted secret keys from the joint law. This retains all `L + 1` public keys and all
 `L` ordered links, including the singleton public key with no links at depth zero. -/
noncomputable def publicAcyclicKeyChain (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    (L : ℕ) : PMF ((Fin (L + 1) → PK) × (Fin L → List C)) :=
  (acyclicKeyChain S secretCode L).map fun (keys, links) => (fun i => (keys i).1, links)

/-- **Validity of an acyclic key chain.** Each link lies in the support of bitwise encryption of
 the current encoded secret key under the next public key. The `Fin` indices require one fewer
 link than key pairs, so validity is vacuous at depth zero. This predicate does not check whether
 the supplied key pairs can be generated. -/
def ValidAcyclicKeyChain (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    {L : ℕ} (keys : Fin (L + 1) → PK × SK) (links : Fin L → List C) : Prop :=
  ∀ i, links i ∈ (wordLaw (S.enc (keys i.succ).1) (secretCode.encode (keys i.castSucc).2)).support

/-- **Linkwise validity.** A chain is valid exactly when each link has one ciphertext per bit
 of the encoded secret key, in order, and each ciphertext is supported by the next public key's
 encryption of its corresponding bit. -/
theorem validAcyclicKeyChain_iff (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    {L : ℕ} (keys : Fin (L + 1) → PK × SK) (links : Fin L → List C) :
    ValidAcyclicKeyChain S secretCode keys links ↔
      ∀ i, List.Forall₂ (fun b c => c ∈ (S.enc (keys i.succ).1 b).support)
        (secretCode.encode (keys i.castSucc).2) (links i) := by
  simp only [ValidAcyclicKeyChain, mem_support_wordLaw_iff]

/-- **Joint support of the acyclic chain.** A tuple can be sampled exactly when every key pair
 is supported by key generation and the tuple's links are valid. -/
theorem mem_support_acyclicKeyChain_iff (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    {L : ℕ} (keys : Fin (L + 1) → PK × SK) (links : Fin L → List C) :
    (keys, links) ∈ (acyclicKeyChain S secretCode L).support ↔
      (∀ i, keys i ∈ S.gen.support) ∧ ValidAcyclicKeyChain S secretCode keys links := by
  simp only [acyclicKeyChain, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq,
    exists_eq_right_right, mem_support_finProduct_iff, ValidAcyclicKeyChain]

/-- **Mass of a well-sized chain.** For lists with one ciphertext per encoded bit, the mass of
 a full chain is the product of the key-pair masses and all the corresponding encryption masses
 under the next public keys, with empty products equal to one. -/
theorem acyclicKeyChain_apply (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    {L : ℕ} (keys : Fin (L + 1) → PK × SK)
    (ct : (i : Fin L) → Fin (secretCode.encode (keys i.castSucc).2).length → C) :
    acyclicKeyChain S secretCode L (keys, fun i => List.ofFn (ct i)) =
      (∏ i, S.gen (keys i)) *
        ∏ i, ∏ j, S.enc (keys i.succ).1
          ((secretCode.encode (keys i.castSucc).2).get j) (ct i j) := by
  change ((finProduct fun _ => S.gen).bind fun ks =>
    (finProduct fun i => wordLaw (S.enc (ks i.succ).1) (secretCode.encode (ks i.castSucc).2)).bind
      fun cs => PMF.pure (ks, cs)) _ = _
  rw [Cslib.Probability.PMF.bind_pair_apply, finProduct_apply, finProduct_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [wordLaw, map_apply_injective _ List.ofFn_injective, finProduct_apply]

/-- **Mass of a public acyclic chain.** The probability mass at the given public keys and links
is the sum of the joint masses over all secret-key tuples completing those public keys, keeping
the links fixed. The sum includes every completion, with zero mass for unsupported chains. -/
theorem publicAcyclicKeyChain_apply (S : PKEScheme Bool PK SK C) (secretCode : Encoding SK Bool)
    {L : ℕ} (pks : Fin (L + 1) → PK) (links : Fin L → List C) :
    publicAcyclicKeyChain S secretCode L (pks, links) =
      ∑' sks : Fin (L + 1) → SK,
        acyclicKeyChain S secretCode L (fun i => (pks i, sks i), links) := by
  classical
  let project (x : (Fin (L + 1) → PK × SK) × (Fin L → List C)) := (fun i => (x.1 i).1, x.2)
  let e : (Fin (L + 1) → SK) ≃ {x // project x = (pks, links)} :=
    { toFun := fun sks => ⟨(fun i => (pks i, sks i), links), rfl⟩
      invFun := fun x i => (x.val.1 i).2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨keys, cs⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl }
  let joint := acyclicKeyChain S secretCode L
  change (joint.map project) (pks, links) = ∑' sks, joint (e sks).val
  rw [PMF.map_apply, e.tsum_eq (fun x => joint x.val)]
  refine (tsum_congr fun x => ?_).trans
    (tsum_subtype {x | project x = (pks, links)} (fun x => joint x)).symm
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp_all [eq_comm]

/-- **Public support of the acyclic chain.** Public keys and links can be sampled exactly when
 some secret keys complete them to supported key pairs with valid links. -/
theorem mem_support_publicAcyclicKeyChain_iff (S : PKEScheme Bool PK SK C)
    (secretCode : Encoding SK Bool) {L : ℕ} (pks : Fin (L + 1) → PK) (links : Fin L → List C) :
    (pks, links) ∈ (publicAcyclicKeyChain S secretCode L).support ↔
      ∃ sks : Fin (L + 1) → SK, (∀ i, (pks i, sks i) ∈ S.gen.support) ∧
        ValidAcyclicKeyChain S secretCode (fun i => (pks i, sks i)) links := by
  rw [publicAcyclicKeyChain, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨keys, cs⟩, h, he⟩
    change ((fun i => (keys i).1), cs) = (pks, links) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨fun i => (keys i).2, (mem_support_acyclicKeyChain_iff ..).mp h⟩
  · rintro ⟨sks, hk, hc⟩
    exact ⟨(fun i => (pks i, sks i), links), (mem_support_acyclicKeyChain_iff ..).mpr ⟨hk, hc⟩,
      rfl⟩

end Cslib.Crypto.Homomorphic
