/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Teichmuller

/-!
# Teichmüller representatives

Let `O` be a local ring that is complete for its maximal ideal and whose residue field `k` is
perfect of characteristic `p`. The reduction map `O → k` has exactly one multiplicative section.
It is Mathlib's Teichmüller map `Perfection.teichmuller₀` composed with the identification of `k`
with its perfection; uniqueness follows from the characterization `Perfection.teichmuller₀_spec`,
since a multiplicative section sends `a` to the `p ^ n`-th power of a lift of the `p ^ n`-th root
of `a`.

## Main results

* `IsDiscreteValuationRing.existsUnique_multiplicative_section_residue`: for a complete discrete
  valuation ring whose residue field is perfect of characteristic `p > 0`, the reduction map to the
  residue field has a unique multiplicative section.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version, archived
  at <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Definition 1.16, p. 7; Proposition 1.21 and its proof, p. 8; Remark 1.22, p. 9.
-/

@[expose] public section

open IsLocalRing

namespace IsLocalRing

-- A multiplicative map commutes with positive powers.
private theorem map_pow_succ_of_map_mul {M N : Type*} [Monoid M] [Monoid N] {s : M → N}
    (hs : ∀ a b, s (a * b) = s a * s b) (a : M) (k : ℕ) :
    s (a ^ (k + 1)) = s a ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, hs, ih, ← pow_succ]

-- The general statement: a local ring complete for its maximal ideal, with perfect residue field
-- of prime characteristic `p`, has a unique multiplicative section of the reduction map.
private theorem existsUnique_multiplicative_section_residue_of_isAdicComplete
    (O : Type*) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p] :
    ∃! s : ResidueField O → O,
      (∀ a b, s (a * b) = s a * s b) ∧ ∀ a, residue O (s a) = a := by
  have : CharP (O ⧸ maximalIdeal O) p := ‹CharP (ResidueField O) p›
  let e : ResidueField O →* Perfection (O ⧸ maximalIdeal O) p :=
    Perfection.liftMonoidHom p (ResidueField O) (ResidueField O) (MonoidHom.id _)
  have he : ∀ a, Perfection.coeff (O ⧸ maximalIdeal O) p 0 (e a) = a := fun a =>
    Perfection.coeffMonoidHom_zero_liftMonoidHom p (MonoidHom.id _) a
  refine ⟨fun a => Perfection.teichmuller₀ p (maximalIdeal O) (e a),
    ⟨fun a b => by simp only [map_mul], fun a => ?_⟩, ?_⟩
  · exact (Perfection.mk_teichmuller₀ (e a)).trans (he a)
  · rintro s' ⟨hmul, hres⟩
    funext a
    symm
    refine Perfection.teichmuller₀_spec fun n =>
      ⟨s' (Perfection.coeff (O ⧸ maximalIdeal O) p n (e a)), hres _, ?_⟩
    have hroot : Perfection.coeff (O ⧸ maximalIdeal O) p n (e a) ^ p ^ n = a :=
      (Perfection.coeffMonoidHom_pow_p_pow_self (e a) n).trans (he a)
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    have key : ∀ c : ResidueField O, c ^ p ^ n = a → s' c ^ p ^ n = s' a := by
      intro c hc
      rw [hk, ← map_pow_succ_of_map_mul hmul, ← hk, hc]
    rw [key _ hroot]

end IsLocalRing

namespace IsDiscreteValuationRing

/-- **Teichmüller representatives of a complete discrete valuation ring** (Fontaine–Ouyang,
*Theory of p-adic Galois Representations*, Proposition 1.21 and its proof, p. 8; Definition 1.16,
p. 7; Remark 1.22, p. 9). Let $\mathcal{O}$ be a discrete valuation ring that is complete for the
adic topology of its maximal ideal $\mathfrak{m}$, as the ring of integers of a complete discretely
valued field is, and suppose its residue field $k = \mathcal{O}/\mathfrak{m}$ is perfect of
characteristic $p > 0$. Then the reduction map $\mathcal{O} \to k$ has a unique multiplicative
section: there is exactly one map $s \colon k \to \mathcal{O}$ with $s(ab) = s(a)s(b)$ and
$s(a) \equiv a \pmod{\mathfrak{m}}$ for all $a, b \in k$. The element $s(a)$ is the Teichmüller
representative of $a$. The proof goes through the same statement for every local ring that is
complete for its maximal ideal and has perfect residue field of characteristic $p$, derived
here. -/
theorem existsUnique_multiplicative_section_residue
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (p : ℕ) (hp : 0 < p)
    [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p] :
    ∃! s : ResidueField O → O,
      (∀ a b, s (a * b) = s a * s b) ∧ ∀ a, residue O (s a) = a := by
  have : Fact p.Prime :=
    ⟨(CharP.char_is_prime_or_zero (ResidueField O) p).resolve_right hp.ne'⟩
  exact IsLocalRing.existsUnique_multiplicative_section_residue_of_isAdicComplete O p

end IsDiscreteValuationRing
