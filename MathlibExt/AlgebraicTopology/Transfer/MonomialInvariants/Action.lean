/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Diagonal
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# The finite group of monomial substitutions

Record a scaling at its *target* coordinate: $(a,s)$ sends $X_i$ to $a_{s(i)}X_{s(i)}$.
This convention agrees with the left permutation action on the normal diagonal subgroup.
-/

public noncomputable section
open MvPolynomial
namespace MonomialTransfer

variable (I F : Type*) [Field F] (d : ℕ)

@[expose] def permutes : Equiv.Perm I →* MulAut (Diag I F d) where
  toFun s := MulEquiv.arrowCongr s (.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev GroupOf := (Diag I F d) ⋊[permutes I F d] (Equiv.Perm I)
variable {I F d}

@[expose] def subst (g : GroupOf I F d) : P I F →ₐ[F] P I F :=
  (scale g.left).comp (rename g.right)

lemma subst_X (g : GroupOf I F d) (i : I) : subst g (X i) =
    C (g.left (g.right i)).val.val * X (g.right i) := by simp [subst, scale_X]

lemma subst_one : subst (1 : GroupOf I F d) = AlgHom.id _ _ := by ext1 i; simp [subst_X]

lemma subst_mul (g h : GroupOf I F d) : subst (g * h) = (subst g).comp (subst h) := by
  ext1 i; rw [AlgHom.comp_apply, subst_X, subst_X, map_mul, subst_X]
  rw [show subst g (C (h.left (h.right i)).val.val) = _ from (subst g).commutes _]
  change C ((g.left (g.right (h.right i))).val.val *
    (h.left (g.right.symm (g.right (h.right i)))).val.val) * X _ = _
  simp [mul_left_comm, mul_assoc]

/-- **Monomial substitutions form a group action by algebra automorphisms.** Take the
semidirect product of independent $d$th roots of unity in a field with the permutations of
the variables. Each element acts by a permutation followed by coordinatewise scaling; its
inverse in the semidirect product induces the inverse polynomial substitution.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the monomial group over
the prime field. The action over an arbitrary field is derived here. -/
def action : GroupOf I F d →* (P I F ≃ₐ[F] P I F) where
  toFun g := AlgEquiv.ofAlgHom (subst g) (subst g⁻¹)
    (by rw [← subst_mul, mul_inv_cancel, subst_one])
    (by rw [← subst_mul, inv_mul_cancel, subst_one])
  map_one' := by ext1 x; change subst (1 : GroupOf I F d) x = x; rw [subst_one]; rfl
  map_mul' g h := by ext1 x; change subst (g * h) x = subst g (subst h x); rw [subst_mul]; rfl

lemma action_apply (g : GroupOf I F d) (q : P I F) : action g q = subst g q := by rfl

lemma pure_scale (a : Diag I F d) (q : P I F) : subst (SemidirectProduct.inl a : GroupOf I F d) q =
    scale a q := by simp [subst]

lemma pure_rename (s : Equiv.Perm I) (q : P I F) :
    subst (SemidirectProduct.inr s : GroupOf I F d) q = rename s q := by
  have h : scale (1 : Diag I F d) = AlgHom.id _ _ := by ext1 i; simp [scale_X]
  simp [subst, h]

/-- **Order of the finite monomial group with independent scalings.** For $n$ variables
over a field containing a primitive $d$th root, $d>0$, the monomial substitution group
has $d^n n!$ elements: the diagonal subgroup supplies $n$ independent choices and the
split projection to the symmetric group supplies the permutation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the prime-field group.
The counting statement under the primitive-root hypothesis is derived here. -/
theorem group_card (n : ℕ) [NeZero d] {ζ : F} (h : IsPrimitiveRoot ζ d) :
    Nat.card (GroupOf (Fin n) F d) = d ^ n * n.factorial := by
  rw [SemidirectProduct.card, Nat.card_fun, h.card_rootsOfUnity, Nat.card_perm]; simp

lemma prime_root (p d : ℕ) [hp : Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ ζ : ZMod p, IsPrimitiveRoot ζ d := by
  have pos : 0 < p - 1 := by have := hp.out.two_le; omega
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [hcard] at hu; rw [← hu] at hd pos
  have H := IsPrimitiveRoot.orderOf (u ^ (orderOf u / d))
  rw [orderOf_pow_orderOf_div pos.ne' hd] at H
  exact ⟨_, IsPrimitiveRoot.coe_units_iff.mpr H⟩

theorem tame_order (p n d : ℕ) [hp : Fact p.Prime] (hd : d ∣ p - 1) :
    (Nat.card (GroupOf (Fin n) (ZMod p) d) : ZMod p) ≠ 0 ↔ n < p := by
  have h : 0 < p - 1 := by have := hp.out.two_le; omega
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd h).ne'⟩
  obtain ⟨ζ, hζ⟩ := prime_root p d hd
  rw [group_card n hζ, Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_mul, hp.out.dvd_factorial]
  have hn : ¬p ∣ d := fun e => (Nat.not_dvd_of_pos_of_lt h (by omega)) (e.trans hd)
  have hn' : ¬p ∣ d ^ n := fun e => hn (hp.out.dvd_of_dvd_pow e)
  simp [hn']

end MonomialTransfer
