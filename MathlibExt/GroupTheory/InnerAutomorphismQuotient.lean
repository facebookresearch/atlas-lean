/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Inner automorphisms and the quotient by the center

Conjugation has kernel the center. The first isomorphism theorem then identifies the quotient
by the center with the subgroup of inner automorphisms, sending each coset to conjugation by
its representative.

## References

* J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 3, “Automorphisms of groups”, p. 43.
-/

public section

namespace MathlibExt.GroupTheory

/-- **Inner automorphisms are the quotient by the center.** For every group `G`, the kernel of
`MulAut.conj : G →* MulAut G` is `Subgroup.center G`. Thus the quotient by the center is
multiplicatively isomorphic to the range of conjugation (the subgroup of inner automorphisms),
by an isomorphism that sends the coset of each `g` to conjugation by `g`.

See Milne, *Group Theory*, Chapter 3, “Automorphisms of groups”, p. 43. -/
theorem ker_conj_and_quotient_center_equiv_range_conj (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G ∧
      ∃ e : (G ⧸ Subgroup.center G) ≃* (MulAut.conj (G := G)).range,
        ∀ g : G, (e (QuotientGroup.mk g) : MulAut G) = MulAut.conj g := by
  have hker : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have hx : g * x * g⁻¹ = x := congrArg (fun f : MulAut G ↦ f x) h
      exact (mul_inv_eq_iff_eq_mul.mp hx).symm
    · intro h
      apply DFunLike.ext
      intro x
      exact mul_inv_eq_iff_eq_mul.mpr (h x).symm
  refine ⟨hker, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj), fun g ↦ ?_⟩⟩
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end MathlibExt.GroupTheory
