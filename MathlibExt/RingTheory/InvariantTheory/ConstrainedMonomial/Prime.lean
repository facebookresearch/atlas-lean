/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Presentation
import Mathlib.Tactic

/-!
# Prime-field specialization and degrees of the generators
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {F : Type*} [Field F]

private lemma primitive_prime {p d : ℕ} [hp : Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ u : rootsOfUnity d (ZMod p), IsPrimitiveRoot u d := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hz
  let v := z ^ ((p - 1) / d)
  have hv : IsPrimitiveRoot v d := by
    have h := IsPrimitiveRoot.orderOf v
    rwa [show orderOf v = d by
      unfold v; rw [← hz, orderOf_pow_orderOf_div (by have := hp.out.one_lt; omega) (hz ▸ hd)]] at h
  exact ⟨⟨v, hv.pow_eq_one⟩, IsPrimitiveRoot.coe_submonoidClass_iff.mp hv⟩

lemma elementary_formula (n d : ℕ) (i : Fin (n + 1)) : elementary F n d i =
    ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (i.val + 1), ∏ t ∈ s, X t ^ d := by
  simp [elementary, esymm]

lemma family_homogeneous (n d q : ℕ) (j : Option (Fin n)) :
    (family F n d q j).IsHomogeneous (j.elim ((n + 1) * q) (fun i => (i.val + 1) * d)) := by
  cases j with
  | none =>
    change (productPower _ F q).IsHomogeneous _; rw [product_formula]
    simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (n + 1)))
      (fun i => X (R := F) i ^ q) (fun _ => q) (fun i _ => isHomogeneous_X_pow i q)
  | some i =>
    change (elementary F n d i.castSucc).IsHomogeneous _; rw [elementary_formula]
    apply IsHomogeneous.sum; intro s hs
    simpa [((Finset.mem_powersetCard.mp hs).2), Nat.mul_comm] using
      IsHomogeneous.prod s (fun t => X (R := F) t ^ d) (fun _ => d)
        (fun t _ => isHomogeneous_X_pow t d)

/-- **Cohomological degrees of the constrained monomial generators over a prime field.**
With $n+1$ variables of cohomological degree two and $q\mid d\mid p-1$ for prime $p$, the
fixed algebra is polynomial. The lower elementary generators have cohomological degrees
$2dj$ for $1\le j\le n$, and the product-power generator has degree $2(n+1)q$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, following Example 3G.6
with fewer than $p$ variables. The invariant-ring statement without that transfer restriction
is derived here; no unrestricted topological transfer is asserted. -/
theorem prime_presentation (p n d q : ℕ) [hp : Fact p.Prime] (hqd : q ∣ d) (hd : d ∣ p - 1) :
    ∃ e : MvPolynomial (Option (Fin n)) (ZMod p) ≃ₐ[ZMod p] fixed (Fin (n + 1)) (ZMod p) d q,
      ∀ j, (e (X j)).val = family (ZMod p) n d q j ∧
        2 * (e (X j)).val.totalDegree = 2 * j.elim ((n + 1) * q) (fun i => (i.val + 1) * d) := by
  have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.out.one_lt)
  have hq := Nat.pos_of_dvd_of_pos hqd hdpos
  obtain ⟨k, rfl⟩ := hqd
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hdpos
  obtain ⟨u, hu⟩ := primitive_prime hd; let e := presentation n hq hk hu
  refine ⟨e, fun j => ⟨presentation_read .., ?_⟩⟩
  have hn : (e (X j)).val ≠ 0 := fun h => X_ne_zero j (R := ZMod p) (e.injective
    (Subtype.ext (h.trans (congrArg Subtype.val e.map_zero).symm)))
  rw [show (e (X j)).val = _ from presentation_read n hq hk hu j] at hn ⊢
  rw [(family_homogeneous n (q * k) q j).totalDegree hn]

end ConstrainedMonomial
