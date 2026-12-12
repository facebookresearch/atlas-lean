/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Action
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-!
# Polynomial generators for the monomial invariants in a transfer calculation
-/

public noncomputable section
open MvPolynomial
namespace MonomialTransfer

variable (I F : Type*) [Field F] (d : ℕ)

def fixed : Subalgebra F (P I F) :=
  FixedPoints.subalgebra F (P I F) (action (I := I) (F := F) (d := d)).range

variable {I F d}

lemma fixed_iff (q : P I F) : q ∈ fixed I F d ↔ ∀ g : GroupOf I F d, subst g q = q := by
  change (∀ h : (action (I := I) (F := F) (d := d)).range, h.val q = q) ↔ _
  constructor
  · intro h g; exact (action_apply g q).symm.trans (h ⟨action g, g, rfl⟩)
  · intro h g; obtain ⟨k, hk⟩ := g.property; rw [← hk, action_apply]; exact h k

lemma mem_fixed (q : P I F) : q ∈ fixed I F d ↔
    (∀ a : Diag I F d, scale a q = q) ∧ q.IsSymmetric := by
  rw [fixed_iff]; constructor
  · intro h; exact ⟨fun a => (pure_scale a q).symm.trans (h _),
      fun s => (pure_rename s q).symm.trans (h _)⟩
  · rintro ⟨ha, hs⟩ g; change scale g.left (rename g.right q) = q; rw [hs]; exact ha _

/-- **Monomial invariants are symmetric polynomials in independent powers.** Over a field
containing a primitive $d$th root, a polynomial is fixed by independent $d$th-root scalings
and variable permutations exactly when it is obtained uniquely from a symmetric polynomial
by raising each variable to the $d$th power, for $d>0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the prime-field invariant
ring. The uniqueness statement for arbitrary index sets over fields containing a primitive $d$th
root of unity is derived here. -/
theorem invariant_normal [NeZero d] {ζ : F} (prim : IsPrimitiveRoot ζ d) (q : P I F) :
    q ∈ fixed I F d ↔ ∃! r : symmetricSubalgebra I F, expand d r.val = q := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [mem_fixed]; constructor
  · rintro ⟨ha, hs⟩
    obtain ⟨r, hr, uniq⟩ := existsUnique_expand hd q ((diagonal_iff prim q).mp ha)
    have symm : r.IsSymmetric := fun s => expand_injective hd (by rw [← rename_expand, hr, hs])
    exact ⟨⟨r, symm⟩, hr, fun t ht => Subtype.ext (uniq _ ht)⟩
  · rintro ⟨r, rfl,-⟩; refine ⟨fun a => scale_expand a _, fun s => ?_⟩
    rw [rename_expand, show rename s r.val = r.val from r.property s]

variable (I F d)

@[expose] def generators [Fintype I] {n : ℕ} (hI : Fintype.card I = n) : P (Fin n) F →ₐ[F] P I F :=
  (expand d).comp ((symmetricSubalgebra I F).val.comp (esymmAlgEquiv I F hI).toAlgHom)

lemma generators_X [Fintype I] {n : ℕ} (hI : Fintype.card I = n) (j : Fin n) :
    generators I F d hI (X j) = expand d (esymm I F (j.val + 1)) := by
  change expand d (((esymmAlgEquiv I F hI) (X j)).val) = _
  exact congrArg (fun t : symmetricSubalgebra I F => expand d t.val)
    ((esymmAlgEquiv I F hI).eq_symm_apply.mp (esymmAlgEquiv_symm_apply F hI j).symm)

/-- **Polynomial presentation of the fixed ring of the monomial group.** With $n$ variables
and a primitive $d$th root of unity, $d>0$, the full fixed subalgebra is freely generated
by the $n$ elementary symmetric polynomials in the $d$th powers of the variables. The map
from the polynomial algebra is an algebra isomorphism onto the fixed subalgebra.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the modular polynomial
invariant ring. The field-general algebra equivalence is derived here. -/
def presentation [Fintype I] {n : ℕ} (hI : Fintype.card I = n) [NeZero d] {ζ : F}
    (prim : IsPrimitiveRoot ζ d) : P (Fin n) F ≃ₐ[F] fixed I F d := by
  let e := esymmAlgEquiv I F hI
  let f := (generators I F d hI).codRestrict (fixed I F d) fun x =>
    (mem_fixed _).mpr ⟨fun a => scale_expand a _, fun s => by
      change rename s (expand d (e x).val) = _; rw [rename_expand, (e x).property s]; rfl⟩
  refine AlgEquiv.ofBijective f ⟨fun {x y} h => e.injective (Subtype.ext
    (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d)) (congrArg Subtype.val h))), ?_⟩
  intro z; obtain ⟨r, hr,-⟩ := (invariant_normal prim z.val).mp z.property
  refine ⟨e.symm r, Subtype.ext ?_⟩; change expand d (e (e.symm r)).val = z.val
  rw [AlgEquiv.apply_symm_apply, hr]

lemma presentation_read [Fintype I] {n : ℕ} (hI : Fintype.card I = n) [NeZero d] {ζ : F}
    (prim : IsPrimitiveRoot ζ d) (q : P (Fin n) F) :
    (presentation I F d hI prim q).val = generators I F d hI q := by rfl

/-- **The elementary generators on degree-two variables have degrees twice their weights.**
The $k$th generator is a sum over the $k$-element subsets of the variables, with each chosen
variable raised to the $d$th power. It is homogeneous of polynomial degree $kd$. With the
original variables placed in cohomological degree two its degree is therefore $2kd$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the generator degrees.
The explicit homogeneous-polynomial statement over a general field is derived here. -/
theorem generator_degrees [Fintype I] {n : ℕ} (hI : Fintype.card I = n) (hd : 0 < d) (j : Fin n) :
    let y := generators I F d hI (X j)
    y = ∑ s ∈ (Finset.univ : Finset I).powersetCard (j.val + 1), ∏ i ∈ s, X i ^ d ∧
    y.IsHomogeneous ((j.val + 1) * d) ∧ 2 * y.totalDegree = 2 * (j.val + 1) * d := by
  classical
  let y := generators I F d hI (X j)
  have eq : y = ∑ s ∈ (Finset.univ : Finset I).powersetCard (j.val + 1), ∏ i ∈ s, X i ^ d :=
    (generators_X I F d hI j).trans (by simp [esymm])
  have hom : y.IsHomogeneous ((j.val + 1) * d) := by
    rw [eq]; apply IsHomogeneous.sum; intro s hs
    have hcard := Finset.mem_powersetCard.mp hs
    simpa [hcard.2, Nat.mul_comm] using IsHomogeneous.prod s (fun i : I => (X (R := F) i) ^ d)
      (fun _ => d) (fun i _ => isHomogeneous_X_pow i d)
  have inj := (expand_injective (σ := I) (R := F) hd).comp
    (Subtype.val_injective.comp (esymmAlgEquiv I F hI).injective)
  have non : y ≠ 0 := by
    intro e; apply (X_ne_zero (R := F) j); apply inj
    exact e.trans ((generators I F d hI).map_zero).symm
  exact ⟨eq, hom, by rw [hom.totalDegree non, Nat.mul_assoc]⟩

/-- **Prime-field monomial invariants have generators in cohomological degrees twice $dj$.**
For a prime $p$, a divisor $d$ of $p-1$, and $n$ variables of cohomological degree two,
the monomial fixed algebra is a polynomial algebra. For $1\le j\le n$, the $j$th generator
is the sum of all products of $j$ distinct $d$th powers and has degree $2dj$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the invariant calculation
when $n<p$. The algebraic statement without this transfer bound is derived here. -/
theorem prime_presentation (p n d : ℕ) [hp : Fact p.Prime] (div : d ∣ p - 1) :
    ∃ e : P (Fin n) (ZMod p) ≃ₐ[ZMod p] fixed (Fin n) (ZMod p) d, ∀ i : Fin n,
      let j := i.val + 1
      let y := (e (X i)).val
      y = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ k ∈ s, X k ^ d ∧
      y.IsHomogeneous (j * d) ∧ 2 * y.totalDegree = 2 * j * d := by
  have hd := Nat.pos_of_dvd_of_pos div (Nat.sub_pos_of_lt hp.out.one_lt)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := prime_root p d div
  refine ⟨presentation _ _ _ (Fintype.card_fin n) hζ, fun i => ?_⟩
  dsimp only; rw [presentation_read]; exact generator_degrees _ _ _ _ hd i

end MonomialTransfer
