/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Scalar invariants in the exterior–polynomial lens-space cohomology algebra

The two generators have degrees one and two and carry the same scalar character. The odd
coefficient therefore has a different weight from the even coefficient of the same power.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324.
-/

public noncomputable section

open Polynomial TrivSqZeroExt

namespace AlgebraicTopology.LensInvariants

variable {K : Type*}

local notation "A" => DualNumber K[X]

section Scaling

variable [CommRing K]

private def substitution (f : K[X] →ₐ[K] K[X]) (c : K[X]) : A →ₐ[K] A :=
  DualNumber.lift ⟨((inlAlgHom K K[X] K[X]).comp f, inr c), inr_mul_inr _ _ _,
    fun _ => Commute.all ..⟩

private lemma fst_sub (f : K[X] →ₐ[K] K[X]) (c) (z : A) :
    (substitution f c z).fst = f z.fst := by
  simp [substitution, DualNumber.lift_apply_apply]

private lemma snd_sub (f : K[X] →ₐ[K] K[X]) (c) (z : A) :
    (substitution f c z).snd = f z.snd * c := by
  simp [substitution, DualNumber.lift_apply_apply]

/-- **Simultaneous scaling of the two lens cohomology generators.** Write a class in
$K[\beta]\oplus\alpha K[\beta]$, with $\alpha^2=0$, as $P(\beta)+\alpha Q(\beta)$.
For a commutative ring $K$, a unit $u$ sends this class to $P(u\beta)+u\alpha Q(u\beta)$.
Here $\alpha$ and $\beta$ have cohomological degrees one and two, respectively.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324, for odd prime fields.
The scalar action over an arbitrary commutative ring is derived here. -/
def scale (u : Kˣ) : A →ₐ[K] A := substitution (aeval (C (u : K) * X)) (C (u : K))

lemma scale_fst (u : Kˣ) (z : A) (k : ℕ) :
    (scale u z).fst.coeff k = z.fst.coeff k * (u : K) ^ k := by
  rw [scale, fst_sub]; exact comp_C_mul_X_coeff ..

lemma scale_snd (u : Kˣ) (z : A) (k : ℕ) :
    (scale u z).snd.coeff k = z.snd.coeff k * (u : K) ^ (k + 1) := by
  rw [scale, snd_sub, coeff_mul_C]; change ((z.snd.comp _).coeff k) * _ = _
  rw [comp_C_mul_X_coeff, pow_succ, mul_assoc]

private lemma scale_one (z : A) : scale 1 z = z := by
  apply TrivSqZeroExt.ext <;> apply AddMonoidAlgebra.ext <;> ext k
  · simp [scale_fst]
  · simp [scale_snd]

private lemma scale_mul (u v : Kˣ) (z : A) : scale (u * v) z = scale u (scale v z) := by
  apply TrivSqZeroExt.ext <;> apply AddMonoidAlgebra.ext <;> ext k
  · rw [scale_fst, scale_fst, scale_fst, Units.val_mul, mul_pow]; ring
  · rw [scale_snd, scale_snd, scale_snd, Units.val_mul, mul_pow]; ring

private def scaleAut (u : Kˣ) : A ≃ₐ[K] A := AlgEquiv.ofAlgHom (scale u) (scale u⁻¹)
  (AlgHom.ext fun z => by simp only [AlgHom.comp_apply, ← scale_mul, mul_inv_cancel,
    scale_one, AlgHom.id_apply])
  (AlgHom.ext fun z => by simp only [AlgHom.comp_apply, ← scale_mul, inv_mul_cancel,
    scale_one, AlgHom.id_apply])

/-- **Scalar units act by automorphisms of the exterior–polynomial algebra.** Over a
commutative ring $K$, simultaneously multiplying the polynomial variable and the square-zero
generator by $u$ defines a group homomorphism from $K^\times$ to the algebra automorphisms.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324, for odd prime
fields. The action for arbitrary commutative rings is derived here. -/
def representation : Kˣ →* (A ≃ₐ[K] A) where
  toFun := scaleAut
  map_one' := AlgEquiv.ext (scale_one ·)
  map_mul' u v := AlgEquiv.ext (scale_mul u v)

lemma representation_apply (u : Kˣ) (z : A) : representation u z = scale u z := by
  unfold representation scaleAut
  rfl

/-- **Fixed subalgebra for a subgroup of scalars.** For a subgroup $H\le K^\times$ let
$H$ act simultaneously on the generators $\alpha,\beta$ of
$K[\beta]\oplus\alpha K[\beta]$, with $\alpha^2=0$, by multiplying both by the scalar.
Over a commutative ring $K$, the fixed subalgebra consists of the elements unchanged
by every member of $H$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.4, printed p. 324, for subgroups of the units of
an odd prime field. The definition for arbitrary scalar subgroups is used here. -/
def fixed (H : Subgroup Kˣ) : Subalgebra K A :=
  FixedPoints.subalgebra K A (H.map representation)

lemma mem_fixed (H : Subgroup Kˣ) (z : A) : z ∈ fixed H ↔ ∀ u : H, scale u.val z = z := by
  change (∀ g : H.map representation, g.val z = z) ↔ _
  constructor
  · intro h u
    exact h ⟨representation u.val, Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
  · intro h g
    obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp g.property
    exact he ▸ h ⟨u, hu⟩

end Scaling

variable [Field K]

private lemma weights (H : Subgroup Kˣ) [Finite H] (k : ℕ) :
    (∀ u : H, ((u.val : Kˣ) : K) ^ k = 1) ↔ Nat.card H ∣ k := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic H)
  constructor
  · intro h; rw [← hg, orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (Units.ext (h g))
  · rintro ⟨a, rfl⟩ u
    have e : u ^ (Nat.card H * a) = 1 := by rw [pow_mul, pow_card_eq_one', one_pow]
    exact congrArg (fun v : H => ((v.val : Kˣ) : K)) e

/-- **Which cohomology monomials survive scalar invariance.** Let $H$ be a finite subgroup
of the units of a field $K$, of order $d$. An element $P(\beta)+\alpha Q(\beta)$, with
$\alpha^2=0$, is invariant under simultaneous scaling of both generators if and only if
every nonzero coefficient of $\beta^k$ in $P$ has $d\mid k$, and every nonzero coefficient
of $\beta^k$ in $Q$ has $d\mid k+1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324, for the odd prime
field calculation. The finite-subgroup criterion over any field is derived here. -/
theorem invariant_iff (H : Subgroup Kˣ) [Finite H] (z : A) : z ∈ fixed H ↔
    (∀ k, z.fst.coeff k ≠ 0 → Nat.card H ∣ k) ∧
      (∀ k, z.snd.coeff k ≠ 0 → Nat.card H ∣ k + 1) := by
  rw [mem_fixed]; constructor
  · intro h
    constructor <;> intro k hk <;> apply (weights H _).mp <;> intro u
    · exact mul_left_cancel₀ hk ((scale_fst u.val z k).symm.trans
        ((congrArg (fun w : A => w.fst.coeff k) (h u)).trans (mul_one _).symm))
    · exact mul_left_cancel₀ hk ((scale_snd u.val z k).symm.trans
        ((congrArg (fun w : A => w.snd.coeff k) (h u)).trans (mul_one _).symm))
  · rintro ⟨hP, hQ⟩ u
    apply TrivSqZeroExt.ext <;> apply AddMonoidAlgebra.ext <;> ext k
    · rw [scale_fst]; by_cases h : z.fst.coeff k = 0
      · simp [h]
      · rw [(weights H k).mpr (hP k h) u, mul_one]
    · rw [scale_snd]; by_cases h : z.snd.coeff k = 0
      · simp [h]
      · rw [(weights H _).mpr (hQ k h) u, mul_one]

/-- **Degrees with nonzero scalar-invariant monomials.** Let a subgroup of order $d$ in
$K^\times$ act by the same scalar on $\alpha$ and $\beta$ in the exterior–polynomial algebra
of a field $K$, with $|\alpha|=1$ and $|\beta|=2$. In even degree $2k$ the basis monomial
$\beta^k$ is fixed exactly when $d$ divides $k$. In odd degree $2k+1$ the basis monomial
$\alpha\beta^k$ is fixed exactly when $d$ divides $k+1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324, for odd prime
fields. The version for arbitrary fields is derived here. -/
theorem fixed_monomials (H : Subgroup Kˣ) [Finite H] (k : ℕ) :
    (inl (X ^ k : K[X]) ∈ fixed H ↔ Nat.card H ∣ k) ∧
    (inr (X ^ k : K[X]) ∈ fixed H ↔ Nat.card H ∣ k + 1) := by
  simp [invariant_iff, coeff_X_pow, ite_eq_right_iff]

/-- **The two generators in fixed-ring coordinates.** Given $d>0$, the algebra map from
$K[Y]\oplus X K[Y]$, $X^2=0$, to $K[\beta]\oplus\alpha K[\beta]$, $\alpha^2=0$, sends
$Y$ to $\beta^d$ and $X$ to $\alpha\beta^{d-1}$. Thus the images have degrees $2d$ and
$2d-1$ when $|\beta|=2$ and $|\alpha|=1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.4, printed p. 324, for the generators over an odd
prime field with $d$ dividing $p-1$. The substitution over any field is derived here. -/
def generators (K : Type*) [Field K] (d : ℕ) : DualNumber K[X] →ₐ[K] DualNumber K[X] :=
  substitution (expand K d) (X ^ (d - 1))

lemma generators_fst (d : ℕ) (z : A) : (generators K d z).fst = expand K d z.fst := fst_sub ..
lemma generators_snd (d : ℕ) (z : A) : (generators K d z).snd = expand K d z.snd * X ^ (d - 1) :=
  snd_sub ..

lemma generators_injective {d : ℕ} (hd : 0 < d) : Function.Injective (generators K d) := by
  intro z w h; apply TrivSqZeroExt.ext
  · apply expand_injective hd; exact (generators_fst d z).symm.trans
      ((congrArg TrivSqZeroExt.fst h).trans (generators_fst d w))
  · apply expand_injective hd; apply mul_right_cancel₀ (pow_ne_zero (d - 1) (X_ne_zero (R := K)))
    exact (generators_snd d z).symm.trans
      ((congrArg TrivSqZeroExt.snd h).trans (generators_snd d w))

private lemma expand_contract_of_support {d : ℕ} (hd : 0 < d) (P : K[X])
    (hP : ∀ k, P.coeff k ≠ 0 → d ∣ k) : expand K d (contract d P) = P := by
  ext k; rw [coeff_expand hd, coeff_contract hd.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · exact (not_imp_comm.mp (hP k) h).symm

private def recover (d : ℕ) (z : A) : A := ⟨contract d z.fst, (contract d (z.snd * X)).divX⟩

private lemma recover_spec (H : Subgroup Kˣ) [Finite H] (z : A) (hz : z ∈ fixed H) :
    generators K (Nat.card H) (recover (Nat.card H) z) = z := by
  let d := Nat.card H
  have hd : 0 < d := Nat.card_pos
  obtain ⟨hP, hQ⟩ := (invariant_iff H z).mp hz
  apply TrivSqZeroExt.ext
  · exact (generators_fst ..).trans (expand_contract_of_support hd z.fst hP)
  · rw [generators_snd]
    apply mul_right_cancel₀ (X_ne_zero (R := K))
    change expand K d (contract d (z.snd * X)).divX * X ^ (d - 1) * X = z.snd * X
    have hconst : (contract d (z.snd * X)).coeff 0 = 0 := by simp [coeff_contract hd.ne']
    have hdiv := divX_mul_X_add (contract d (z.snd * X))
    rw [hconst, map_zero, add_zero] at hdiv
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), ← expand_X (R := K) d,
      ← map_mul, hdiv]
    apply expand_contract_of_support hd
    rintro (_ | i) hi
    · exact dvd_zero _
    · exact hQ i (by simpa using hi)

private lemma generators_fixed (H : Subgroup Kˣ) [Finite H] (v : A) :
    generators K (Nat.card H) v ∈ fixed H := by
  let d := Nat.card H
  have hd : 0 < d := Nat.card_pos
  apply (invariant_iff H _).mpr
  constructor
  · intro k hk
    by_contra hn
    exact hk (by rw [generators_fst, coeff_expand hd, ite_eq_right hn])
  · intro k hk
    change (generators K d v).snd.coeff k ≠ 0 at hk
    rw [generators_snd, coeff_mul_X_pow'] at hk
    split_ifs at hk with hle
    · rw [coeff_expand hd] at hk
      split_ifs at hk with hdvd
      · obtain ⟨i, hi⟩ := hdvd
        refine ⟨i + 1, ?_⟩
        change k + 1 = d * (i + 1)
        rw [Nat.mul_succ]; omega
      · exact (hk rfl).elim
    · exact (hk rfl).elim

/-- **Invariant algebra of a cyclic scalar action on lens cohomology.** Let $K$ be a field
and $H$ a finite subgroup of $K^\times$ of order $d$. In the algebra
$K[\beta]\oplus\alpha K[\beta]$ with $\alpha^2=0$, let each unit in $H$ multiply both
$\alpha$ and $\beta$ by that unit. Every fixed element has a unique expression
$P(\beta^d)+\alpha\beta^{d-1}Q(\beta^d)$, with $P,Q\in K[Y]$. This substitution is an
algebra isomorphism from the polynomial algebra on $Y$ with one square-zero generator $X$
to the fixed subalgebra. In cohomological degrees $|\alpha|=1$, $|\beta|=2$, the new
square-zero and polynomial generators have degrees $2d-1$ and $2d$. When $d=1$ the
substitution is the identity.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.3–3G.4, printed pp. 323–324, for the invariant
algebra over an odd prime field. The result for arbitrary fields is derived here. -/
def fixedEquiv (H : Subgroup Kˣ) [Finite H] : A ≃ₐ[K] fixed H :=
  AlgEquiv.ofBijective ((generators K (Nat.card H)).codRestrict _ (generators_fixed H))
    ⟨fun _ _ h => generators_injective Nat.card_pos (congrArg Subtype.val h), fun z =>
      ⟨recover (Nat.card H) z.val, Subtype.ext (recover_spec H _ z.property)⟩⟩

lemma fixedEquiv_apply (H : Subgroup Kˣ) [Finite H] (z : A) :
    (fixedEquiv H z).val = generators K (Nat.card H) z := by unfold fixedEquiv; rfl

private lemma symm_eq_recover (H : Subgroup Kˣ) [Finite H] (z : fixed H) :
    (fixedEquiv H).symm z = recover (Nat.card H) z.val := by
  apply (fixedEquiv H).injective; apply Subtype.ext
  rw [AlgEquiv.apply_symm_apply, fixedEquiv_apply, recover_spec H _ z.property]

lemma fixedEquiv_symm_fst (H : Subgroup Kˣ) [Finite H] (z : fixed H) (k : ℕ) :
    ((fixedEquiv H).symm z).fst.coeff k = z.val.fst.coeff (k * Nat.card H) := by
  rw [symm_eq_recover]; exact coeff_contract (Nat.card_pos (α := H)).ne' _ _

lemma fixedEquiv_symm_snd (H : Subgroup Kˣ) [Finite H] (z : fixed H) (k : ℕ) :
    ((fixedEquiv H).symm z).snd.coeff k = z.val.snd.coeff ((k + 1) * Nat.card H - 1) := by
  rw [symm_eq_recover]; change (contract (Nat.card H) (z.val.snd * X)).divX.coeff k = _
  rw [coeff_divX, coeff_contract (Nat.card_pos (α := H)).ne']
  have h : 0 < (k + 1) * Nat.card H := Nat.mul_pos (Nat.succ_pos _) Nat.card_pos
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ (k + 1) * Nat.card H from h)]
  rw [coeff_mul_X]

lemma generators_one (z : A) : generators K 1 z = z := by
  apply TrivSqZeroExt.ext
  · simp [generators_fst]
  · simp [generators_snd]

private lemma generators_comp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : A) :
    generators K a (generators K b z) = generators K (a * b) z := by
  apply TrivSqZeroExt.ext
  · simp [generators_fst, expand_expand]
  · rw [generators_snd, generators_snd, generators_snd, map_mul, map_pow,
      expand_X, expand_expand, mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    have hh : a * (b - 1) + a = a * b := by
      rw [← Nat.mul_succ, show (b - 1).succ = b by omega]
    omega

/-- **Restriction between two scalar invariant algebras.** Suppose $H\le J$ are finite
subgroups of the units of a field, acting on $K[\beta]\oplus\alpha K[\beta]$ by the same
scalar on both generators, with $\alpha^2=0$. Let $e=|J|/|H|$. In the polynomial and
square-zero coordinates of the two fixed algebras, inclusion of the $J$-invariants into
the $H$-invariants sends $Y$ to $Y^e$ and $X$ to $XY^{e-1}$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.4, printed p. 324, for the subgroup generators
over an odd prime field. Their compatibility under inclusions is derived here. -/
theorem restriction_formula {H J : Subgroup Kˣ} [Finite H] [Finite J] (h : H ≤ J) (z : A) :
    (fixedEquiv J z).val = (fixedEquiv H (generators K (Nat.card J / Nat.card H) z)).val := by
  have hd := Subgroup.card_dvd_of_le h
  have hJ : 0 < Nat.card J := Nat.card_pos
  have hH : 0 < Nat.card H := Nat.card_pos
  have he : 0 < Nat.card J / Nat.card H := Nat.div_pos (Nat.le_of_dvd hJ hd) hH
  rw [fixedEquiv_apply, fixedEquiv_apply, generators_comp hH he, Nat.mul_div_cancel' hd]

lemma generators_even (d : ℕ) : generators K d (inl (X : K[X])) = inl (X ^ d) := by
  apply TrivSqZeroExt.ext <;> simp [generators_fst, generators_snd]

lemma generators_odd (d : ℕ) : generators K d (DualNumber.eps : A) = inr (X ^ (d - 1)) := by
  apply TrivSqZeroExt.ext <;> simp [generators_fst, generators_snd]

lemma finiteField_has_subgroup (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ H : Subgroup (ZMod p)ˣ, Nat.card H = d := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_zmod] at hg
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / d)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ hd)]

end AlgebraicTopology.LensInvariants
