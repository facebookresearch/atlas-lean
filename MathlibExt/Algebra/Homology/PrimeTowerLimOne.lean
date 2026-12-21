/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.LimOne
public import MathlibExt.Algebra.Category.Grp.AddCommGrpProduct
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.NumberTheory.Padics.Expansion
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic

/-!
# The integer tower with transition multiplication by a prime

The inverse limit of this tower is zero, but its first derived limit has the cardinality of
the continuum. Its elements are the cosets of ordinary integers in the additive group of the
$p$-adic integers. The quotient is algebraic, not a quotient by the closure of a subgroup.
The comparison computes the actual projection from the categorical tower product.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.F,
  Example 3F.7, p. 314; Example 3F.9, p. 315, for its use with the degree-$p$ telescope.
  Page numbers here are those of that edition.
-/

open PadicInt Set Finset CategoryTheory Limits Opposite Cardinal

noncomputable section

namespace LimOne.PrimeTower

variable (p : ℕ) [Fact p.Prime]

local notation "steps" => fun p : ℕ ↦ (fun _ : ℕ ↦ nsmulAddMonoidHom (α := ℤ) p)
private abbrev δ := differenceMap (A := fun _ ↦ ℤ) (steps p)
local notation "intImage" q:arg => AddMonoidHom.range (Int.castAddHom ℤ_[q])

private def partialSum (x : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, x i * (p : ℤ) ^ i

omit [Fact p.Prime] in
private lemma partialSum_succ (x : ℕ → ℤ) (n : ℕ) :
    partialSum p x (n + 1) = partialSum p x n + x n * (p : ℤ) ^ n := sum_range_succ _ _

omit [Fact p.Prime] in
private lemma dvd_step (x : ℕ → ℤ) (n : ℕ) :
    (p : ℤ) ^ n ∣ partialSum p x (n + 1) - partialSum p x n := by
  rw [partialSum_succ, add_sub_cancel_left]; exact dvd_mul_left _ _

private def value (x : ℕ → ℤ) : ℤ_[p] :=
  ofIntSeq (partialSum p x) (isCauSeq_padicNorm_of_pow_dvd_sub _ p (dvd_step p x))

private lemma value_mod (x : ℕ → ℤ) (n : ℕ) :
    toZModPow n (value p x) = (partialSum p x n : ZMod (p ^ n)) :=
  toZModPow_ofIntSeq_of_pow_dvd_sub _ p (dvd_step p x) n

/-- **Weighted evaluation of an integer sequence in the $p$-adic integers.**
For prime $p$, the sequence $(x_i)_{i\ge0}$ is sent additively to the $p$-adic integer with
residue $\sum_{i<n}x_ip^i$ modulo $p^n$ at each $n$. Its entries may be arbitrary signed
integers, not just digits between $0$ and $p-1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for digit sequences and the relations on arbitrary
integer sequences. Evaluation before passing to the quotient is derived here. -/
public def weightedSum : (ℕ → ℤ) →+ ℤ_[p] := AddMonoidHom.mk' (value p) (by
  intro a b
  apply ext_of_toZModPow.mp; intro n
  rw [map_add, value_mod, value_mod, value_mod]
  simp [partialSum, add_mul, Finset.sum_add_distrib])

/-- **Finite residues of the weighted $p$-adic sum.**
For prime $p$, reducing the weighted sum of $(x_i)_{i\ge0}$ modulo $p^n$ gives the class
of the ordinary integer $\sum_{i<n}x_ip^i$ for every $n\ge0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, p. 314, on finite residues of digit expansions. The signed coefficient
formula is derived here. -/
public theorem weightedSum_mod (x : ℕ → ℤ) (n : ℕ) :
    toZModPow n (weightedSum p x) =
      ((∑ i ∈ Finset.range n, x i * (p : ℤ) ^ i : ℤ) : ZMod (p ^ n)) :=
  value_mod p x n

private abbrev digits (z : ℤ_[p]) : ℕ → ℤ := fun n ↦ z.padicDigit n

private lemma sum_digits (z : ℤ_[p]) : weightedSum p (digits p z) = z := by
  have ha (n : ℕ) : partialSum p (digits p z) n = (z.appr n : ℤ) := by
    rw [appr_eq_sum_padicDigit]
    simp only [partialSum, digits, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply ext_of_toZModPow.mp; intro n
  change toZModPow n (value p (digits p z)) = _
  rw [value_mod, ha, Int.cast_natCast]; rfl

omit [Fact p.Prime] in
private lemma telescope (x : ℕ → ℤ) (n : ℕ) :
    partialSum p (δ p x) n = x 0 - (p : ℤ) ^ n * x n := by
  convert Finset.sum_range_sub' (fun i ↦ (p : ℤ) ^ i * x i) n using 1
  · apply Finset.sum_congr rfl; intro i _
    change (x i - p • x (i + 1)) * (p : ℤ) ^ i = _
    rw [nsmul_eq_mul, pow_succ]; ring
  · simp

private lemma sum_difference (x : ℕ → ℤ) : weightedSum p (δ p x) = (x 0 : ℤ_[p]) := by
  apply ext_of_toZModPow.mp; intro n
  change toZModPow n (value p (δ p x)) = _
  rw [value_mod, telescope, map_intCast]; push_cast
  have hz : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [hz, zero_mul, sub_zero]

/-- **Removing the first term of a weighted $p$-adic sum.**
For prime $p$, if $S(x)$ denotes the weighted sum of an integer sequence $x$, then
$S(x)=x_0+pS((x_{n+1})_{n\ge0})$ in the $p$-adic integers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for the signed difference relations in the
quotient. The identity in the $p$-adic integers is derived here. -/
public theorem weightedSum_tail (x : ℕ → ℤ) :
    weightedSum p x = (x 0 : ℤ_[p]) + p • weightedSum p (fun n ↦ x (n + 1)) := by
  have ht := sum_difference p x
  rw [show δ p x = x - p • (fun n ↦ x (n + 1)) from rfl, map_sub, map_nsmul] at ht
  exact sub_eq_iff_eq_add.mp ht

private abbrev obstruction := (QuotientAddGroup.mk' (intImage p)).comp (weightedSum p)

private lemma obstruction_ker : (obstruction p).ker = (δ p).range := by
  ext x
  change (↑(weightedSum p x) : ℤ_[p] ⧸ (intImage p)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    -- Integral evaluation supplies compatible integer carries, even for negative coefficients.
    have hd (n : ℕ) : (p : ℤ) ^ n ∣ k - partialSum p x n := by
      have h := congrArg (toZModPow n) hk
      change toZModPow n (k : ℤ_[p]) = toZModPow n (value p x) at h
      rw [map_intCast, value_mod] at h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - partialSum p x n) (p ^ n)).mp
        (by rw [Int.cast_sub, h, sub_self])
      simpa only [Nat.cast_pow] using hz
    let y (n : ℕ) := (k - partialSum p x n) / (p : ℤ) ^ n
    have hy (n : ℕ) : y n * (p : ℤ) ^ n = k - partialSum p x n := Int.ediv_mul_cancel (hd n)
    refine ⟨y, funext fun n ↦ ?_⟩
    change y n - p • y (n + 1) = x n
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply mul_right_cancel₀ (pow_ne_zero n hp)
    have hn := hy (n + 1)
    rw [partialSum_succ, pow_succ] at hn
    rw [nsmul_eq_mul]; linear_combination (hy n) - hn
  · rintro ⟨y, rfl⟩; exact ⟨y 0, (sum_difference p y).symm⟩

/-- **First derived limit of the multiplication-by-$p$ integer tower.**
For a prime $p$, the first derived inverse limit of $\mathbb Z\leftarrow\mathbb Z\leftarrow\cdots$
with transition maps multiplication by $p$ is isomorphic, as an abelian group, to
$\mathbb Z_p/\mathbb Z$. Here $\mathbb Z_p$ denotes the $p$-adic integers and the subgroup is
the image of the ordinary integers, not its topological closure.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314. The displayed isomorphism is oriented from the
difference cokernel to the quotient of the $p$-adic integers. -/
public def limOneEquiv : limOne (A := fun _ ↦ ℤ) (steps p) ≃+ ℤ_[p] ⧸ (intImage p) :=
  (QuotientAddGroup.quotientAddEquivOfEq (obstruction_ker p).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ((QuotientAddGroup.mk'_surjective _).comp
      (fun z ↦ ⟨digits p z, sum_digits p z⟩)))

/-- **Coordinates of a derived-limit class.**
For prime $p$, the class of an integer sequence $(x_n)$ modulo the sequences
$(y_n-py_{n+1})$ maps to the coset of its weighted sum $\sum_{n\ge0}x_np^n$ modulo ordinary
integers in $\mathbb Z_p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for the inverse map given by digit representatives.
The formula for arbitrary signed representatives is derived here. -/
public theorem limOneEquiv_mk (x : ℕ → ℤ) :
    limOneEquiv p (QuotientAddGroup.mk' (differenceMap (A := fun _ ↦ ℤ) (steps p)).range x) =
      QuotientAddGroup.mk' (intImage p) (weightedSum p x) := by
  rw [limOneEquiv, AddEquiv.trans_apply]
  exact AddMonoidHom.comp_apply (QuotientAddGroup.mk' (intImage p)) (weightedSum p) x

/-- **Cardinality of the first derived limit of the integer prime tower.**
For prime $p$, the first derived inverse limit of the tower of integer groups with all maps
multiplication by $p$ has cardinality $2^{\aleph_0}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Examples 3F.6–3F.7, pp. 313–314, for the digit description and the
quotient computation. Example 3F.9, p. 315, notes uncountability; the exact cardinality is
derived here. -/
public theorem mk_limOne : #(limOne (A := fun _ ↦ ℤ) (steps p)) = 𝔠 := by
  let Q := ℤ_[p] ⧸ (intImage p)
  have hp : #(ℤ_[p]) = 𝔠 := by
    rw [Cardinal.mk_congr (Equiv.ofBijective _ (padicExpansion_bijective (p := p))), mk_arrow]
    simpa only [lift_id, mk_fin, mk_nat] using nat_power_aleph0 (Fact.out : p.Prime).two_le
  have hi : #(intImage p) = ℵ₀ := by
    change #(Set.range (Int.cast : ℤ → ℤ_[p])) = _
    simpa only [lift_id, mk_int] using mk_range_eq_of_injective (Int.cast_injective (α := ℤ_[p]))
  have eq := mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (intImage p)))
  rw [hp, mk_prod, lift_id, lift_id, hi] at eq
  change 𝔠 = #Q * ℵ₀ at eq
  have hQ : ℵ₀ ≤ #Q := by
    by_contra! h
    exact (not_le_of_gt aleph0_lt_continuum)
      (eq.le.trans ((mul_le_mul_left h.le _).trans aleph0_mul_aleph0.le))
  rw [mk_congr (limOneEquiv p).toEquiv]; exact (eq.trans (mul_aleph0_eq hQ)).symm

local notation "Z" => AddCommGrpCat.of ℤ

/-- **Inverse tower of integer groups with scalar transitions.**
For a natural number $p$, this inverse diagram indexed by the nonnegative integers has the
additive integers at every level and multiplication by $p$ from each level to its predecessor.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for the prime tower. The diagram itself does not
require primality. -/
public abbrev tower : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Functor.ofOpSequence (X := fun _ ↦ Z) (fun _ ↦ AddCommGrpCat.ofHom (nsmulAddMonoidHom p))

private abbrev family : ℕ → AddCommGrpCat.{0} := fun _ ↦ Z
private abbrev prodIso : sequentialProduct (tower p) ≅ AddCommGrpCat.of (ℕ → ℤ) :=
  AddCommGrpCat.piIsoPi family
private abbrev d := AddCommGrpCat.ofHom (δ p)

omit [Fact p.Prime] in
private lemma square : sequentialDifference (tower p) ≫ (prodIso p).hom =
    (prodIso p).hom ≫ d p := by
  apply ConcreteCategory.hom_ext; intro x; funext n
  change (prodIso p).hom ((sequentialDifference (tower p)) x) n = (δ p ((prodIso p).hom x)) n
  have coord (y : ↥(sequentialProduct (tower p))) (j : ℕ) :
      (prodIso p).hom y j = (Pi.π family j).hom y :=
    ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp _ (limit.isLimit _)
      (Discrete.mk j) : (prodIso p).hom ≫ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
        (fun j ↦ family j) j) = Pi.π family j) y
  rw [coord]
  refine (ConcreteCategory.congr_hom (sequentialDifference_π (tower p) n) x).trans ?_
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  change ((Pi.π family n) x : ℤ) - p • ((Pi.π family (n + 1)) x : ℤ) =
    ((prodIso p).hom x n : ℤ) - p • ((prodIso p).hom x (n + 1) : ℤ)
  rw [coord, coord]

omit [Fact p.Prime] in
/-- **The ordinary inverse limit of an integer scalar tower.**
Let $p$ be a natural number other than one. The inverse limit in abelian groups of the tower
of integers with all transition maps multiplication by $p$ is a zero object.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for a prime multiplier; the divisibility argument
given there does not use primality and applies to every multiplier of at least two. The
observations on p. 313 cover zero maps (multiplier zero). -/
public theorem isZero_limit (hp : p ≠ 1) : IsZero (limit (tower p)) := by
  have trivialKer {x : ℕ → ℤ} (hx : δ p x = 0) : x = 0 := by
    have step (j : ℕ) : x j = (p : ℤ) * x (j + 1) := sub_eq_zero.mp (congrFun hx j)
    funext j
    by_cases h₀ : p = 0
    · simpa [h₀] using step j
    have hdivide (n : ℕ) : x j = (p : ℤ) ^ n * x (j + n) := by
      induction n with
      | zero => simp
      | succ n ih => nth_rw 1 [ih]; rw [step (j + n), pow_succ, mul_assoc]; rfl
    by_contra hn
    have hpos := Int.natAbs_pos.mpr (show x j ≠ 0 from hn)
    let n := (x j).natAbs
    have hd : (p : ℤ) ^ n ∣ x j := ⟨_, hdivide n⟩
    have hd' : p ^ n ∣ n := by simpa [n] using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.lt_pow_self (n := n) (a := p) (by omega)).not_ge (Nat.le_of_dvd hpos hd')
  have hinj : Function.Injective (δ p) := by
    intro x y h
    exact sub_eq_zero.mp (trivialKer (by rw [map_sub, h, sub_self] : δ p (x - y) = 0))
  let e := (prodIso p).addCommGroupIsoToAddEquiv
  have he (x : ↥(sequentialProduct (tower p))) :
      e ((sequentialDifference (tower p)) x) = δ p (e x) := ConcreteCategory.congr_hom (square p) x
  have : Mono (sequentialDifference (tower p)) := (AddCommGrpCat.mono_iff_injective _).mpr (by
    intro x y hxy
    apply e.injective; apply hinj; rw [← he, ← he, hxy])
  exact (isZero_kernel_of_mono _).of_iso (sequentialLimitKernelIso (tower p))

/-- **The categorical first derived limit of the integer prime tower.**
For prime $p$, the categorical cokernel of the product difference of the multiplication-by-$p$
tower in abelian groups is isomorphic to the additive group $\mathbb Z_p/\mathbb Z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314. The comparison with the chosen categorical
product and cokernel is derived here. -/
public def cokernelIso : sequentialLimOne (tower p) ≅ AddCommGrpCat.of (ℤ_[p] ⧸ (intImage p)) :=
  cokernel.mapIso _ (d p) (prodIso p) (prodIso p) (square p) ≪≫
    AddCommGrpCat.cokernelIsoQuotient _ ≪≫ (limOneEquiv p).toAddCommGrpIso

/-- **Projection to the categorical derived limit in $p$-adic coordinates.**
For prime $p$, the projection from the categorical product of the integer tower to its
first derived limit sends a tuple with coordinates $x_n$ to the class of $\sum_{n\ge0}p^nx_n$
in the additive quotient $\mathbb Z_p/\mathbb Z$ under the cokernel isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.7, p. 314, for the quotient coordinates. Compatibility
with the categorical projection for arbitrary signed tuples is derived here. -/
public theorem cokernelIso_projection (x : ℕ → ℤ) :
    (cokernelIso p).hom (sequentialLimOneπ (tower p)
      ((AddCommGrpCat.piIsoPi (fun _ : ℕ ↦ Z)).inv x))
      = QuotientAddGroup.mk' (intImage p) (weightedSum p x) := by
  let k := cokernel.mapIso (sequentialDifference (tower p)) (d p) (prodIso p) (prodIso p) (square p)
  have h : cokernel.π _ ≫ k.hom = (prodIso p).hom ≫ cokernel.π (d p) := cokernel.π_desc _ _ _
  have hk := ConcreteCategory.congr_hom h ((prodIso p).inv x)
  change k.hom (cokernel.π (sequentialDifference (tower p)) ((prodIso p).inv x)) =
    cokernel.π (d p) ((prodIso p).hom ((prodIso p).inv x)) at hk
  have hcancel := ConcreteCategory.congr_hom (prodIso p).inv_hom_id x
  change (prodIso p).hom ((prodIso p).inv x) = x at hcancel
  rw [hcancel] at hk
  change (limOneEquiv p) ((AddCommGrpCat.cokernelIsoQuotient (d p)).hom
    (k.hom (cokernel.π (sequentialDifference (tower p)) ((prodIso p).inv x)))) = _
  rw [hk]
  have hq : cokernel.π (d p) ≫ (AddCommGrpCat.cokernelIsoQuotient (d p)).hom =
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' (δ p).range) := cokernel.π_desc _ _ _
  rw [← ConcreteCategory.comp_apply, hq]
  rfl

end LimOne.PrimeTower

end
