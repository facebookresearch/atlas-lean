/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import MathlibExt.NumberTheory.NumberField.Cyclotomic.RealUnits
import Mathlib.Tactic

/-! # Integral norm-one coboundaries at two cyclotomic conductors -/

namespace MetaMathlibExt
open NumberField NumberField.Units NumberField.IsCMField IsCyclotomicExtension.Rat
private noncomputable abbrev root {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {z : K} (h : IsPrimitiveRoot z n) : (𝓞 K)ˣ :=
  h.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _) |>.unit

private lemma prim {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {z : K}
    (h : IsPrimitiveRoot z n) : IsPrimitiveRoot (root h) n := by
  apply IsPrimitiveRoot.coe_units_iff.mp; change IsPrimitiveRoot h.toInteger n;
  exact h.toInteger_isPrimitiveRoot

private lemma tor {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {z : K}
    (h : IsPrimitiveRoot z n) : root h ∈ torsion K :=
  (CommGroup.mem_torsion _).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos _, (prim h).pow_eq_one⟩)

private lemma generator {G : Type*} [CommGroup G] {n : ℕ} [Finite G] {z : G}
    (h : IsPrimitiveRoot z n) (c : Nat.card G = n) (x : G) : ∃ j : ℤ, z ^ j = x := by
  apply Subgroup.mem_zpowers_iff.mp;
  have H : Subgroup.zpowers z = ⊤ :=
    (Subgroup.zpowers z).eq_top_of_card_eq (by rw [Nat.card_zpowers, h.eq_orderOf.symm, c]);
  rw [H]; trivial

private lemma normOne (K : Type*) [Field K] [NumberField K] [IsCMField K] (x : (𝓞 K)ˣ) :
    x * unitsComplexConj K x = 1 ↔ x ∈ torsion K := by
  constructor
  · intro H;
    have h : unitsComplexConj K x = x⁻¹ := by
      apply eq_inv_iff_mul_eq_one.mpr;
      simpa [mul_comm] using H
    have V : x ^ 2 ∈ torsion K := by
      have T := (unitsMulComplexConjInv K x).prop;
      simpa only [unitsMulComplexConjInv_apply, h, inv_inv, pow_two] using T
    obtain ⟨n, P, N⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp V);
    exact
      (CommGroup.mem_torsion _).mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, by rw [pow_mul, N]⟩)
  · intro H;
    rw [show unitsComplexConj K x = x⁻¹ from unitsComplexConj_torsion K ⟨x, H⟩,
      mul_inv_cancel]

private lemma fiber (K : Type*) [Field K] [NumberField K] [IsCMField K] (x y : (𝓞 K)ˣ) :
    unitsMulComplexConjInv K x = unitsMulComplexConjInv K y ↔ x / y ∈ realUnits K := by
  rw [← unitsMulComplexConjInv_ker, MonoidHom.mem_ker, map_div, div_eq_one]

section Twelve
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {12} ℚ K] {z : K} (h : IsPrimitiveRoot z 12)
omit [IsCMField K] [IsCyclotomicExtension {12} ℚ K] in
private lemma halfPow : (root h) ^ 6 = -1 := by
  have T : ((root h) ^ 6 : (𝓞 K)ˣ) ^ 2 = 1 := by rw [← pow_mul]; exact (prim h).pow_eq_one
  have D : (root h) ^ 6 ≠ 1 := fun H ↦
    (by decide : ¬12 ∣ 6) (((prim h).pow_eq_one_iff_dvd _).mp H)
  apply Units.ext; have V := congrArg Units.val T; change (((root h) ^ 6).val) ^ 2 = 1 at V;
  rcases sq_eq_one_iff.mp V with W | W
  · exact False.elim (D (Units.ext W))
  · exact W

omit [IsCMField K] [IsCyclotomicExtension {12} ℚ K] in
private lemma integralTwelve : IsUnit (h.toInteger - 1) := by
  let y := h.toInteger; have H : y ^ 6 = -1 := congrArg Units.val (halfPow h);
  have G : y ^ 2 + 1 ≠ 0 := by
    intro E; have W : y ^ 4 = 1 := by linear_combination (y ^ 2 - 1) * E
    exact (by decide : ¬12 ∣ 4) ((h.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd 4).mp W)
  have W : (y ^ 2 + 1) * (y ^ 4 - y ^ 2 + 1) = 0 := by linear_combination H
  have D := (mul_eq_zero.mp W).resolve_left G; apply isUnit_iff_dvd_one.mpr;
  use -(y ^ 3 + y ^ 2); change 1 = (y - 1) * _; linear_combination D

omit [IsCyclotomicExtension {12} ℚ K] in
private lemma cob (a : (𝓞 K)ˣ) (ha : a.val = h.toInteger - 1) :
    (unitsMulComplexConjInv K a).val = (root h) ^ 7 := by
  rw [unitsMulComplexConjInv_apply, mul_inv_eq_iff_eq_mul]; apply Units.ext
  have Z := congrArg Units.val (unitsComplexConj_torsion K ⟨root h, tor h⟩)
  change ringOfIntegersComplexConj K h.toInteger = ((root h)⁻¹).val at Z
  change a.val = ((root h) ^ 7).val * ringOfIntegersComplexConj K a.val;
  rw [ha, map_sub, Z, map_one, show (7 : ℕ) = 6 + 1 by decide, pow_succ, halfPow];
  change _ = (-1 * (root h).val) * (_ - 1); have HI := (root h).val_inv;
  change (root h).val - 1 = _; linear_combination HI

/-- **All norm-one units are integral coboundaries at conductor twelve.**

For a primitive twelfth root $z$ put $e=z-1$. Complex conjugation sends the units $z,e$
to units whose respective quotients with $z,e$ are $z^2,z^7$. The norm-one units are the
twelve powers of $z$. Every unit with quotient $z^j$ is $e^{7j}$ times a real unit.
Consequently the quotient of norm-one units by integral coboundaries is trivial.

Source: Keith Conrad, [*Dirichlet’s Unit Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf#page=13),
Example 4.14, p. 13 (the fundamental unit). The integral fibers are derived here. -/
public theorem twelfth_cyclotomic_integral_coboundaries :
    ∃ (w e : (𝓞 K)ˣ),
      w.val = h.toInteger ∧
        e.val = h.toInteger - 1 ∧
          (∀ a b : ℤ, (unitsMulComplexConjInv K (w ^ a * e ^ b)).val = w ^ (2 * a + 7 * b)) ∧
            (∀ u : (𝓞 K)ˣ, u * unitsComplexConj K u = 1 ↔ ∃ j : ℤ, w ^ j = u) ∧
              (∀ (u : (𝓞 K)ˣ) (j : ℤ),
                  (unitsMulComplexConjInv K u).val = w ^ j ↔ u / e ^ (7 * j) ∈ realUnits K) ∧
                (unitsMulComplexConjInv K).range = ⊤ := by
  let w := root h; let e := (integralTwelve h).unit;
  have C := cob h e (integralTwelve h).unit_spec
  let r : torsion K := ⟨w, tor h⟩;
  have H : Nat.card (torsion K) = 12 := by
    change torsionOrder K = 12;
    rw [torsionOrder_eq (n := 12)]; decide
  have G (t : torsion K) :=
    generator (z := r) (IsPrimitiveRoot.coe_submonoidClass_iff.mp (prim h)) H t
  have Z : (unitsMulComplexConjInv K w).val = w ^ 2 :=
    congrArg Subtype.val (unitsMulComplexConjInv_apply_torsion K r)
  have J (a b : ℤ) : (unitsMulComplexConjInv K (w ^ a * e ^ b)).val = w ^ (2 * a + 7 * b) :=
    by
    simp only [map_mul, map_zpow, Subgroup.coe_mul, Subgroup.coe_zpow, C, Z];
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, zpow_add]; rfl
  have power (n : ℤ) : (unitsMulComplexConjInv K (e ^ (7 * n))).val = w ^ n := by
    rw [map_zpow, Subgroup.coe_zpow, C, ← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq,
      (prim h).eq_orderOf.symm];
    change _ ≡ _ [ZMOD 12]; unfold Int.ModEq; omega
  refine ⟨w, e, rfl, (integralTwelve h).unit_spec, J, ?_, ?_, ?_⟩
  · intro u; rw [normOne]; constructor
    · intro U; obtain ⟨j, hj⟩ := G ⟨u, U⟩; exact ⟨j, congrArg Subtype.val hj⟩
    · rintro ⟨j, rfl⟩; exact (torsion K).zpow_mem (tor h) j
  · intro u j; rw [← fiber, ← Subtype.val_inj, power]
  · apply MonoidHom.range_eq_top.mpr; intro t; obtain ⟨j, J⟩ := G t;
    exact ⟨e ^ (7 * j), Subtype.ext ((power j).trans (congrArg Subtype.val J))⟩

end Twelve
section Five
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {5} ℚ K] {z : K} (h : IsPrimitiveRoot z 5)
private noncomputable abbrev θ :=
  -(root h)

omit [IsCMField K] [IsCyclotomicExtension {5} ℚ K] in
private lemma primitiveTen : IsPrimitiveRoot (θ h) 10 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr;
  have O : orderOf (root h) = 5 := (prim h).eq_orderOf.symm
  have N : orderOf (-1 : (𝓞 K)ˣ) = 2 :=
    orderOf_eq_prime (by simp) (by intro H; have := congrArg Units.val H; norm_num at this)
  rw [θ, ← neg_one_mul,
    Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all ..) (by rw [N, O]; decide), N,
    O]

omit [IsCMField K] [IsCyclotomicExtension {5} ℚ K] in
private lemma torTen : θ h ∈ torsion K :=
  (CommGroup.mem_torsion _).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by decide, (primitiveTen h).pow_eq_one⟩)

private lemma realFactor (u : (𝓞 K)ˣ) : ∃ r : torsion K, unitsMulComplexConjInv K u = r ^ 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩;
  let _ : IsCyclotomicExtension {5 ^ (0 + 1)} ℚ K := by
    simpa using (inferInstance : IsCyclotomicExtension { 5 } ℚ K)
  obtain ⟨r, v, H⟩ := exists_torsion_mul_realUnit (p := 5) (k := 0) u
  let w := Units.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)).toMonoidHom v
  have V : w ∈ realUnits K := ⟨v, rfl⟩;
  rw [← unitsMulComplexConjInv_ker, MonoidHom.mem_ker] at V
  have eq : u = r.val * w := Units.ext H; use r;
  rw [eq, map_mul, V, mul_one, unitsMulComplexConjInv_apply_torsion]

omit [IsCyclotomicExtension {5} ℚ K] in
private lemma phiUnit :
    ∃ f : (𝓞 K)ˣ, f.val = 1 + (root h).val + ((root h)⁻¹).val ∧ f ∈ realUnits K := by
  let a := root h; let b := a.val; let c := (a⁻¹).val
  have I : b * c = 1 := a.val_inv;
  have Z : b ^ 5 = 1 := h.toInteger_isPrimitiveRoot.pow_eq_one
  have NE : b - 1 ≠ 0 := sub_ne_zero.mpr (h.toInteger_isPrimitiveRoot.ne_one (by decide))
  have R : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by linear_combination Z
  have H := (mul_eq_zero.mp R).resolve_left NE
  let x := 1 + b + c;
  have P : x * (x - 1) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show b ≠ 0 from a.ne_zero));
    change b ^ 2 * ((1 + b + c) * (1 + b + c - 1)) = b ^ 2 * 1
    linear_combination H + (2 * b ^ 2 + 2 * b + b * c + 1 - b) * (I)
  let f := (Units.mkOfMulEqOne x (x - 1) P);
  refine ⟨f, rfl, (unitsComplexConj_eq_self_iff K _).mp ?_⟩
  have G := congrArg Units.val (unitsComplexConj_torsion K ⟨a, tor h⟩);
  have G' :=
    congrArg Units.val (unitsComplexConj_torsion K ⟨a⁻¹, (torsion K).inv_mem (tor h)⟩)
  change ringOfIntegersComplexConj K b = c at G;
  change ringOfIntegersComplexConj K c = _ at G'; apply Units.ext;
  change ringOfIntegersComplexConj K (1 + b + c) = 1 + b + c;
  rw [map_add, map_add, map_one, G, G']; simp [b, c, add_comm, add_left_comm, add_assoc]

omit [IsCMField K] in
private lemma parity (j : ℤ) : h.toInteger - 1 ∣ ((θ h) ^ j).val - 1 ↔ Even j := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : IsCyclotomicExtension {5 ^ (0 + 1)} ℚ K := by
    simpa using (inferInstance : IsCyclotomicExtension { 5 } ℚ K)
  let w := root h; let J := Ideal.span {h.toInteger - 1}; let q := Ideal.Quotient.mk J;
  let f := Units.map q.toMonoidHom
  have Z : q h.toInteger = 1 := by
    rw [← map_one q, Ideal.Quotient.eq];
    exact Ideal.subset_span (by simp)
  have V : f (θ h) = -1 := by apply Units.ext; change q (-h.toInteger) = -1; rw [map_neg, Z]
  have N : (-1 : (𝓞 K ⧸ J)ˣ) ≠ 1 := by
    intro H; have E := congrArg Units.val H; change (-1 : (𝓞 K ⧸ J)) = 1 at E;
    have T : q 2 = 0 := by rw [map_ofNat]; linear_combination -E
    apply
      IsPrimitiveRoot.toInteger_sub_one_not_dvd_two (p := 5) (k := 0) h (by decide : 5 ≠ 2);
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp T)
  have O : orderOf (-1 : (𝓞 K ⧸ J)ˣ) = 2 := orderOf_eq_prime (by simp) N
  change _ ↔ _; rw [← Ideal.mem_span_singleton]; change ((θ h) ^ j).val - 1 ∈ J ↔ _;
  rw [← Ideal.Quotient.eq]; change q ((θ h) ^ j).val = q 1 ↔ _; rw [map_one];
  change (f ((θ h) ^ j)).val = 1 ↔ _;
  rw [show (1 : 𝓞 K ⧸ J) = (1 : (𝓞 K ⧸ J)ˣ).val from rfl, ← Units.ext_iff, map_zpow, V, ←
    orderOf_dvd_iff_zpow_eq_one, O];
  exact even_iff_two_dvd.symm

/-- **The norm-one obstruction for integral units at conductor five.**

For a primitive fifth root $z$ put $t=-z$ and $f=1+z+z^{-1}$. The unit $f$ is real and
satisfies the golden-ratio equation. Every norm-one unit is a power of $t$. The integral
coboundaries are the even powers, exactly the norm-one units congruent to one modulo $z-1$.
The quotient has two elements; the preimages of $t^{2j}$ are $t^j$ times the real units.

Source: Keith Conrad, [*Dirichlet’s Unit Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf#page=13),
Example 4.15, pp. 13–14 (the real fundamental unit and residue obstruction). The integral
fibers and the index are derived here. -/
public theorem fifth_cyclotomic_integral_coboundaries :
    ∃ t f : (𝓞 K)ˣ,
      t.val = -h.toInteger ∧
        f.val = 1 - t.val - (t⁻¹).val ∧
          f ∈ realUnits K ∧
            (∀ a b : ℤ, (unitsMulComplexConjInv K (t ^ a * f ^ b)).val = t ^ (2 * a)) ∧
              (∀ u : (𝓞 K)ˣ, u * unitsComplexConj K u = 1 ↔ ∃ j : ℤ, t ^ j = u) ∧
                (∀ j : ℤ,
                    ((∃ u, (unitsMulComplexConjInv K u).val = t ^ j) ↔ Even j) ∧
                      (Even j ↔ h.toInteger - 1 ∣ (t ^ j).val - 1)) ∧
                  (∀ (u : (𝓞 K)ˣ) (j : ℤ),
                      (unitsMulComplexConjInv K u).val = t ^ (2 * j) ↔
                        u / t ^ j ∈ realUnits K) ∧
                    (unitsMulComplexConjInv K).range.index = 2 := by
  let t := θ h; let r : torsion K := ⟨t, torTen h⟩;
  have P : IsPrimitiveRoot r 10 := IsPrimitiveRoot.coe_submonoidClass_iff.mp (primitiveTen h)
  have C : Nat.card (torsion K) = 10 := by
    change torsionOrder K = 10;
    rw [torsionOrder_eq (n := 5)]; decide
  have G (v : torsion K) := generator P C v
  obtain ⟨f, F, R⟩ := phiUnit h; have Z := R;
  rw [← unitsMulComplexConjInv_ker, MonoidHom.mem_ker] at Z
  have T : (unitsMulComplexConjInv K t).val = t ^ 2 :=
    congrArg Subtype.val (unitsMulComplexConjInv_apply_torsion K r)
  have W (n : ℤ) : (unitsMulComplexConjInv K (t ^ n)).val = t ^ (2 * n) := by
    rw [map_zpow, Subgroup.coe_zpow, T, ← zpow_natCast, ← zpow_mul]; rfl
  have par (j : ℤ) : (∃ u, (unitsMulComplexConjInv K u).val = t ^ j) ↔ Even j := by
    constructor
    · rintro ⟨u, U⟩; obtain ⟨v, V⟩ := realFactor u; obtain ⟨k, K⟩ := G v; rw [V, ← K] at U;
      change (t ^ k) ^ 2 = t ^ j at U;
      rw [← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq,
        (primitiveTen h).eq_orderOf.symm] at U;
      change _ ≡ _ [ZMOD 10] at U; rw [Int.even_iff]; unfold Int.ModEq at U; omega
    · rintro ⟨a, rfl⟩; exact ⟨t ^ a, by rw [W, two_mul]⟩
  refine ⟨t, f, rfl, ?_, R, ?_, ?_, fun n ↦ ⟨par n, (parity h n).symm⟩, ?_, ?_⟩
  · rw [F]; simp [t, θ, sub_eq_add_neg]
  · intro a b; rw [map_mul, map_zpow (unitsMulComplexConjInv K) f, Z, one_zpow, mul_one, W]
  · intro u; rw [normOne]; constructor
    · intro U; obtain ⟨j, H⟩ := G ⟨u, U⟩; exact ⟨j, congrArg Subtype.val H⟩
    · rintro ⟨j, rfl⟩; exact (torsion K).zpow_mem (torTen h) j
  · intro u j; rw [← fiber, ← Subtype.val_inj, W]
  · have D := index_unitsMulComplexConjInv_range_dvd K;
    have NE : (unitsMulComplexConjInv K).range ≠ ⊤ := by
      intro H;
      obtain ⟨u, U⟩ := MonoidHom.range_eq_top.mp H r;
      have odd : Even (1 : ℤ) := (par 1).mp ⟨u, by rw [zpow_one, U]⟩;
      exact (by decide : ¬Even (1 : ℤ)) odd
    have := (Nat.dvd_prime Nat.prime_two).mp D;
    exact this.resolve_left (fun h ↦ NE (Subgroup.index_eq_one.mp h))

end Five
end MetaMathlibExt
