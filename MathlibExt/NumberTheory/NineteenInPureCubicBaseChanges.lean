/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib

/-! # The pure cubic algebra at nineteen -/

namespace MetaMathlibExt

open Polynomial Finset WeierstrassCurve

private local instance cubicNineteenPrime : Fact (Nat.Prime 19) :=
  ⟨by decide⟩

private abbrev K :=
  ℚ_[19]

private abbrev O :=
  ℤ_[19]

private abbrev k :=
  ZMod 19

private def residues : Finset k :=
  { 1, 7, 8, 11, 12, 18 }

private def roots19 (r : k) :=
  univ.filter fun z : k ↦ z ^ 3 = r

private noncomputable def poly (m : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 3 - C (m : R)

private theorem redSmall (x : O) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ←
    PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private theorem liftRoot (m : ℕ) (r : k) (hr : r ^ 3 = (m : k)) (hn : r ≠ 0) :
    ∃ z : O, z ^ 3 = m ∧ PadicInt.toZMod z = r := by
  let w : O := r.val
  have wr : PadicInt.toZMod w = r := by simp [w]
  let F := poly m O
  have ev (a : O) : aeval a F = a ^ 3 - m := by simp [F, poly]
  have er : aeval w F.derivative = 3 * w ^ 2 := by simp [F, poly]; norm_num
  have un : ‖(3 : O) * w ^ 2‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _); apply not_lt.mp;
    rw [redSmall, map_mul, map_pow, wr, map_ofNat]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hn)
  have hh : ‖aeval w F‖ < ‖aeval w F.derivative‖ ^ 2 := by
    rw [er, un, one_pow, ev, redSmall, map_sub, map_pow, wr, map_natCast, hr, sub_self]
  obtain ⟨z, hz, dist, _, _⟩ := hensels_lemma hh
  rw [ev, sub_eq_zero] at hz; rw [er, un, redSmall, map_sub, wr, sub_eq_zero] at dist
  exact ⟨z, hz, dist⟩

private theorem rootReduce {m : ℕ} (z : K) (h : z ^ 3 = m) : ∃ t : k, t ^ 3 = m := by
  have le : ‖z‖ ≤ 1 := by
    have b := PadicInt.norm_le_one (m : O)
    rw [← PadicInt.norm_coe, PadicInt.coe_natCast, ← h, norm_pow] at b
    by_contra! hn; exact (not_lt.mpr b) (one_lt_pow₀ hn (by decide))
  let a := z.lift le
  have hz : a ^ 3 = (m : O) :=
    Subtype.ext
      (by simpa only [a, PadicInt.coe_pow, PadicInt.coe_lift, PadicInt.coe_natCast] using h)
  exact ⟨PadicInt.toZMod a, by rw [← map_pow, hz, map_natCast]⟩

private theorem split (m : ℕ) (h : (m : k) ∈ residues) :
    Nonempty (AdjoinRoot (poly m K) ≃ₐ[K] (Fin 3 → K)) := by
  classical
  have count := (by decide +kernel : ∀ r : k, r ∈ residues → (roots19 r).card = 3) _ h
  have not0 : (m : k) ≠ 0 := by intro e; rw [e] at h; exact (by decide : (0 : k) ∉ residues) h
  let I := ↥(roots19 (m : k));
  let iso : I ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa [I] using count)
  have L (i : Fin 3) : ∃ z : O, z ^ 3 = m ∧ PadicInt.toZMod z = (iso.symm i).val := by
    have prop := (iso.symm i).prop
    change _ ∈ univ.filter _ at prop
    have e := (mem_filter.mp prop).2
    apply liftRoot _ _ e; intro he; rw [he, zero_pow (by decide : 3 ≠ 0)] at e;
    exact not0 e.symm
  choose z hz hr using L
  let t (i : Fin 3) : K := z i
  have inj : Function.Injective t := by
    intro a b h; have e := congrArg PadicInt.toZMod (show z a = z b from Subtype.ext h)
    rw [hr, hr] at e; exact iso.symm.injective (Subtype.ext e)
  let P := poly m K
  let ev (i : Fin 3) :=
    AdjoinRoot.liftAlgHom P (AlgHom.id K K) (t i)
      (by simp [P, poly, t, ← PadicInt.coe_pow, hz])
  let f := AlgHom.pi ev
  have sur : Function.Surjective f := by
    intro w; use AdjoinRoot.mk P (Lagrange.interpolate univ t w); funext i
    change ev i (AdjoinRoot.mk P (Lagrange.interpolate univ t w)) = w i
    dsimp only [ev]; rw [AdjoinRoot.liftAlgHom_mk]
    exact Lagrange.eval_interpolate_at_node w inj.injOn (mem_univ i)
  have mon : P.Monic := monic_X_pow_sub_C _ (by decide)
  let finite : Module.Finite K (AdjoinRoot P) := mon.finite_adjoinRoot
  have dim : Module.finrank K (AdjoinRoot P) = Module.finrank K (Fin 3 → K) := by
    rw [(AdjoinRoot.powerBasis' mon).finrank, AdjoinRoot.powerBasis'_dim, Module.finrank_pi,
      Fintype.card_fin];
    exact natDegree_X_pow_sub_C _
  exact
    ⟨AlgEquiv.ofBijective f
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
                dim).mpr
            sur,
          sur⟩⟩

private theorem irred (m : ℕ) (nr : ∀ z : K, z ^ 3 ≠ m) : Irreducible (poly m K) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly, natDegree_X_pow_sub_C]; decide
  · intro z; simpa [poly, IsRoot, sub_eq_zero] using nr z

private theorem localDegree (m : ℕ) (hc : ¬19 ^ 3 ∣ m) (hm : m ≠ 0) :
    let r := (m : k)
    let ℓ := m.factorization 19
    (r ∈ residues → Nonempty (AdjoinRoot (poly m K) ≃ₐ[K] (Fin 3 → K))) ∧
      (r ∉ residues → Irreducible (poly m K)) ∧
        (r ≠ 0 → r ∉ residues → Irreducible (poly m k)) ∧ ((19 ∣ m) → (ℓ = 1 ∨ ℓ = 2)) := by
  intro r ℓ
  have hp : Nat.Prime 19 := by decide
  have ram (hd : 19 ∣ m) : ℓ = 1 ∨ ℓ = 2 := by
    have h1 := hp.factorization_pos_of_dvd hm hd
    have h2 := (hp.pow_dvd_iff_le_factorization hm).not.mp hc
    dsimp [ℓ]; omega
  have noc (h : r ∉ residues) (h0 : r ≠ 0) : ∀ z : k, z ^ 3 ≠ r :=
    (by decide +kernel : ∀ u : k, u ∉ residues → u ≠ 0 → ∀ z : k, z ^ 3 ≠ u) r h h0
  refine ⟨split m, ?_, ?_, ram⟩
  · intro h; apply irred; intro z hz
    by_cases h0 : r = 0
    · have l := ram ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have v := congrArg Padic.valuation hz
      rw [Padic.valuation_pow, Padic.valuation_natCast,
        Nat.multiplicity_eq_factorization hp] at v
      change 3 * z.valuation = (ℓ : ℤ) at v; omega
    · obtain ⟨u, w⟩ := rootReduce z hz; exact noc h h0 u w
  · intro h0 h; apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [poly, natDegree_X_pow_sub_C]; decide
    · intro u; simpa [poly, IsRoot, sub_eq_zero] using noc h h0 u

open Classical in
/-- **The places above nineteen in a pure cubic base change**

Take the curve of conductor nineteen with equation y²+y=x³+x²+x and a positive cube-free
radicand greater than one. Its signed discriminant is minus nineteen. The bad fiber has a
single node with two rational tangent directions. At nineteen the pure cubic algebra splits
into three copies of the base field precisely for six nonzero residues. Every other unit gives
an irreducible cubic with irreducible residue polynomial, hence an unramified cubic by the
unramified lifting criterion. A radicand divisible by nineteen gives one totally ramified cubic:
the valuation of its cube root forces the ramification index to be divisible by three.
The split multiplicative Tamagawa rule gives product three only in the ramified case. The
local sign product is minus one and the signature contributes two infinite signs.

Source: Tim Dokchitser, [Notes on the parity conjecture](https://arxiv.org/pdf/1009.5389#page=37),
Example 8.5, p. 37. The local algebras and the Tamagawa counts are computed here. No rank
conclusion is asserted without the parity conjecture. -/
public theorem nineteen_in_pure_cubic_base_changes (m : ℕ) (hm : 1 < m)
    (hc : ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ m) :
    letI cubicPrimeForLocalAlgebra : Fact (Nat.Prime 19) := ⟨by decide⟩
    let W : WeierstrassCurve ℤ := ⟨0, 1, 1, 1, 0⟩
    let Q := Polynomial.X ^ 3 - Polynomial.C (m : ℚ_[19])
    let R := Polynomial.X ^ 3 - Polynomial.C (m : ZMod 19)
    let split := (m : ZMod 19) ∈ ({ 1, 7, 8, 11, 12, 18 } : Finset (ZMod 19))
    W.Δ = -19 ∧
      W.c₄ = -32 ∧
        (∀ x y : ZMod 19,
            (y ^ 2 + y = x ^ 3 + x ^ 2 + x ∧ 3 * x ^ 2 + 2 * x + 1 = 0 ∧ 2 * y + 1 = 0) ↔
              x = 8 ∧ y = 9) ∧
          (∀ s : ZMod 19, s ^ 2 = 3 * 8 + 1 ↔ s = 5 ∨ s = 14) ∧
            (split → Nonempty (AdjoinRoot Q ≃ₐ[ℚ_[19]] (Fin 3 → ℚ_[19]))) ∧
              (¬split → Irreducible Q) ∧
                (¬19 ∣ m → ¬split → Irreducible R) ∧
                  (∀ {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[19] F] (z : F)
                      (hz : z ^ 3 = m) (v : F → ℤ) (e f : ℕ),
                      (∀ x : F, v (x ^ 3) = 3 * v x) →
                        v m = (e : ℤ) * (Padic.valuation (m : ℚ_[19])) →
                          e * f = 3 → 19 ∣ m → e = 3 ∧ f = 1) ∧
                    (let g : ℕ := if split then 3 else 1
                    let e : ℕ := if 19 ∣ m then 3 else 1
                    (∏ _ : Fin g, e) = (if 19 ∣ m then 3 else 1) ∧
                      ((-1 : ℤ) ^ 2 * (∏ _ : Fin g, (-1 : ℤ))) = -1) := by
  dsimp only
  let S := (m : k) ∈ residues
  have hp : Nat.Prime 19 := by decide
  obtain ⟨spl, irr, red, ram⟩ := localDegree m (hc _ hp) (by omega)
  refine
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, spl, irr,
      fun h ↦ red ((ZMod.natCast_eq_zero_iff _ _).not.mpr h), ?_, ?_⟩
  · intro F inst ch alg z hz v e f powv ve ef hd
    have w := congrArg v hz
    rw [powv, ve, Padic.valuation_natCast, Nat.multiplicity_eq_factorization hp] at w
    have eig : e ∣ 3 := ⟨f, ef.symm⟩
    have casesE := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp eig
    rcases casesE with eq | eq
    · rw [eq] at w; have H := ram hd; omega
    · exact ⟨eq, by rw [eq] at ef; omega⟩
  · change
      ((∏ _ : Fin (if S then 3 else 1), (if 19 ∣ m then 3 else 1 : ℕ)) = _ ∧
        (-1 : ℤ) ^ 2 * (∏ _ : Fin (if S then 3 else 1), (-1 : ℤ)) = -1)
    by_cases h : S
    · have nd : ¬19 ∣ m := by
        intro d; have v := (ZMod.natCast_eq_zero_iff m 19).mpr d
        change (m : k) ∈ residues at h; rw [v] at h; exact (by decide : (0 : k) ∉ residues) h
      simp [h, nd]
    · simp [h]

end MetaMathlibExt
