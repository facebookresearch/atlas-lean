/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Factor degrees of a quartic binomial modulo an odd prime

When minus one is a square, the two quadratic factors obtained from a square constant
split together. When minus one is a nonsquare, their behavior is opposite. For a nonsquare
constant in the latter case an alternative pair of quadratics gives the factorization.

## References

* K. Kedlaya, UC San Diego Math 204A, fall 2022, problem set 6, problem 4, p. 1,
  <https://kskedlaya.org/math204a-fall22/ps6.pdf>.
-/

namespace Polynomial

private def profile {F : Type*} [Field F] (f : F[X]) (d : List ℕ) : Prop :=
  ∃ L : List F[X], L.prod = f ∧ (∀ g ∈ L, g.Monic ∧ Irreducible g) ∧ L.map natDegree = d

private lemma join {F : Type*} [Field F] {a b : F[X]} {l m} (h : profile a l) (k : profile b m) :
    profile (a*b) (l++m) := by
  obtain ⟨A,ha,hA,hl⟩ := h; obtain ⟨B,hb,hB,hm⟩ := k
  exact ⟨A++B,by simp [ha,hb],fun g hg ↦ (List.mem_append.mp hg).elim (hA g) (hB g),by simp [hl,hm]⟩
private lemma atom {F : Type*} [Field F] {f : F[X]} (hm : f.Monic) (hi : Irreducible f) :
    profile f [f.natDegree] := ⟨[f],by simp,by simpa using And.intro hm hi,by simp⟩
private noncomputable abbrev Q {F : Type*} [Field F] (a : F) : F[X] := X^2-C a
private lemma splitQ {F : Type*} [Field F] {a : F} (hs : IsSquare a) : profile (Q a) [1,1] := by
  obtain ⟨r,rfl⟩ := hs.exists_sq
  have H := join (atom (monic_X_sub_C r) (irreducible_X_sub_C r))
    (atom (monic_X_sub_C (-r)) (irreducible_X_sub_C (-r)))
  have he : (X-C r)*(X-C (-r)) = Q (r^2) := by simp [Q]; ring
  rw [he] at H; simpa using H
private lemma irredQ {F : Type*} [Field F] {a : F} (hs : ¬IsSquare a) : Irreducible (Q a) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun _ h ↦
    hs ((isSquare_iff_exists_sq _).2 ⟨_,h.symm⟩)
private lemma nonsplitQ {F : Type*} [Field F] {a : F} (hs : ¬IsSquare a) : profile (Q a) [2] := by
  simpa [Q,natDegree_X_pow_sub_C] using atom (monic_X_pow_sub_C a (by decide : 2 ≠ 0)) (irredQ hs)
private lemma square_factor {F : Type*} [Field F] (b : F) : Q b * Q (-b) = X^4-C (b^2) := by
  simp [Q]; ring

private lemma irred4 {F : Type*} [Field F] (a : F) (ha : ¬IsSquare a) (hm : IsSquare (-1 : F)) :
    Irreducible (X^4-C a) := by
  let f := Q a
  have hi : Irreducible f := irredQ ha
  have : Fact (Irreducible f) := ⟨hi⟩
  have hm' : f.Monic := monic_X_pow_sub_C _ (by decide)
  let s := AdjoinRoot.root f
  have hn : Algebra.norm F s = -a := by
    let b := AdjoinRoot.powerBasis hm'.ne_zero
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
    rw [show minpoly F b.gen = f from AdjoinRoot.minpoly_powerBasis_gen_of_monic hm'] at H
    have hd : b.dim = 2 := natDegree_X_pow_sub_C _
    rw [hd] at H; simpa [b,f,Q,coeff_X_pow] using H
  have hns : ¬IsSquare s := by
    rintro ⟨r,hr⟩; have H := congrArg (Algebra.norm F) hr
    rw [hn,map_mul] at H
    have hh : IsSquare (-a) := ⟨_,H⟩
    exact ha (by simpa using hm.mul hh)
  have ht : Irreducible ((X^2 : F[X]).map (AdjoinRoot.of f) - C s) := by
    simpa using irredQ hns
  have he := irreducible_comp hi ht
  simpa [f,Q,← pow_mul] using he

private lemma signed_sq {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) (a : ZMod p) (ha : a ≠ 0) :
    IsSquare (-a) ↔ ¬IsSquare a := by
  have hn : ¬IsSquare (-1 : ZMod p) := by simp [ZMod.exists_sq_eq_neg_one_iff,h]
  rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha),
    ← quadraticChar_neg_one_iff_not_isSquare]
  rw [← neg_one_mul a,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hn]; omega

open scoped Classical in
/-- **Factorization profiles of a quartic binomial modulo an odd prime.**
Let $p$ be an odd prime and $a$ a nonzero element of the field $\mathbb F_p$. The monic
irreducible factor degrees of $X^4-a$ for $p\equiv1\pmod4$ are $1,1,1,1$ for a fourth
power, $2,2$ for a square that is not a fourth power, and $4$ for a nonsquare. For
$p\equiv3\pmod4$ they are $1,1,2$ for a square and $2,2$ for a nonsquare. In all cases
the polynomial is separable, so the displayed degrees count distinct factors.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 6, problem 4, p. 1,
<https://kskedlaya.org/math204a-fall22/ps6.pdf>. This residue-polynomial formulation
and its explicit table are derived here from the fourth-root splitting exercise. -/
public theorem quartic_binomial_factor_degrees {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : ZMod p) (ha : a ≠ 0) :
    let f := (X^4-C a : (ZMod p)[X])
    f.Separable ∧ ∃ L : List (ZMod p)[X], L.prod = f ∧ (∀ g ∈ L, g.Monic ∧ Irreducible g) ∧
      L.map natDegree = if p % 4 = 1 then
        (if ∃ x : ZMod p, x^4 = a then [1,1,1,1] else if IsSquare a then [2,2] else [4])
      else if IsSquare a then [1,1,2] else [2,2] := by
  classical
  intro f
  have prime : p.Prime := Fact.out
  have hmod := prime.eq_two_or_odd.resolve_left hp
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h4n : (4 : ZMod p) ≠ 0 := (show (4:ZMod p) = 2*2 by ring) ▸ mul_ne_zero h2 h2
  refine ⟨separable_X_pow_sub_C a (by exact h4n : ((4:ℕ):ZMod p) ≠ 0) ha,?_⟩
  change profile f _
  by_cases h1 : p % 4 = 1
  · rw [ite_eq_left h1]
    have hi : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    by_cases h4 : ∃ x : ZMod p, x^4 = a
    · rw [ite_eq_left h4]; obtain ⟨x,rfl⟩ := h4
      have hsq : IsSquare (x^2) := IsSquare.sq _
      have hneg : IsSquare (-(x^2)) := by simpa using hi.mul hsq
      have H := join (splitQ hsq) (splitQ hneg)
      simpa [square_factor,← pow_mul,f] using H
    · rw [ite_eq_right h4]; by_cases hS : IsSquare a
      · rw [ite_eq_left hS]; obtain ⟨b,hb⟩ := hS.exists_sq
        have hnb : ¬IsSquare b := by rintro ⟨c,hc⟩; exact h4 ⟨c,by rw [hb,hc]; ring⟩
        have hn : ¬IsSquare (-b) := fun H ↦ hnb (by simpa using hi.mul H)
        have H := join (nonsplitQ hnb) (nonsplitQ hn)
        simpa [square_factor,← hb,f] using H
      · rw [ite_eq_right hS]; simpa [f,natDegree_X_pow_sub_C] using
          atom (monic_X_pow_sub_C a (by decide : 4 ≠ 0)) (irred4 a hS hi)
  · rw [ite_eq_right h1]; have h3 : p % 4 = 3 := by omega
    by_cases hS : IsSquare a
    · rw [ite_eq_left hS]; obtain ⟨b,hb⟩ := hS.exists_sq
      have hb0 : b ≠ 0 := by rintro rfl; simp_all
      by_cases hbs : IsSquare b
      · have hh : ¬IsSquare (-b) := by simpa [signed_sq h3 b hb0] using hbs
        simpa [square_factor,← hb,f] using join (splitQ hbs) (nonsplitQ hh)
      · have H := join (splitQ ((signed_sq h3 b hb0).mpr hbs)) (nonsplitQ hbs)
        rw [mul_comm] at H; simpa [square_factor,← hb,f] using H
    · rw [ite_eq_right hS]
      obtain ⟨b,hb⟩ := ((signed_sq h3 a ha).mpr hS).exists_sq
      have hb0 : b ≠ 0 := by rintro rfl; simp_all
      obtain ⟨d,hd,hsq⟩ : ∃ d : ZMod p, d^2 = -a ∧ IsSquare (2*d) := by
        by_cases H : IsSquare (2*b)
        · exact ⟨b,hb.symm,H⟩
        · refine ⟨-b,by simpa using hb.symm,?_⟩
          simpa using (signed_sq h3 (2*b) (mul_ne_zero h2 hb0)).mpr H
      obtain ⟨u,hu⟩ := hsq.exists_sq
      let g := X^2+C u*X+C d; let k := X^2-C u*X+C d
      have eq : g*k = f := by
        dsimp [g,k,f]; have H := congrArg C hu; have D := congrArg C hd
        simp only [map_mul,map_pow,map_neg,map_ofNat] at H D
        linear_combination X^2*H+D
      have noroot (x : ZMod p) : ¬f.IsRoot x := by
        intro hx; have he : x^4=a := by simpa [IsRoot,f,sub_eq_zero] using hx
        exact hS ((isSquare_iff_exists_sq _).mpr ⟨x^2,by rw [← he]; ring⟩)
      have roots (z) (h : z ∣ f) : ∀ x, ¬IsRoot z x := fun x hx ↦ noroot x (hx.dvd h)
      have dg : g.natDegree = 2 := by dsimp [g]; compute_degree!
      have dk : k.natDegree = 2 := by dsimp [k]; compute_degree!
      have G := atom (show g.Monic by dsimp [g]; monicity!)
        (irreducible_of_degree_le_three_of_not_isRoot (by simp [dg]) (roots g ⟨k,eq.symm⟩))
      have K := atom (show k.Monic by dsimp [k]; monicity!)
        (irreducible_of_degree_le_three_of_not_isRoot (by simp [dk])
          (roots k ⟨g,by rw [mul_comm];exact eq.symm⟩))
      simpa [eq,dg,dk] using join G K

end Polynomial
