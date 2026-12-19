/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElkiesBernoulli17
open Polynomial Finset
public def f8 {R : Type*} [CommRing R] (x : R) :=
  3 * x ^ 8 - 12 * x ^ 7 + 14 * x ^ 6 - 7 * x ^ 4 + 2 * x ^ 2
public def f24 {R : Type*} [CommRing R] (x : R) :=
  30 * x ^ 24 - 360 * x ^ 23 + 1380 * x ^ 22 - 10626 * x ^ 20 + 96140 * x ^ 18 - 735471 * x ^
    16 + 4457400 * x ^ 14 - 20533756 * x ^ 12 + 68643960 * x ^ 10 - 156482271 * x ^ 8 +
      221967020 * x ^ 6 - 168674226 * x ^ 4 + 51270780 * x ^ 2
public def F {R : Type*} [CommRing R] (b : Bool) (x : R) := if b then f24 x else f8 x
public def degree (b : Bool) : ℕ := if b then 24 else 8
public def scale (b : Bool) : ℕ := if b then 30 else 3
private lemma delta (b : Bool) (x : ℚ) : F b (1+x) =
    F b x + scale b * (degree b : ℚ) * x ^ (degree b - 1) := by
  cases b <;> norm_num [F, f8, f24, scale, degree] <;> ring
private lemma identity (b : Bool) : F b (X : ℚ[X]) = (scale b : ℚ[X]) *
    (Polynomial.bernoulli (degree b) - C (_root_.bernoulli (degree b))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k,rfl⟩; change (F b (X : ℚ[X])).eval (k : ℚ) = _
  have evalF (t : ℚ) : (F b (X : ℚ[X])).eval t = F b t := by
    cases b <;> simp [F, f8, f24]
  rw [evalF, eval_mul, eval_sub, eval_C]; simp only [eval_natCast]
  induction k with
  | zero => simp [bernoulli_eval_zero]; cases b <;> norm_num [F, f8, f24]
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℚ) 1, delta, bernoulli_eval_one_add, ih]; ring
public def prim (b : Bool) := ∀ d : ℤ, (∀ j : ℕ, d ∣ (F b (X : ℤ[X])).coeff j) → d ∣ 1
private lemma primitive (b : Bool) : prim b := by
  intro d h; cases b
  · have v0 : d ∣ (2 : ℤ) := by
      have e := h 2
      norm_num [F, f8, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have v1 : d ∣ (7 : ℤ) := by
      have e := h 4
      norm_num [F, f8, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have H := Int.dvd_coe_gcd v0 v1
    exact H
  · have v0 : d ∣ (51270780 : ℤ) := by
      have e := h 2
      norm_num [F, f24, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have v1 : d ∣ (168674226 : ℤ) := by
      have e := h 4
      norm_num [F, f24, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have v2 : d ∣ (221967020 : ℤ) := by
      have e := h 6
      norm_num [F, f24, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have v3 : d ∣ (156482271 : ℤ) := by
      have e := h 8
      norm_num [F, f24, coeff_add, coeff_sub, Polynomial.coeff_mul_X_pow'] at e
      exact e
    have H := Int.dvd_coe_gcd v0 v1
    have H := Int.dvd_coe_gcd H v2
    have H := Int.dvd_coe_gcd H v3
    exact H
public abbrev I := Fin 4
public def modulus (i : I) := 17 ^ (i.val+1)
public instance modNe (i : I) : NeZero (modulus i) := ⟨by simp [modulus]⟩
public abbrev K (i : I) := ZMod (modulus i)
public def base (i : I) : ℕ := 17 ^ ((i.val+2)/2)
public def other (b : Bool) (i : I) : List ℕ := if b then
  (![ [5,9,13], [141,149], [438,4476], [29916,53606] ] : I → List ℕ) i else
  (![ [5,9,13], [115,175], [2198,2716], [7111,76411] ] : I → List ℕ) i
public abbrev common (i : I) (u : ℕ) := u % base i ≤ 1
public def isRoot (b : Bool) (i : I) (x : K i) := F b x = 0
public def predicted (b : Bool) (i : I) (u : ℕ) : Bool :=
  decide (common i u) || (other b i).contains u
private def zs (b : Bool) (i : I) : List ℕ :=
  ((List.range (modulus i / base i)).flatMap (fun x => [x*base i,x*base i+1])) ++ other b i
private def raw (b : Bool) (i : I) (u : ℕ) : Prop := F b (u : K i) = 0
private instance rawDec (b : Bool) (i : I) (u : ℕ) : Decidable (raw b i u) := by
  unfold raw; infer_instance
private lemma memZ (b : Bool) (i : I) (u : ℕ) (ht : u < modulus i) : u ∈ zs b i ↔ predicted b
    i u := by
  unfold zs predicted; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  change _ ↔ u % base i ≤ 1 ∨ _
  constructor
  · rintro (⟨x,h,rfl|rfl⟩ | h)
    · exact Or.inl (by simp)
    · left; have B : 1 < base i := (by decide : ∀ i : I, 1 < base i) i
      simp [Nat.add_mod, Nat.mod_eq_of_lt B]
    · exact Or.inr h
  · rintro (h | h)
    · left; refine ⟨u / base i, ?_, ?_⟩
      · have e := (by decide : ∀ i : I, modulus i / base i * base i = modulus i) i
        apply (Nat.div_lt_iff_lt_mul ((by decide : ∀ i : I, 0 < base i) i)).mpr; rwa [e]
      · have q := Nat.mod_add_div u (base i)
        rcases (show u % base i = 0 ∨ u % base i = 1 by omega) with t|t
        · exact Or.inl (by rw [t,zero_add,mul_comm] at q; exact q.symm)
        · exact Or.inr (by rw [t, mul_comm (base i)] at q; omega)
    · exact Or.inr h
private lemma reduce (b : Bool) (i j : I) (h : modulus i ∣ modulus j) (u : ℕ)
    (hu : raw b j u) : raw b i (u % modulus i) := by
  let r := ZMod.castHom h (K i); have eq := congrArg r hu
  change r (F b (u : K j)) = r 0 at eq
  unfold raw; rw [ZMod.natCast_mod]; cases b <;>
    simpa only [F, Bool.false_eq_true, ite_false, ite_true, f8, f24, map_natCast, map_zero,
      map_add, map_mul, map_pow, map_sub, map_ofNat] using eq
private lemma law0 (b : Bool) (u : ℕ) (hu : u < modulus 0) :
    raw b 0 u ↔ predicted b 0 u := by
  exact (by decide +kernel : ∀ (b : Bool) (x : Fin 17), raw b 0 x.val ↔ predicted b 0 x.val)
    b ⟨u,hu⟩
private lemma law1 (b : Bool) (u : ℕ) (hu : u < modulus 1) :
    raw b 1 u ↔ predicted b 1 u := by
  let v := u % 17; let t := u / 17
  have hv : v < modulus 0 := Nat.mod_lt _ (by decide)
  have ht : t < 17 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 17)).mpr hu
  have recombine : v + 17 * t = u := Nat.mod_add_div ..
  have previous : raw b 1 u → v ∈ zs b 0 := fun h => (memZ b 0 v hv).mpr
    ((law0 b v hv).mp (reduce b 0 1 (by decide) u h))
  have tested := (by decide +kernel : ∀ b : Bool, (zs b 0).all (fun v => decide
    (∀ t : Fin 17, raw b 1 (v+17*t.val) ↔ predicted b 1 (v+17*t.val))) = true) b
  have back := (by decide +kernel : ∀ b : Bool, (zs b 1).all (fun x =>
    predicted b 0 (x % 17)) = true) b
  have use (h : v ∈ zs b 0) : raw b 1 u ↔ predicted b 1 u := by
    have e := of_decide_eq_true (List.all_eq_true.mp tested v h) ⟨t,ht⟩
    simpa only [recombine] using e
  constructor
  · intro h; exact (use (previous h)).mp h
  · intro h; apply (use ?_).mpr h
    exact (memZ b 0 v hv).mpr (List.all_eq_true.mp back u ((memZ b 1 u hu).mpr h))
private lemma law2 (b : Bool) (u : ℕ) (hu : u < modulus 2) :
    raw b 2 u ↔ predicted b 2 u := by
  let v := u % 289; let t := u / 289
  have hv : v < modulus 1 := Nat.mod_lt _ (by decide)
  have ht : t < 17 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 289)).mpr hu
  have recombine : v + 289 * t = u := Nat.mod_add_div ..
  have previous : raw b 2 u → v ∈ zs b 1 := fun h => (memZ b 1 v hv).mpr
    ((law1 b v hv).mp (reduce b 1 2 (by decide) u h))
  have tested := (by decide +kernel : ∀ b : Bool, (zs b 1).all (fun v => decide
    (∀ t : Fin 17, raw b 2 (v+289*t.val) ↔ predicted b 2 (v+289*t.val))) = true) b
  have back := (by decide +kernel : ∀ b : Bool, (zs b 2).all (fun x =>
    predicted b 1 (x % 289)) = true) b
  have use (h : v ∈ zs b 1) : raw b 2 u ↔ predicted b 2 u := by
    have e := of_decide_eq_true (List.all_eq_true.mp tested v h) ⟨t,ht⟩
    simpa only [recombine] using e
  constructor
  · intro h; exact (use (previous h)).mp h
  · intro h; apply (use ?_).mpr h
    exact (memZ b 1 v hv).mpr (List.all_eq_true.mp back u ((memZ b 2 u hu).mpr h))
private lemma law3 (b : Bool) (u : ℕ) (hu : u < modulus 3) :
    raw b 3 u ↔ predicted b 3 u := by
  let v := u % 4913; let t := u / 4913
  have hv : v < modulus 2 := Nat.mod_lt _ (by decide)
  have ht : t < 17 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4913)).mpr hu
  have recombine : v + 4913 * t = u := Nat.mod_add_div ..
  have previous : raw b 3 u → v ∈ zs b 2 := fun h => (memZ b 2 v hv).mpr
    ((law2 b v hv).mp (reduce b 2 3 (by decide) u h))
  have tested := (by decide +kernel : ∀ b : Bool, (zs b 2).all (fun v => decide
    (∀ t : Fin 17, raw b 3 (v+4913*t.val) ↔ predicted b 3 (v+4913*t.val))) = true) b
  have back := (by decide +kernel : ∀ b : Bool, (zs b 3).all (fun x =>
    predicted b 2 (x % 4913)) = true) b
  have use (h : v ∈ zs b 2) : raw b 3 u ↔ predicted b 3 u := by
    have e := of_decide_eq_true (List.all_eq_true.mp tested v h) ⟨t,ht⟩
    simpa only [recombine] using e
  constructor
  · intro h; exact (use (previous h)).mp h
  · intro h; apply (use ?_).mpr h
    exact (memZ b 2 v hv).mpr (List.all_eq_true.mp back u ((memZ b 3 u hu).mpr h))
private lemma classification (b : Bool) (i : I) (x : K i) : isRoot b i x ↔ predicted b i x.val := by
  have e : raw b i x.val ↔ predicted b i x.val := by
    fin_cases i
    · exact law0 b _ (ZMod.val_lt x)
    · exact law1 b _ (ZMod.val_lt x)
    · exact law2 b _ (ZMod.val_lt x)
    · exact law3 b _ (ZMod.val_lt x)
  simpa only [isRoot, raw, ZMod.natCast_zmod_val] using e
public def roots (b : Bool) (i : I) := ((zs b i).map (fun x : ℕ => (x : K i))).toFinset
private lemma roots_iff (b : Bool) (i : I) (x : K i) : x ∈ roots b i ↔ isRoot b i x := by
  rw [classification, ← memZ b i x.val (ZMod.val_lt x)]
  simp only [roots, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have bd := of_decide_eq_true (List.all_eq_true.mp ((by decide +kernel : ∀ (b : Bool) (i : I),
      (zs b i).all (fun u => decide (u < modulus i)) = true) b i) u hu)
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt bd]
  · intro h; exact ⟨x.val,h,ZMod.natCast_zmod_val x⟩
end ElkiesBernoulli17
open ElkiesBernoulli17 Polynomial

set_option maxHeartbeats 1500000 in
-- Count both root sets and their intersections through the fourth power of seventeen.
/-- **Common roots of two Bernoulli differences at four powers of seventeen.**
For $n=8,24$ multiply $B_n(X)-B_n(0)$ by 3 and 30 respectively. Both products are
polynomials with integer coefficients, and both are primitive: the only integers dividing all
of their coefficients are $\pm1$. Both have roots $0,1,5,9,13$ modulo 17. The root 9 is
multiple and has no lift modulo 289.
For $2\le k\le4$ the common roots modulo $17^k$ are exactly $0,1$ modulo
$17^{\lceil k/2\rceil}$. Each polynomial has two additional roots. In degrees 8 and 24,
respectively, they are $115,175$ and $141,149$ modulo 289; $2198,2716$ and $438,4476$
modulo 4913; $7111,76411$ and $29916,53606$ modulo 83521. The four numbers of common roots
are $5,34,34,578$.

Source: Bernoulli polynomials as in Noam Elkies, *Čebyšev (and von Mangoldt and Stirling)*,
[Exercise 4, p. 4](https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf#page=4), which
poses the difference identity $B_n(x+1)-B_n(x)=nx^{n-1}$ used in the proof; the two explicit
identities, primitivity, the roots, their lifts and the multiplicity of 9 are derived here. -/
public theorem common_roots_of_two_bernoulli_differences_at_four_powers_of_seventeen :
    (∀ b : Bool, F b (Polynomial.X : ℚ[X]) = (scale b : ℚ[X]) *
      (Polynomial.bernoulli (degree b) - Polynomial.C (_root_.bernoulli (degree b)))) ∧
    (∀ b : Bool, prim b) ∧
    (∀ (b : Bool) (i : I) (x : K i), x ∈ roots b i ↔ isRoot b i x) ∧
    (∀ (b : Bool) (i : I) (x : K i), isRoot b i x ↔ predicted b i x.val) ∧
    (∀ i : I, ((roots false i).card, (roots true i).card, (roots false i ∩ roots true i).card) =
      (![ (5,5,5), (36,36,34), (36,36,34), (580,580,578) ] : I → ℕ × ℕ × ℕ) i) ∧
    (∀ b : Bool, (Polynomial.derivative (F b (Polynomial.X : (ZMod 17)[X]))).eval 9 = 0) := by
  refine ⟨identity, primitive, roots_iff, classification, by decide +kernel, ?_⟩
  intro b; cases b <;> norm_num [F, f8, f24, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow] <;>
        decide +kernel
end MetaMathlibExt
