/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # Division-free tests for a cyclic binomial congruence -/
namespace MetaMathlibExt
namespace CyclicBinomial
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
private abbrev P (R : Type*) [CommRing R] (r : ℕ) : R[X] :=
  X ^ r - 1

private abbrev A (R : Type*) [CommRing R] (r : ℕ) :=
  AdjoinRoot (P R r)

private abbrev t : A R r :=
  AdjoinRoot.root (P R r)

private def basis (hr : 0 < r) : Module.Basis (Fin r) R (A R r) := by
  let g := P R r;
  have M : g.Monic := by simpa only [C_1] using (monic_X_pow_sub_C (1 : R) hr.ne')
  have D : g.natDegree = r := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (1 : R) (n := r))
  exact
    (AdjoinRoot.powerBasis' M).basis.reindex
      (finCongr ((AdjoinRoot.powerBasis'_dim M).trans D))

private lemma basisVal (hr : 0 < r) (i : Fin r) : (basis (R := R) hr) i = t ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

private def L (hr : 0 < r) : A R r →ₗ[R] R :=
  (basis hr).coord ⟨r - 1, by omega⟩

omit [Nontrivial R] in
private lemma tr : (t (R := R) (r := r)) ^ r = 1 := by
  have H : aeval t (P R r) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self;
  simpa only [P, map_sub, map_pow, aeval_X, map_one, sub_eq_zero] using H

private lemma power (hr : 0 < r) (n : ℕ) :
    L (R := R) hr (t ^ n) = if n % r = r - 1 then 1 else 0 := by
  have T : (t : A R r) ^ n = t ^ (n % r) := by
    conv_lhs => rw [← Nat.mod_add_div n r, pow_add, pow_mul, tr, one_pow, mul_one]
  let i : Fin r := ⟨n % r, Nat.mod_lt _ hr⟩;
  rw [T, ← show (basis hr) i = (t : A R r) ^ (n % r) from basisVal ..];
  change ((basis hr).repr ((basis hr) i)) ⟨r - 1, by omega⟩ = _;
  rw [Module.Basis.repr_self, Finsupp.single_apply]; simp only [Fin.mk.injEq, i]

private lemma hit (hr : 0 < r) (n i : ℕ) (I : i < r) :
    (n + i) % r = r - 1 ↔ i = r - 1 - n % r := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt I]; have H := Nat.mod_lt n hr; by_cases L : n % r + i < r
  · rw [Nat.mod_eq_of_lt L]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma probe (hr : 0 < r) (a : R) (n j : ℕ) (J : j < r) :
    L hr (t ^ n * ((t : A R r) + algebraMap R _ a) ^ j) =
      let k := r - 1 - n % r;
      (j.choose k : R) * a ^ (j - k) := by
  let k := r - 1 - n % r
  have term (i : ℕ) :
    t ^ n * ((t : A R r) ^ i * (algebraMap R _ a) ^ (j - i) * (j.choose i : A R r)) =
      ((j.choose i : R) * a ^ (j - i)) • (t ^ (n + i)) :=
    by rw [Algebra.smul_def, map_mul, map_pow, map_natCast, pow_add]; ring
  rw [add_pow, Finset.mul_sum]; simp_rw [term, map_sum, map_smul, smul_eq_mul, power hr];
  by_cases K : k ≤ j
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left ((hit hr n k (by omega)).mpr rfl), mul_one]
    · intro b B h;
      rw [ite_eq_right (fun e ↦ h ((hit hr n b (by have := Finset.mem_range.mp B; omega)).mp e)),
        mul_zero]
    · simp [K]
  · rw [Finset.sum_eq_zero,
      show j.choose (r - 1 - n % r) = 0 from
        Nat.choose_eq_zero_of_lt (by change j < k; omega)];
    · simp
    · intro b B; rw [ite_eq_right ?_, mul_zero]; intro e; have H := Finset.mem_range.mp B;
      have := (hit hr n b (by omega)).mp e; omega

private lemma detect (hr : 0 < r) (a : R) (y : A R r) :
    (∀ j < r, L hr (((t : A R r) + algebraMap R _ a) ^ j * y) = 0) ↔ y = 0 := by
  constructor
  · intro H; let z := (t : A R r) + algebraMap R _ a
    have P (j : ℕ) (J : j < r) : L hr ((t : A R r) ^ j * y) = 0 := by
      have T : (t : A R r) = z + algebraMap R _ (-a) := by dsimp [z]; rw [map_neg]; ring
      conv_lhs => rw [T, add_pow, Finset.sum_mul, map_sum]
      apply Finset.sum_eq_zero; intro i I;
      have E :
        z ^ i * (algebraMap R (A R r) (-a)) ^ (j - i) * (j.choose i : A R r) * y =
          ((j.choose i : R) * (-a) ^ (j - i)) • (z ^ i * y) :=
        by rw [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring
      rw [E, map_smul, H i (by have := Finset.mem_range.mp I; omega), smul_zero]
    apply (basis hr).repr.injective; ext i; rw [map_zero]; change (basis hr).repr y i = 0
    let j := r - 1 - i.val; have J : j < r := by dsimp [j]; omega
    have E := P j J
    conv at E => lhs; rw [← (basis hr).sum_repr y, Finset.mul_sum, map_sum]
    have T (k : Fin r) :
      L hr ((t : A R r) ^ j * ((basis hr).repr y k • (basis hr) k)) =
        (basis hr).repr y k * (if (j + k.val) % r = r - 1 then 1 else 0) :=
      by rw [basisVal, mul_smul_comm, ← pow_add, map_smul, smul_eq_mul, power]
    simp_rw [T] at E; have K : j % r = j := Nat.mod_eq_of_lt J
    rw [Finset.sum_eq_single i] at E
    · rw [ite_eq_left ((hit hr j i i.isLt).mpr (by dsimp [j] at *; omega)), mul_one] at E; exact E
    · intro b _ h; rw [ite_eq_right ?_, mul_zero]; intro A; apply h; apply Fin.ext;
      have V := (hit hr j b b.isLt).mp A; dsimp [j] at *; omega
    · simp
  · rintro rfl j _; simp

private lemma build (hr : 0 < r) (a : R) :
    ∃ f : ℕ → R,
      (∀ j < r, f j = if j = r - 1 then 1 else 0) ∧
        (∀ t,
            f (t + r) =
              f t - ∑ j ∈ Finset.range r, (r.choose j : R) * (-a) ^ (r - j) * f (t + j)) ∧
          ∀ n : ℕ,
            ((t : A R r) + algebraMap R _ a) ^ n = t ^ n + algebraMap R _ a ↔
              ∀ j < r,
                let k := r - 1 - n % r;
                f (n + j) = (j.choose k : R) * a ^ (j - k) + a * f j := by
  let z := (t : A R r) + algebraMap R _ a; let f (j : ℕ) := L hr (z ^ j); use f
  have E (j i : ℕ) :
    L hr (z ^ j * (z ^ i * (algebraMap R _ (-a)) ^ (r - i) * (r.choose i : A R r))) =
      (r.choose i : R) * (-a) ^ (r - i) * f (j + i) := by
    rw [show
        z ^ j * (z ^ i * (algebraMap R _ (-a)) ^ (r - i) * (r.choose i : A R r)) =
          ((r.choose i : R) * (-a) ^ (r - i)) • (z ^ (j + i))
        by rw [Algebra.smul_def, map_mul, map_pow, map_natCast, pow_add]; ring,
      map_smul];
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j J; have T := probe hr a 0 j J;
    rw [pow_zero, one_mul, Nat.zero_mod, Nat.sub_zero] at T; dsimp only at T;
    change L hr (z ^ j) = _; rw [T]; split_ifs with Q; · subst j; simp
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro j; have H : z + algebraMap R _ (-a) = t := by dsimp [z]; rw [map_neg]; ring
    have V :=
      congrArg (fun w : A R r ↦ L hr (z ^ j * w))
        (show (z + algebraMap R _ (-a)) ^ r = 1 by rw [H, tr]);
    rw [add_pow z (algebraMap R _ (-a)) r, Finset.mul_sum, map_sum, mul_one,
      Finset.sum_range_succ] at V;
    simp_rw [E] at V;
    rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul] at V;
    change _ = f j at V; linear_combination V
  · intro n; change z ^ n = _ ↔ _; rw [← sub_eq_zero, ← detect hr a]; apply forall_congr';
    intro j; apply forall_congr'; intro J; have T := probe hr a n j J;
    change L hr (z ^ j * (z ^ n - (t ^ n + algebraMap R _ a))) = 0 ↔ _;
    rw [mul_sub, mul_add, map_sub, map_add, ← pow_add, add_comm j n, mul_comm (z ^ j) (t ^ n),
      T, show z ^ j * algebraMap R _ a = a • z ^ j by rw [Algebra.smul_def, mul_comm],
      map_smul, smul_eq_mul, sub_eq_zero]

end
end CyclicBinomial
open CyclicBinomial Polynomial

/-- **Division-free recurrences for cyclic binomial congruences.**

For a modulus $m\ge2$, a period $r\ge1$ and any residue $a$, take the sequence with first
$r-1$ terms zero, next term one, and characteristic polynomial $(T-a)^r-1$. Testing
$(X+a)^n=X^n+a$ modulo $m$ and $X^r-1$ is equivalent to testing $r$ consecutive terms
of this sequence. No coprimality between the modulus, exponent and period is required.

Source: A. Granville, [It is easy to determine whether a given integer is prime](https://dms.umontreal.ca/~andrew/PDF/Bulletin04.pdf#page=33),
§8.6, Proposition 8.8, pp. 35–36. The source gives the recurrence test when the exponent
is the modulus and is coprime to the period. The coefficient argument removes both restrictions. -/
public theorem division_free_cyclic_binomial_recurrences (m r : ℕ) (hm : 2 ≤ m) (hr : 0 < r)
    (a : ZMod m) :
    let A := AdjoinRoot (X ^ r - 1 : (ZMod m)[X]);
    let x : A := AdjoinRoot.root _
    ∃ f : ℕ → ZMod m,
      (∀ j < r, f j = if j = r - 1 then 1 else 0) ∧
        (∀ t,
            f (t + r) =
              f t -
                ∑ j ∈ Finset.range r, (r.choose j : ZMod m) * (-a) ^ (r - j) * f (t + j)) ∧
          ∀ n : ℕ,
            (x + algebraMap (ZMod m) A a) ^ n = x ^ n + algebraMap (ZMod m) A a ↔
              ∀ j < r,
                let k := r - 1 - n % r;
                f (n + j) = (j.choose k : ZMod m) * a ^ (j - k) + a * f j :=
  by let nz : Fact (1 < m) := ⟨hm⟩; exact build hr a

end MetaMathlibExt
