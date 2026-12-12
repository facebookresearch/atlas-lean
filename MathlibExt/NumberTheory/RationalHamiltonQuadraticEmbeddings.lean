/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Squarefree.Basic
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Quadratic subfields of the rational Hamilton algebra

## References

* J. S. Milne, *Class Field Theory*, Chapter IV, Exercise 5.8.
-/
open scoped Quaternion
namespace Quaternion
private abbrev K (d : ℤ) :=
  QuadraticAlgebra ℚ (d : ℚ) 0

private abbrev gen (d : ℤ) : K d :=
  QuadraticAlgebra.omega

private abbrev pureQ (x y z : ℚ) : ℍ[ℚ] :=
  ⟨0, x, y, z⟩

private lemma rootSq {d : ℤ} (f : K d →ₐ[ℚ] ℍ[ℚ]) :
    f (gen d) * f (gen d) = (⟨(d : ℚ), 0, 0, 0⟩ : ℍ[ℚ]) := by
  have h := (QuadraticAlgebra.lift.symm f).prop
  change f (gen d) * f (gen d) = (d : ℚ) • 1 + (0 : ℚ) • f (gen d) at h
  rw [h, zero_smul, add_zero]; ext <;> simp

private lemma coords {d : ℤ} (ns : ¬IsSquare d) (u : ℍ[ℚ])
    (h : u * u = (⟨(d : ℚ), 0, 0, 0⟩ : ℍ[ℚ])) :
    u.re = 0 ∧ u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = -(d : ℚ) := by
  have a := congrArg (fun q : ℍ[ℚ] => q.re) h
  have b := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have c := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have k := congrArg (fun q : ℍ[ℚ] => q.imK) h
  change (u * u).re = (d : ℚ) at a; change (u * u).imI = 0 at b
  change (u * u).imJ = 0 at c; change (u * u).imK = 0 at k; rw [re_mul] at a
  rw [imI_mul] at b; rw [imJ_mul] at c; rw [imK_mul] at k
  have r : u.re = 0 := by
    by_contra hn
    have i : u.imI = 0 :=
      (mul_eq_zero.mp (show u.re * u.imI = 0 by linarith only [b])).resolve_left hn
    have j : u.imJ = 0 :=
      (mul_eq_zero.mp (show u.re * u.imJ = 0 by linarith only [c])).resolve_left hn
    have t : u.imK = 0 :=
      (mul_eq_zero.mp (show u.re * u.imK = 0 by linarith only [k])).resolve_left hn
    apply ns; apply Rat.isSquare_intCast_iff.mp
    exact ⟨u.re, by rw [i, j, t] at a; linarith⟩
  exact ⟨r, by rw [r] at a; linarith⟩

private lemma avoidSeven (n : ℕ) (x y z : ℚ) (rep : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    n % 8 ≠ 7 := by
  let D := x.den * y.den * z.den; let A : ℤ := x.num * y.den * z.den
  let B : ℤ := y.num * x.den * z.den; let C : ℤ := z.num * x.den * y.den
  have dn : D ≠ 0 := by dsimp [D]; positivity
  have t : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 + (C : ℚ) ^ 2 = n * (D : ℚ) ^ 2 := by
    dsimp [A, B, C, D]; push_cast
    rw [← Rat.num_div_den x, ← Rat.num_div_den y, ← Rat.num_div_den z] at rep
    field_simp at rep; linear_combination rep
  have e : A.natAbs ^ 2 + B.natAbs ^ 2 + C.natAbs ^ 2 = n * D ^ 2 := by
    have h : A ^ 2 + B ^ 2 + C ^ 2 = (n : ℤ) * (D : ℤ) ^ 2 := by exact_mod_cast t
    exact_mod_cast
      (show
        (A.natAbs : ℤ) ^ 2 + (B.natAbs : ℤ) ^ 2 + (C.natAbs : ℤ) ^ 2 =
          (n : ℤ) * (D : ℤ) ^ 2
        by simpa only [Int.natCast_natAbs, sq_abs] using h)
  have forbidden :=
    Nat.not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares _
      ⟨_, _, _, e⟩
  obtain ⟨k, m, odd, dm⟩ := Nat.exists_eq_two_pow_mul_odd dn; intro bad
  have mo : m ^ 2 % 8 = 1 := by
    have hm := Nat.mod_lt m (by decide : 0 < 8)
    have hh := Nat.odd_iff.mp odd; rw [Nat.pow_mod]; interval_cases h : m % 8 <;> omega
  have rem : (n * m ^ 2) % 8 = 7 := by rw [Nat.mul_mod, bad, mo]
  apply forbidden; refine ⟨k, n * m ^ 2 / 8, ?_⟩
  rw [dm, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; change n * (4 ^ k * m ^ 2) = _
  have eq : 8 * (n * m ^ 2 / 8) + 7 = n * m ^ 2 := by omega
  rw [eq]; ring

private lemma integralTriple (d : ℤ) (sf : Squarefree d) (not7 : d.natAbs % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = d.natAbs := by
  apply Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
  rintro ⟨k, b, h⟩
  cases k with
  | zero => apply not7; rw [h]; omega
  | succ k =>
    have bad :=
      (Int.squarefree_natAbs.mpr sf) 2
        (show 2 * 2 ∣ d.natAbs by rw [h, pow_succ]; exact ⟨4 ^ k * (8 * b + 7), by ring⟩)
    norm_num at bad

private lemma liftPure {d : ℤ} {x y z : ℚ} (h : x ^ 2 + y ^ 2 + z ^ 2 = -(d : ℚ)) :
    ∃ f : K d →ₐ[ℚ] ℍ[ℚ], f (gen d) = pureQ x y z := by
  let u := pureQ x y z
  have ru : u * u = (d : ℚ) • 1 + (0 : ℚ) • u := by ext <;> simp [u, pureQ] <;> linarith
  exact ⟨QuadraticAlgebra.lift ⟨u, ru⟩, by simp [gen, u]⟩

private lemma transport {d : ℤ} (ns : ¬IsSquare d) (f g : K d →ₐ[ℚ] ℍ[ℚ]) :
    ∃ a : ℍ[ℚ], a ≠ 0 ∧ ∀ t, a * f t * a⁻¹ = g t := by
  let u := f (gen d); let v := g (gen d); have hu := rootSq f; have hv := rootSq g
  change u * u = _ at hu; change v * v = _ at hv; have ru := (coords ns u hu).1
  have witness : ∃ a : ℍ[ℚ], a ≠ 0 ∧ a * u = v * a := by
    by_cases hn : u + v = 0
    · have vu : v = -u := by rw [add_comm, add_eq_zero_iff_eq_neg] at hn; exact hn
      by_cases h : u.imI = 0 ∧ u.imJ = 0
      · exact
          ⟨pureQ 1 0 0, by
            intro e; have := congrArg (fun q : ℍ[ℚ] => q.imI) e
            norm_num [pureQ] at this, by rw [vu]; ext <;> simp [pureQ, h.1, h.2, ru]⟩
      · refine ⟨pureQ (-u.imJ) u.imI 0, ?_, ?_⟩
        · intro e; apply h
          exact
            ⟨by simpa [pureQ] using congrArg (fun q : ℍ[ℚ] => q.imJ) e, by
              simpa [pureQ] using congrArg (fun q : ℍ[ℚ] => q.imI) e⟩
        · rw [vu]; ext <;> simp [pureQ, ru] <;> ring
    · exact ⟨u + v, hn, by rw [add_mul, mul_add, hu, hv, add_comm]⟩
  obtain ⟨a, hn, eq⟩ := witness; refine ⟨a, hn, fun t => ?_⟩
  have e : a * f t = g t * a := by
    rw [← QuadraticAlgebra.re_smul_add_im_smul t]
    simp only [map_add, map_smul, map_one, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul]
    rw [eq]
  rw [e, mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- **The quadratic fields inside the rational Hamilton quaternions $(-1,-1)_{\mathbb Q}$.**
A squarefree nonsquare radicand $d$ gives an embedding exactly when it is negative and its
absolute value is not seven modulo eight. The image of $\sqrt d$ is then a pure quaternion,
and its three coordinates may be chosen integral. All embeddings for a fixed radicand are
conjugate.

Source: the embedding problem for a given rational central division algebra is posed as an
exercise in J. S. Milne, [*Class Field
Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), IV, Exercise 5.8, p. 145. The
congruence criterion and coordinates here specialize the problem to Hamilton’s algebra.
-/
public theorem quadratic_fields_embedding_in_rational_hamilton_quaternions (d : ℤ)
    (sf : Squarefree d) (ns : ¬IsSquare d) :
    let E := QuadraticAlgebra ℚ (d : ℚ) 0
    let r := (QuadraticAlgebra.omega : E)
    (Nonempty (E →ₐ[ℚ] ℍ[ℚ]) ↔ d < 0 ∧ d.natAbs % 8 ≠ 7) ∧
      (∀ f : E →ₐ[ℚ] ℍ[ℚ],
          Function.Injective f ∧
            (f r).re = 0 ∧ (f r).imI ^ 2 + (f r).imJ ^ 2 + (f r).imK ^ 2 = -(d : ℚ)) ∧
        (d < 0 →
            d.natAbs % 8 ≠ 7 → ∃ (f : E →ₐ[ℚ] ℍ[ℚ]) (x y z : ℕ), f r = ⟨0, x, y, z⟩) ∧
          ∀ f g : E →ₐ[ℚ] ℍ[ℚ], ∃ a : ℍ[ℚ], a ≠ 0 ∧ ∀ t, a * f t * a⁻¹ = g t := by
  intro E r; have dn : d ≠ 0 := fun e => ns (e ▸ IsSquare.zero)
  have fact : Fact (∀ q : ℚ, q ^ 2 ≠ (d : ℚ) + 0 * q) :=
    ⟨fun q h => ns (Rat.isSquare_intCast_iff.mp ⟨q, by simpa [sq] using h.symm⟩)⟩
  have integral (neg : d < 0) (ok : d.natAbs % 8 ≠ 7) :
    ∃ (f : E →ₐ[ℚ] ℍ[ℚ]) (x y z : ℕ), f r = ⟨0, x, y, z⟩ := by
    obtain ⟨x, y, z, eq⟩ := integralTriple d sf ok
    have nd : (d.natAbs : ℤ) = -d := by rw [Int.natCast_natAbs, abs_of_neg neg]
    obtain ⟨f, h⟩ :=
      liftPure (d := d) (x := (x : ℚ)) (y := (y : ℚ)) (z := (z : ℚ))
        (by
          have h : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = (d.natAbs : ℤ) := by
            exact_mod_cast eq
          exact_mod_cast h.trans nd)
    exact ⟨f, x, y, z, h⟩
  refine
    ⟨⟨?_, fun ⟨h, k⟩ => by obtain ⟨f, _⟩ := integral h k; exact ⟨f⟩⟩, fun f =>
      ⟨f.injective, coords ns _ (rootSq f)⟩, integral, transport ns⟩
  rintro ⟨f⟩; have e := (coords ns _ (rootSq f)).2
  have neg : d < 0 := by
    by_contra! h
    have hp : (0 : ℚ) < d := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm dn))
    nlinarith [sq_nonneg (f r).imI, sq_nonneg (f r).imJ, sq_nonneg (f r).imK]
  exact
    ⟨neg, by
      apply avoidSeven _ (f r).imI (f r).imJ (f r).imK
      have nd : (d.natAbs : ℤ) = -d := by rw [Int.natCast_natAbs, abs_of_neg neg]
      rw [e]
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun t : ℤ => (t : ℚ)) nd.symm⟩


end Quaternion
