/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.KroneckerCongruence
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# Normalization of the Kronecker special fiber

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §6, Theorem 6.1.
-/
open Polynomial
namespace ModularCurve
private abbrev P (p : ℕ) :=
  Polynomial (ZMod p)

private abbrev T (p : ℕ) :=
  Polynomial (P p)

private noncomputable abbrev a (p : ℕ) : T p :=
  X - C (X ^ p)

private noncomputable abbrev b (p : ℕ) : T p :=
  C X - X ^ p

private noncomputable abbrev d (p : ℕ) : P p :=
  X ^ (p * p) - X

private noncomputable abbrev l (p : ℕ) : T p →+* P p :=
  evalRingHom (X ^ p)

private noncomputable abbrev r (p : ℕ) : T p →+* P p :=
  (l p).comp Bivariate.swap.toRingEquiv.toRingHom

private noncomputable abbrev H (p : ℕ) : T p →+* P p × P p :=
  (l p).prod (r p)

private noncomputable abbrev f (p : ℕ) (u : P p) :=
  u.comp (X ^ p)

private lemma baseC (p : ℕ) (u : P p) : r p (C u) = f p u := by
  change (u |> C |> Bivariate.swap).eval _ = _; rw [Bivariate.swap_C, eval_map]; rfl

private lemma baseY (p : ℕ) (u : P p) : r p (u.map C) = u := by
  change (Bivariate.swap (u.map C)).eval _ = _; rw [Bivariate.swap_map_C, eval_C]

private lemma ra (p : ℕ) : r p (a p) = -d p := by
  change (r p) (X - C ((X : P p) ^ p)) = _; rw [map_sub, baseC]
  change (Bivariate.swap X).eval _ - ((X : P p) ^ p).comp (X ^ p) = _
  rw [Bivariate.swap_Y, eval_C, pow_comp, X_comp, ← pow_mul]; dsimp [d]; ring

private lemma dn {p : ℕ} (hp : p.Prime) : d p ≠ 0 := by
  have primeKroneckerNorm : Fact p.Prime := ⟨hp⟩; intro e; have n := congrArg natDegree e
  rw [Polynomial.natDegree_X_pow_sub_X (by nlinarith [hp.two_le]), natDegree_zero] at n
  nlinarith [hp.two_le]

private lemma leftker (p : ℕ) (u : T p) : l p u = 0 ↔ a p ∣ u :=
  dvd_iff_isRoot.symm

private lemma rightker (p : ℕ) (u : T p) : r p u = 0 ↔ b p ∣ u := by
  change l p (Bivariate.swap u) = 0 ↔ _; rw [leftker]
  have s : Bivariate.swap (a p) = b p := by
    dsimp only [a, b]
    rw [map_sub, Bivariate.swap_Y, C_pow, map_pow, Bivariate.swap_X]
  constructor <;> rintro ⟨q, e⟩
  · refine ⟨Bivariate.swap q, ?_⟩
    simpa only [map_mul, Bivariate.swap_swap_apply, s] using congrArg Bivariate.swap e
  · rw [e, map_mul, ← s, Bivariate.swap_swap_apply]; exact dvd_mul_right ..

private lemma ker (p : ℕ) [Fact p.Prime] (u : T p) :
    H p u = 0 ↔ ((C (X ^ p) - X) * b p) ∣ u := by
  have n := dn (Fact.out : p.Prime); change (l p u, r p u) = (0, 0) ↔ _
  rw [Prod.mk.injEq, leftker]; constructor
  · rintro ⟨⟨v, rfl⟩, e⟩; rw [map_mul, ra, mul_eq_zero] at e
    obtain ⟨w, h⟩ := (rightker p v).mp (e.resolve_left (neg_ne_zero.mpr n))
    refine ⟨-w, ?_⟩; dsimp only [a]; rw [h]; ring
  · rintro ⟨q, rfl⟩; constructor
    · refine ⟨-(b p * q), ?_⟩; dsimp only [a]; ring
    · apply (rightker ..).mpr; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

private lemma image (p : ℕ) (u v : P p) : (u, v) ∈ (H p).range ↔ d p ∣ f p u - v := by
  constructor
  · rintro ⟨s, eq⟩; have le : l p s = u := congrArg Prod.fst eq
    have re : r p s = v := congrArg Prod.snd eq
    have dv := Polynomial.X_sub_C_dvd_sub_C_eval (a := (X : P p) ^ p) (p := s)
    obtain ⟨q, hq⟩ := dv; change s - C (l p s) = a p * q at hq
    have e := congrArg (r p) hq; rw [map_sub, map_mul, le, re, baseC, ra] at e
    exact ⟨r p q, by linear_combination -e⟩
  · rintro ⟨q, e⟩; refine ⟨C u + (a p) * (q.map C), Prod.ext ?_ ?_⟩
    · change (l p) (_ + _) = u; rw [map_add, map_mul, show l p (a p) = 0 by
      simp [a, l]]
      simp [l]
    · change (r p) (_ + _) = v; rw [map_add, map_mul, baseC, ra, baseY]
      linear_combination e

private lemma flip {p : ℕ} {u v : P p} (h : (u, v) ∈ (H p).range) :
    (v, u) ∈ (H p).range := by
  obtain ⟨w, e⟩ := h; refine ⟨Bivariate.swap w, ?_⟩; apply Prod.ext
  · exact congrArg Prod.snd e
  · change l p (Bivariate.swap (Bivariate.swap w)) = u; rw [Bivariate.swap_swap_apply]
    exact congrArg Prod.fst e

private lemma clear {p : ℕ} {u v : P p} (hu : d p ∣ u) (hv : d p ∣ v) :
    (u, v) ∈ (H p).range := by
  have side {w : P p} (h : d p ∣ w) : ((0 : P p), w) ∈ (H p).range :=
    (image ..).mpr (by simpa [f] using h.neg_right)
  exact (H p).range.add_mem (flip (side hu)) (side hv) |> (by simpa using ·)

private lemma conductor (p : ℕ) (u v : P p) :
    (∀ t : P p × P p, (u, v) * t ∈ (H p).range) ↔ d p ∣ u ∧ d p ∣ v := by
  constructor
  · intro h; have l : (u, 0) ∈ (H p).range := by simpa using h (1, 0)
    have r : (0, v) ∈ (H p).range := by simpa using h (0, 1)
    have hl := (image ..).mp (flip l); have hr := (image ..).mp r
    simpa [f] using And.intro hl hr
  · rintro ⟨x, y⟩ t; exact clear (dvd_mul_of_dvd_left x _) (dvd_mul_of_dvd_left y _)

private abbrev K (p : ℕ) :=
  RatFunc (ZMod p)

private noncomputable abbrev incl (p : ℕ) [Fact p.Prime] : P p × P p →+* K p × K p :=
  (algebraMap (P p) (K p)).prodMap (algebraMap (P p) (K p))

private noncomputable abbrev inclA (p : ℕ) [Fact p.Prime] :=
  (incl p).comp (H p).range.subtype

private noncomputable local instance kroneckerFractionPairAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (H p).range (K p × K p) :=
  (inclA p).toAlgebra

private lemma inj (p : ℕ) [Fact p.Prime] : Function.Injective (inclA p) := by
  intro x y h
  apply Subtype.ext
  exact
    Prod.ext (RatFunc.algebraMap_injective _ (congrArg Prod.fst h))
      (RatFunc.algebraMap_injective _ (congrArg Prod.snd h))

private lemma regular (p : ℕ) [Fact p.Prime] (x : (H p).range) :
    x ∈ nonZeroDivisors (H p).range ↔ x.val.1 ≠ 0 ∧ x.val.2 ≠ 0 := by
  let D := d p; have nd := dn (Fact.out : p.Prime); rw [mem_nonZeroDivisors_iff_right]
  constructor
  · intro hx; constructor
    · intro eq; let v : (H p).range := ⟨(D, 0), clear dvd_rfl (dvd_zero _)⟩
      have h : v * x = 0 := by
        apply Subtype.ext
        exact Prod.ext (by change D * x.val.1 = 0; rw [eq, mul_zero]) (zero_mul _)
      exact nd (congrArg (fun t : (H p).range => t.val.1) (hx v h))
    · intro eq; let v : (H p).range := ⟨(0, D), clear (dvd_zero _) dvd_rfl⟩
      have h : v * x = 0 := by
        apply Subtype.ext
        exact Prod.ext (zero_mul _) (by change D * x.val.2 = 0; rw [eq, mul_zero])
      exact nd (congrArg (fun t : (H p).range => t.val.2) (hx v h))
  · rintro ⟨h, k⟩ v e; apply Subtype.ext; apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg (fun t : (H p).range => t.val.1) e)).resolve_right h
    · exact (mul_eq_zero.mp (congrArg (fun t : (H p).range => t.val.2) e)).resolve_right k

private lemma fractions (p : ℕ) [Fact p.Prime] : IsFractionRing (H p).range (K p × K p) := by
  change IsLocalization (nonZeroDivisors (H p).range) (K p × K p)
  rw [isLocalization_iff]; refine ⟨?_, ?_, ?_⟩
  · intro y; obtain ⟨h, k⟩ := (regular ..).mp y.property; let b := inclA p y.val
    have nn : b.1 ≠ 0 ∧ b.2 ≠ 0 :=
      ⟨RatFunc.algebraMap_ne_zero h, RatFunc.algebraMap_ne_zero k⟩
    exact
      ⟨⟨b, (b.1⁻¹, b.2⁻¹), Prod.ext (mul_inv_cancel₀ nn.1) (mul_inv_cancel₀ nn.2),
          Prod.ext (inv_mul_cancel₀ nn.1) (inv_mul_cancel₀ nn.2)⟩,
        rfl⟩
  · rintro ⟨x, y⟩; let D := d p; have nz := dn (Fact.out : p.Prime)
    let v : (H p).range :=
      ⟨(D * x.denom, D * y.denom), clear (dvd_mul_right ..) (dvd_mul_right ..)⟩
    let u : (H p).range :=
      ⟨(D * x.num, D * y.num), clear (dvd_mul_right ..) (dvd_mul_right ..)⟩
    refine
      ⟨⟨u,
          ⟨v,
            (regular p v).mpr
              ⟨mul_ne_zero nz x.denom_ne_zero, mul_ne_zero nz y.denom_ne_zero⟩⟩⟩,
        ?_⟩
    have rat (z : K p) : z * algebraMap _ _ (D * z.denom) = algebraMap _ _ (D * z.num) := by
      rw [map_mul, map_mul, ← mul_assoc, mul_comm z, mul_assoc]; congr 1
      exact
        (eq_div_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom.symm
    exact Prod.ext (rat x) (rat y)
  · intro x y h; refine ⟨1, ?_⟩; rw [inj p h]

private lemma integral (p : ℕ) [Fact p.Prime] (z : K p × K p) :
    IsIntegral (H p).range z ↔ z ∈ (incl p).range := by
  let S := (H p).range; let i := algebraMap (P p) (K p)
  let c : S →+* K p × K p := inclA p
  let u : S →+* P p := (RingHom.fst _ _).comp S.subtype
  let v : S →+* P p := (RingHom.snd _ _).comp S.subtype
  constructor
  · rintro ⟨q, hq, e⟩; change q.eval₂ c z = 0 at e
    have z1 := congrArg (RingHom.fst (K p) (K p)) e
    have z2 := congrArg (RingHom.snd (K p) (K p)) e
    rw [Polynomial.hom_eval₂, map_zero] at z1 z2
    have iz (x : K p) (b : S →+* P p) (e : q.eval₂ (i.comp b) x = 0) :
      ∃ t : P p, i t = x :=
      IsIntegrallyClosed.isIntegral_iff.mp ⟨q.map b, hq.map _, by rw [eval₂_map]; exact e⟩
    obtain ⟨x, hx⟩ := iz z.1 u z1; obtain ⟨y, hy⟩ := iz z.2 v z2
    exact ⟨(x, y), Prod.ext hx hy⟩
  · rintro ⟨⟨x, y⟩, rfl⟩; let s : S := ⟨_, (H p).mem_range_self (C x)⟩
    let t : S := ⟨_, (H p).mem_range_self (y.map C)⟩
    refine ⟨(X - C s) * (X - C t), (monic_X_sub_C _).mul (monic_X_sub_C _), ?_⟩
    rw [eval₂_mul, eval₂_sub, eval₂_sub, eval₂_X, eval₂_C, eval₂_C]; apply Prod.ext
    · change (i x - i (l p (C x))) * _ = 0; simp [l]
    · change _ * (i y - i (r p (y.map C))) = 0; rw [baseY, sub_self, mul_zero]

open Classical in
private lemma nodes (p : ℕ) [Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    let D : k[X] := X ^ (p * p) - X
    D.Separable ∧ D.roots.toFinset.card = p * p := by
  classical
  intro k D; have h := (Fact.out : p.Prime).two_le
  have der : D.derivative = -1 := by dsimp [D]; simp [derivative_pow]
  have sep : D.Separable := by
    change IsCoprime D D.derivative; rw [der]
    exact ⟨0, -1, by ring⟩
  refine ⟨sep, ?_⟩
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_X (by nlinarith : 1 < p * p)]

private lemma pointCount (p : ℕ) [Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    let F : Option k → Option k := Option.map (· ^ p)
    Nat.card { q : Option k × Option k // q.2 = F q.1 ∧ q.1 = F q.2 } = p * p + 1 := by
  classical
  intro k F; let D : k[X] := X ^ (p * p) - X; have pr := (Fact.out : p.Prime).two_le
  have ne : D ≠ 0 := by
    intro h; have e := congrArg natDegree h
    change (X ^ (p * p) - X : k[X]).natDegree = natDegree (0 : k[X]) at e
    rw [natDegree_X_pow_sub_X (by nlinarith : 1 < p * p), natDegree_zero] at e; nlinarith
  have root (t : k) : t ∈ D.roots.toFinset ↔ t ^ (p * p) = t := by
    rw [Multiset.mem_toFinset, mem_roots ne, IsRoot.def]; simp [D, sub_eq_zero]
  let e :
    Option ↥D.roots.toFinset ≃ { q : Option k × Option k // q.2 = F q.1 ∧ q.1 = F q.2 } :=
    {
      toFun := fun
        | none => ⟨(none, none), rfl, rfl⟩
        | some t =>
          ⟨(some t.val, some (t.val ^ p)), rfl, by
            change some t.val = some ((t.val ^ p) ^ p)
            rw [← pow_mul, (root t.val).mp t.property]⟩,
      invFun := fun q =>
        match h : q.val.1 with
        | none => none
        | some z =>
          some
            ⟨z,
              (root z).mpr
                (by
                  have t := q.property.2; rw [q.property.1, h] at t
                  change some z = some ((z ^ p) ^ p) at t; rw [pow_mul]
                  exact (Option.some.inj t).symm)⟩,
      left_inv := by rintro (_ | x) <;> rfl,
      right_inv := by
        rintro ⟨⟨x, y⟩, h, u⟩; change y = F x at h; subst y
        cases x <;> rfl }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe]
  exact congrArg (· + 1) (nodes p).2

open Classical in
/--
**The normalization and conductor of the prime modular equation in its residue characteristic.**
Let $p$ be prime and $\Phi_p$ the modular polynomial. Modulo $p$, $\Phi_p(X,Y)=(X^p-Y)(X-Y^p)$, the
union of the Frobenius graph and its transpose. The affine normalization is
$\mathbb F_p[t]\times\mathbb F_p[t]$, via $t\mapsto(t,t^p)$ and $t\mapsto(t^p,t)$, and a pair
$(f,g)$ comes from the curve exactly when $t^{p^2}-t$ divides $f(t^p)-g(t)$. On each branch the
conductor is generated by $t^{p^2}-t$. The two smooth branches meet transversely at the $p^2$
affine points with coordinates in $\mathbb F_{p^2}$, and also meet at the point at infinity,
$p^2+1$ intersection points in all.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §6, Theorem 6.1, p. 88 and
its prime reduction, p. 90. The normalization, conductor, and geometric intersections are
derived here.
-/
public theorem kronecker_special_fiber_normalization_conductor_and_nodes (p : ℕ)
    [Fact p.Prime] (data : ModularPolynomialData p) :
    let B := Polynomial (ZMod p)
    let Q := RatFunc (ZMod p)
    let D := (X ^ (p * p) - X : B)
    let Φ := data.Φ.map (mapRingHom (Int.castRingHom (ZMod p)))
    let e :=
      (evalRingHom ((X : B) ^ p)).prod
        ((evalRingHom ((X : B) ^ p)).comp Bivariate.swap.toRingEquiv.toRingHom)
    let i := (algebraMap B Q).prodMap (algebraMap B Q)
    Nonempty ((Polynomial B ⧸ Ideal.span { Φ }) ≃+* e.range) ∧
      (∀ u v : B, (u, v) ∈ e.range ↔ D ∣ u.comp (X ^ p) - v) ∧
        (∀ u v : B, (∀ t : B × B, (u, v) * t ∈ e.range) ↔ D ∣ u ∧ D ∣ v) ∧
          (letI _kroneckerNodeFractionMap : Algebra e.range (Q × Q) :=
              (i.comp e.range.subtype).toAlgebra;
            IsFractionRing e.range (Q × Q) ∧
              ∀ z : Q × Q, IsIntegral e.range z ↔ z ∈ i.range) ∧
            let k := AlgebraicClosure (ZMod p)
            let F : Option k → Option k := Option.map (· ^ p)
            let E : k[X] := X ^ (p * p) - X
            E.Separable ∧
              E.roots.toFinset.card = p * p ∧
                Nat.card { q : Option k × Option k // q.2 = F q.1 ∧ q.1 = F q.2 } =
                    p * p + 1 ∧
                  ∀ x y : k,
                    y = x ^ p →
                      x = y ^ p →
                        (∀ u v : k,
                            (y + v) - (x + u) ^ p = v - u ^ p ∧
                              (x + u) - (y + v) ^ p = u - v ^ p) ∧
                          (X ^ p : k[X]).derivative = 0 ∧
                            (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by
  classical
  intro B Q D Φ e i
  have eq : Ideal.span { Φ } = RingHom.ker e := by
    ext s
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]; change Φ ∣ s ↔ H p s = 0
    rw [ker, show Φ = (C (X ^ p) - X) * b p from data.map_zmod_eq p]
  refine
    ⟨⟨(Ideal.quotEquivOfEq eq).trans e.quotientKerEquivRange⟩, image p, conductor p,
      ⟨fractions p, integral p⟩, (nodes p).1, (nodes p).2, pointCount p, ?_⟩
  intro x y hy hx; refine ⟨fun u v => ?_, ?_, ?_⟩
  · rw [add_pow_char, add_pow_char, ← hy, ← hx]; constructor <;> ring
  · simp [derivative_pow]
  · simp [Matrix.det_fin_two]


end ModularCurve
