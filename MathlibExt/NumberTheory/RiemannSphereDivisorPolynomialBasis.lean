/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# An explicit Riemann–Roch basis on the projective line

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §1, Exercise 1.24(b).
-/
open Polynomial Finset
namespace RatFunc
private abbrev R :=
  RatFunc ℂ

private noncomputable abbrev Pmap :=
  algebraMap ℂ[X] R

private noncomputable abbrev ord (a : ℂ) (f : R) : ℤ :=
  (rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom

private lemma ordP (a : ℂ) (P : ℂ[X]) : ord a (Pmap P) = (rootMultiplicity a P : ℤ) := by
  simp [ord, Pmap, num_algebraMap, denom_algebraMap]

private lemma ordMul (a : ℂ) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord a (f * g) = ord a f + ord a g := by
  have ne := mul_ne_zero hf hg
  have nf := num_ne_zero hf; have ng := num_ne_zero hg; have nfg := num_ne_zero ne
  have df := denom_ne_zero f; have dg := denom_ne_zero g
  have dfg := denom_ne_zero (f * g)
  have e := congrArg (rootMultiplicity a) (num_denom_mul f g)
  simp only [rootMultiplicity_mul (mul_ne_zero nfg (mul_ne_zero df dg)),
    rootMultiplicity_mul (mul_ne_zero df dg),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero nf ng) dfg),
    rootMultiplicity_mul (mul_ne_zero nf ng)] at e
  dsimp only [ord]; omega

private lemma noPoles {f : R} (hf : f ≠ 0) (h : ∀ a, 0 ≤ ord a f) : Pmap f.num = f := by
  have d0 : f.denom.degree = 0 := by
    by_contra np
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f.denom np
    have dn := (rootMultiplicity_pos f.denom_ne_zero).mpr hx; have nn := h x
    change 0 ≤ (rootMultiplicity x f.num : ℤ) - rootMultiplicity x f.denom at nn
    have hy :=
      (rootMultiplicity_pos (num_ne_zero hf)).mp
        (by omega : 0 < rootMultiplicity x f.num)
    obtain ⟨u, v, uv⟩ := isCoprime_num_denom f; have e := congrArg (Polynomial.eval x) uv
    simp [Polynomial.IsRoot.def.mp hx, Polynomial.IsRoot.def.mp hy] at e
  have d1 :=
    eq_one_of_monic_natDegree_zero f.monic_denom
      (natDegree_eq_zero_iff_degree_le_zero.mpr d0.le)
  simpa [Pmap, d1] using num_div_denom f

private noncomputable abbrev lin (a : ℂ) : R :=
  Pmap (Polynomial.X - Polynomial.C a)

private lemma linNZ (a : ℂ) : lin a ≠ 0 :=
  algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)

private noncomputable abbrev factor (D : ℂ →₀ ℤ) : R :=
  D.prod (fun a m => lin a ^ (-m))

private lemma factorNZ (D : ℂ →₀ ℤ) : factor D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (linNZ a)

private lemma weight (w : R → ℤ) (one : w 1 = 0)
    (mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → w (x * y) = w x + w y) (D : ℂ →₀ ℤ) :
    w (factor D) = ∑ a ∈ D.support, -D a * w (lin a) := by
  let h : Rˣ →* Multiplicative ℤ :=
    { toFun := fun u => Multiplicative.ofAdd (w (u : R)), map_one' := one,
      map_mul' := fun u v => mul u.ne_zero v.ne_zero }
  let u (a : ℂ) := Units.mk0 (lin a) (linNZ a)
  have eq := map_prod h (fun a => u a ^ (-D a)) D.support
  apply_fun Multiplicative.toAdd at eq
  change w ((↑(∏ a ∈ D.support, u a ^ (-D a)) : R)) = _ at eq
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0, u] at eq
  change w (∏ a ∈ D.support, lin a ^ (-D a)) = _; rw [eq]; simp only [map_zpow]; rfl

private lemma ordFactor (D : ℂ →₀ ℤ) (a : ℂ) : ord a (factor D) = -D a := by
  classical
  have u : ord a 1 = 0 := by simp [ord]
  rw [weight (ord a) u (ordMul a)]; simp only [lin, ordP, rootMultiplicity_X_sub_C]
  by_cases ha : a ∈ D.support
  · rw [sum_eq_single a (fun b _ ne => by simp [Ne.symm ne]) (by simp [ha])]; simp
  · have hn := Finsupp.notMem_support_iff.mp ha; rw [hn, neg_zero]; apply sum_eq_zero
    intro b hb; simp [show a ≠ b from fun h => ha (h ▸ hb)]

private lemma degFactor (D : ℂ →₀ ℤ) : (factor D).intDegree = -D.sum (fun _ m => m) := by
  rw [weight intDegree intDegree_one (fun hx hy => intDegree_mul hx hy)]
  have deg (x : ℂ) : (lin x).intDegree = 1 := by
    rw [lin, intDegree_polynomial, natDegree_X_sub_C]; rfl
  simp only [deg, mul_one, sum_neg_distrib, Finsupp.sum]

private noncomputable abbrev degD (D : ℂ →₀ ℤ) (b : ℤ) :=
  b + D.sum (fun _ m => m)

private noncomputable abbrev embed (D : ℂ →₀ ℤ) (b : ℤ) :=
  (LinearMap.mulLeft ℂ (factor D)).comp
    (((IsScalarTower.toAlgHom ℂ ℂ[X] R).toLinearMap).comp
      (degreeLT ℂ (degD D b + 1).toNat).subtype)

private lemma inject (D : ℂ →₀ ℤ) (b : ℤ) : Function.Injective (embed D b) := by
  intro f g e; apply Subtype.ext; apply algebraMap_injective ℂ
  exact mul_left_cancel₀ (factorNZ D) e

private lemma bound {P : ℂ[X]} (hp : P ≠ 0) (k : ℤ) :
    P ∈ degreeLT ℂ (k + 1).toNat ↔ (P.natDegree : ℤ) ≤ k := by
  rw [mem_degreeLT, degree_eq_natDegree hp]; norm_cast; omega

private lemma member (D : ℂ →₀ ℤ) (b : ℤ) (f : R) :
    f ∈ (embed D b).range ↔ f = 0 ∨ (f.intDegree ≤ b ∧ ∀ a, -D a ≤ ord a f) := by
  constructor
  · rintro ⟨P, rfl⟩; by_cases z : (P : ℂ[X]) = 0
    · left; change factor D * Pmap (P : ℂ[X]) = 0; rw [z, map_zero, mul_zero]
    · right; have nz := algebraMap_ne_zero (K := ℂ) z
      have dd := (bound z _).mp P.property
      change (factor D * Pmap (P : ℂ[X])).intDegree ≤ _ ∧ _
      rw [intDegree_mul (factorNZ D) nz, degFactor, intDegree_polynomial]; constructor
      · dsimp only [degD] at dd; omega
      · intro a; change -D a ≤ ord a (factor D * Pmap (P : ℂ[X]))
        rw [ordMul a (factorNZ D) nz, ordFactor, ordP]; omega
  · rintro (rfl | ⟨atI, fin⟩)
    · exact Submodule.zero_mem _
    by_cases z : f = 0
    · rw [z]; exact Submodule.zero_mem _
    let g := f / factor D; have gn : g ≠ 0 := div_ne_zero z (factorNZ D)
    have e : factor D * g = f := by
      dsimp [g]
      rw [mul_comm, div_mul_cancel₀ _ (factorNZ D)]
    have gp :=
      noPoles gn
        (fun a => by
          have ef := ordMul a (factorNZ D) gn; rw [e, ordFactor] at ef
          have := fin a; omega)
    have n := num_ne_zero gn; have de := intDegree_mul (factorNZ D) gn
    rw [e, degFactor, ← gp, intDegree_polynomial] at de
    refine ⟨⟨g.num, (bound n _).mpr (by dsimp only [degD]; omega)⟩, ?_⟩
    change factor D * Pmap g.num = f; rw [gp, e]

private noncomputable abbrev basis (D : ℂ →₀ ℤ) (b : ℤ) :=
  (degreeLT.basis ℂ (degD D b + 1).toNat).map
    (LinearEquiv.ofInjective (embed D b) (inject D b))

private lemma dim (D : ℂ →₀ ℤ) (b : ℤ) :
    Module.finrank ℂ (embed D b).range = (degD D b + 1).toNat := by
  rw [Module.finrank_eq_card_basis (basis D b), Fintype.card_fin]

/-- **A basis for meromorphic functions with a prescribed divisor bound on the sphere.**
Let $D=\sum_Pn_PP$ be a divisor of degree $d$ on the Riemann sphere, and $L(D)$ the space of
rational functions $f$ with $f=0$ or $\operatorname{div}f+D\ge0$. If $d\ge0$, the functions
$z^k\prod_{a\ne\infty}(z-a)^{-n_a}$ for $0\le k\le d$ form a basis of $L(D)$; if $d<0$, then
$L(D)=0$. For the canonical divisor $K=-2\infty$, $\dim L(D)-\dim L(K-D)=d+1$.

Source: posed as an exercise in J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §1, Exercise 1.24(b) and
Example 1.23, p. 22.
-/
public theorem riemann_sphere_divisor_space_explicit_polynomial_basis :
    ∃ V : (ℂ →₀ ℤ) → ℤ → Submodule ℂ (RatFunc ℂ),
      ∀ (D : ℂ →₀ ℤ) (b : ℤ),
        let d := b + D.sum (fun _ m => m)
        let H : RatFunc ℂ := D.prod (fun a m => (RatFunc.X - RatFunc.C a) ^ (-m))
        (∀ f : RatFunc ℂ,
            f ∈ V D b ↔
              f = 0 ∨
                (f.intDegree ≤ b ∧
                  ∀ a,
                    -D a ≤ (rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom)) ∧
          (∃ B : Module.Basis (Fin (d + 1).toNat) ℂ (V D b),
              ∀ i, (B i : RatFunc ℂ) = H * RatFunc.X ^ (i : ℕ)) ∧
            Module.finrank ℂ (V D b) = (d + 1).toNat ∧
              (d < 0 → V D b = ⊥) ∧
                (Module.finrank ℂ (V D b) : ℤ) - Module.finrank ℂ (V (-D) (-2 - b)) =
                  d + 1 := by
  classical
  refine ⟨fun D b => (embed D b).range, ?_⟩; intro D b d H
  have hfac : H = factor D := by
    change
      (∏ a ∈ D.support, (RatFunc.X - RatFunc.C a) ^ (-D a)) =
        ∏ a ∈ D.support, (Pmap (Polynomial.X - Polynomial.C a)) ^ (-D a)
    simp only [map_sub, Pmap, algebraMap_X, algebraMap_C]
  refine ⟨member D b, ⟨basis D b, ?_⟩, dim D b, ?_, ?_⟩
  · intro i; change factor D * Pmap (degreeLT.basis ℂ (d + 1).toNat i : ℂ[X]) = _
    rw [degreeLT.basis_val, map_pow, algebraMap_X, hfac]
  · intro h; apply eq_bot_iff.mpr; intro f hf; by_contra ne; have ff : f ≠ 0 := ne
    obtain ⟨P, rfl⟩ := hf
    have pn : (P : ℂ[X]) ≠ 0 := fun e =>
      ff (by change factor D * Pmap (P : ℂ[X]) = 0; rw [e, map_zero, mul_zero])
    have bd := (bound pn _).mp P.property; change (P.val.natDegree : ℤ) ≤ d at bd; omega
  · rw [dim, dim]
    have s : (-D).sum (fun _ m => m) = -D.sum (fun _ m => m) := by simp [Finsupp.sum]
    dsimp only [degD, d]; rw [s]; omega


end RatFunc
