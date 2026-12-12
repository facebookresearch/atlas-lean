/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The horosphere embedding and the real projective null quadric -/

@[expose] public section

noncomputable section

namespace ConformalGeometry

open Projectivization Filter Topology
open scoped LinearAlgebra.Projectivization OnePoint

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev V (n : ℕ) := E n × ℝ × ℝ
private abbrev F {n : ℕ} (x : E n) : V n := (x, 1, ‖x‖ ^ 2 / 2)
private abbrev I (n : ℕ) : V n := (0, 0, 1)
private abbrev B {n : ℕ} (u v : V n) := inner ℝ u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1
private abbrev quad {n : ℕ} : Set (ℙ ℝ (V n)) := {p | B p.rep p.rep = 0}

private lemma form_smul {n : ℕ} (t : ℝ) (u : V n) : B (t • u) (t • u) = t ^ 2 * B u u := by
  simp [B, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

private lemma mem_quad {n : ℕ} (u : V n) (hu : u ≠ 0) : mk ℝ u hu ∈ quad ↔ B u u = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep (K := ℝ) u hu
  change B (mk ℝ u hu).rep (mk ℝ u hu).rep = 0 ↔ _
  rw [← ha]; change B ((a : ℝ) • u) ((a : ℝ) • u) = 0 ↔ _
  rw [form_smul]; simp

private lemma f_ne {n : ℕ} (x : E n) : F x ≠ 0 := by
  intro h; have := congrArg (fun u : V n => u.2.1) h; norm_num at this

private lemma i_ne (n : ℕ) : I n ≠ 0 := by
  intro h; have := congrArg (fun u : V n => u.2.2) h; norm_num at this

private lemma f_null {n : ℕ} (x : E n) : B (F x) (F x) = 0 := by
  simp [B]; ring

private def extend {n : ℕ} (x : OnePoint (E n)) : quad (n := n) :=
  x.elim ⟨mk ℝ (I n) (i_ne n), (mem_quad ..).mpr (by simp [B])⟩
    fun y => ⟨mk ℝ (F y) (f_ne y), (mem_quad ..).mpr (f_null y)⟩

private lemma eq_of_class {n : ℕ} {x y : E n} (h : mk ℝ (F x) (f_ne x) = mk ℝ (F y) (f_ne y)) :
    x = y := by
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ ..).mp h
  have ht1 := congrArg (fun u : V n => u.2.1) ht
  have ht2 := congrArg (fun u : V n => u.1) ht
  simp [F] at ht1 ht2
  simpa [ht1] using ht2.symm

private lemma inf_ne_class {n : ℕ} (x : E n) : mk ℝ (F x) (f_ne x) ≠ mk ℝ (I n) (i_ne n) := by
  intro h
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ ..).mp h
  have := congrArg (fun u : V n => u.2.1) ht
  simp [I] at this

private lemma extend_bijective {n : ℕ} : Function.Bijective (@extend n) := by
  constructor
  · intro x y he
    cases x using OnePoint.rec <;> cases y using OnePoint.rec
    · rfl
    · exact False.elim ((inf_ne_class _) (congrArg Subtype.val he).symm)
    · exact False.elim ((inf_ne_class _) (congrArg Subtype.val he))
    · exact congrArg OnePoint.some (eq_of_class (congrArg Subtype.val he))
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with | h v hv =>
      rcases v with ⟨x, a, b⟩
      have hq := (mem_quad _ hv).mp hp
      simp only [B, real_inner_self_eq_norm_sq] at hq
      by_cases ha : a = 0
      · subst a
        have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
        subst x
        refine ⟨∞, Subtype.ext ?_⟩
        change mk ℝ (I n) _ = mk ℝ (0, 0, b) _
        symm; apply (mk_eq_mk_iff' ℝ ..).mpr; exact ⟨b, by simp [I]⟩
      · refine ⟨↑(a⁻¹ • x), Subtype.ext ?_⟩
        change mk ℝ (F (a⁻¹ • x)) _ = mk ℝ (x, a, b) _
        symm; apply (mk_eq_mk_iff' ℝ ..).mpr; refine ⟨a, ?_⟩
        apply Prod.ext
        · change a • (a⁻¹ • x) = x; simp [ha]
        · apply Prod.ext
          · change a * 1 = a; ring
          · change a * (‖a⁻¹ • x‖ ^ 2 / 2) = b
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]; field_simp; nlinarith

-- On the null cone the sum of the two Witt coefficients never vanishes. Division by this
-- sum selects a unique representative continuously, so the projective quadric is Hausdorff.
private abbrev weight {n : ℕ} (v : V n) := v.2.1 + v.2.2
private def normalize {n : ℕ} (v : V n) := (weight v)⁻¹ • v

private lemma weight_ne {n : ℕ} {v : V n} (hv : v ≠ 0) (hq : B v v = 0) : weight v ≠ 0 := by
  rcases v with ⟨x, a, b⟩; simp only [B, real_inner_self_eq_norm_sq] at hq
  change a + b ≠ 0; intro h
  have ha : a = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg a, congrArg (· * a) h]
  have hb : b = 0 := by linarith
  have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  exact hv (by simp [ha, hb, hx])

private lemma normalize_smul {n : ℕ} (v : V n) {t : ℝ} (ht : t ≠ 0) :
    normalize (t • v) = normalize v := by
  have h : weight (t • v) = t * weight v := by simp [weight, mul_add]
  rw [normalize, h, mul_inv_rev, smul_smul]; simp [normalize, ht]

private def chart {n : ℕ} : ℙ ℝ (V n) → V n :=
  Projectivization.lift (fun v => normalize v.1) fun a b t he => by
    rw [he]; exact normalize_smul _ (fun h => a.2 (by simpa [h] using he))

private lemma quad_t2 {n : ℕ} : T2Space (quad (n := n)) := by
  apply T2Space.of_injective_continuous (f := fun p : quad (n := n) => chart p.1)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    induction p using Projectivization.ind with | h v hv =>
      induction q using Projectivization.ind with | h w hw =>
        change normalize v = normalize w at he
        apply Subtype.ext; apply (mk_eq_mk_iff' ℝ ..).mpr
        have h := congrArg (weight v • ·) he
        have hn := weight_ne hv ((mem_quad v hv).mp hp)
        refine ⟨weight v * (weight w)⁻¹, ?_⟩
        simpa only [normalize, smul_smul, mul_inv_cancel₀ hn, one_smul] using h.symm
  · let q := (Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := V n)).restrictPreimage quad
    apply q.isQuotientMap.continuous_iff.mpr
    change Continuous fun v : (mk' ℝ) ⁻¹' quad (n := n) => normalize v.val.val
    let src := (mk' ℝ) ⁻¹' quad (n := n)
    have hu : Continuous (fun v : src => v.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hw : Continuous (fun v : src => weight v.val.val) := hu.snd.fst.add hu.snd.snd
    exact (hw.inv₀ fun v => weight_ne v.val.property ((mem_quad ..).mp v.property)).smul hu

-- Multiplying by 2/‖x‖² gives representatives converging to the infinity vector.
private lemma extend_continuous {n : ℕ} : Continuous (@extend n) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  constructor
  · have hnorm : Tendsto (fun x : E n => ‖x‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
    let t := fun x : E n => 2 / ‖x‖ ^ 2
    have ht : Tendsto t (cocompact _) (𝓝 0) :=
      ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hnorm).const_div_atTop 2
    have he : ∀ᶠ x : E n in cocompact _, 0 < ‖x‖ := hnorm.eventually_gt_atTop 0
    have hx : Tendsto (fun x : E n => t x • x) (cocompact _) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply (hnorm.const_div_atTop 2).congr'
      filter_upwards [he] with x h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < t x by dsimp [t]; positivity)]
      dsimp [t]; field_simp
    let R := fun x : E n => (t x • x, t x, (1 : ℝ))
    have hR : Tendsto R (cocompact _) (𝓝 (I n)) :=
      hx.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds)
    have hne (x : E n) : R x ≠ 0 := by
      intro h; have := congrArg (fun u : V n => u.2.2) h; norm_num [R] at this
    apply tendsto_subtype_rng.mpr
    have hmk := Projectivization.continuous_mk' (K := ℝ) (V := V n) |>.continuousAt
      (x := ⟨I n, i_ne n⟩) |>.tendsto
    have ht' := hmk.comp (tendsto_subtype_rng.mpr hR :
      Tendsto (fun x => (⟨R x, hne x⟩ : {u : V n // u ≠ 0})) _ _)
    apply ht'.congr'
    filter_upwards [he] with x h
    apply (mk_eq_mk_iff' ℝ ..).mpr
    refine ⟨t x, ?_⟩; apply Prod.ext
    · rfl
    apply Prod.ext
    · change t x * 1 = t x; ring
    · change t x * (‖x‖ ^ 2 / 2) = 1; dsimp [t]; field_simp
  · apply Continuous.subtype_mk
    apply Projectivization.continuous_mk
    exact continuous_id.prodMk (continuous_const.prodMk ((continuous_norm.pow 2).div_const 2))

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev V3 := Space3 × ℝ × ℝ
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
open Matrix

-- Pauli matrices on the two copies of ℂ², with off-diagonal Witt generators.
private def gamma (v : V3) : M4 :=
  let x : ℂ := v.1 0
  let y : ℂ := v.1 1
  let z : ℂ := v.1 2
  let a : ℂ := v.2.1
  let b : ℂ := -2 * v.2.2
  !![z, x - y * Complex.I, a, 0; x + y * Complex.I, -z, 0, a;
     b, 0, -z, -x + y * Complex.I; 0, b, -x - y * Complex.I, z]

private def gammaL : V3 →ₗ[ℝ] M4 where
  toFun := gamma
  map_add' x y := by
    ext i j : 2; fin_cases i <;> fin_cases j <;> simp [gamma] <;> ring
  map_smul' t x := by
    ext i j : 2; fin_cases i <;> fin_cases j <;> simp [gamma, Algebra.smul_def] <;> ring

private lemma gamma_sq (v : V3) : gamma v * gamma v =
    algebraMap ℝ M4 (‖v.1‖ ^ 2 - 2 * v.2.1 * v.2.2) := by
  rw [Matrix.algebraMap_eq_diagonal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ext i j : 2; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four, pow_two] <;> ring

set_option maxHeartbeats 800000 in
-- Verifying that the five generators produce every complex matrix unit requires checking
-- their entries in both the row and the column basis.
private lemma spin_matrix_model (Q : QuadraticForm ℝ V3)
    (hq : ∀ v, Q v = ‖v.1‖ ^ 2 - 2 * v.2.1 * v.2.2) : Nonempty (CliffordAlgebra Q ≃ₐ[ℝ] M4) := by
  classical
  let f := CliffordAlgebra.lift Q ⟨gammaL, fun v => hq v ▸ gamma_sq v⟩
  let S := f.range
  have hg (v : V3) : gamma v ∈ S := ⟨CliffordAlgebra.ι Q v, CliffordAlgebra.lift_ι_apply ..⟩
  let up := gamma ((0 : Space3), 1, 0)
  let dn := gamma ((0 : Space3), 0, -1 / 2)
  let X := gamma (EuclideanSpace.single 0 1, 0, 0)
  let Y := gamma (EuclideanSpace.single 1 1, 0, 0)
  let Z := gamma (EuclideanSpace.single 2 1, 0, 0)
  have hu : up ∈ S := hg _
  have hd : dn ∈ S := hg _
  have hx : X ∈ S := hg _
  have hy : Y ∈ S := hg _
  have hz : Z ∈ S := hg _
  let p : M4 := Matrix.single 0 0 1
  have hp : p ∈ S := by
    have he := S.mul_mem hu hd
    convert S.smul_mem (S.add_mem he (S.mul_mem he hz)) (1 / 2 : ℝ) using 1
    ext i j : 2; fin_cases i <;> fin_cases j <;>
      norm_num [p, up, dn, Z, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single,
        EuclideanSpace.single, PiLp.single_apply, Algebra.smul_def]
  have hI : (Complex.I • p) ∈ S := by
    convert S.mul_mem (S.mul_mem (S.mul_mem hp hx) hy) hp using 1
    ext i j : 2; fin_cases i <;> fin_cases j <;>
      norm_num [p, X, Y, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single,
        EuclideanSpace.single, PiLp.single_apply]
  have hcorner (c : ℂ) : c • p ∈ S := by
    convert S.add_mem (S.smul_mem hp c.re) (S.smul_mem hI c.im) using 1
    ext i j : 2
    change c * p i j = (c.re : ℂ) * p i j + (c.im : ℂ) * (Complex.I * p i j)
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]
  let L : Fin 4 → M4 := ![1, X, dn, dn * X]
  let R : Fin 4 → M4 := ![1, X, up, X * up]
  have hl (i : Fin 4) : L i ∈ S := by
    fin_cases i <;> first | exact S.one_mem | exact hx | exact hd | exact S.mul_mem hd hx
  have hr (i : Fin 4) : R i ∈ S := by
    fin_cases i <;> first | exact S.one_mem | exact hx | exact hu | exact S.mul_mem hx hu
  have hsingle (i j : Fin 4) (c : ℂ) : Matrix.single i j c ∈ S := by
    suffices hab : L i * p * R j = Matrix.single i j 1 by
      have he := S.mul_mem (S.mul_mem (hl i) (hcorner c)) (hr j)
      simpa only [Matrix.mul_smul, Matrix.smul_mul, hab, Matrix.smul_single, smul_eq_mul,
        mul_one] using he
    have hL (k : Fin 4) : L i k 0 = if k = i then 1 else 0 := by
      fin_cases i <;> fin_cases k <;>
        norm_num [L, X, dn, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
          EuclideanSpace.single, PiLp.single_apply]
    have hR (k : Fin 4) : R j 0 k = if k = j then 1 else 0 := by
      fin_cases j <;> fin_cases k <;>
        norm_num [R, X, up, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
          EuclideanSpace.single, PiLp.single_apply]
    ext l k : 2
    have hep (r : Fin 4) : (L i * p) l r = if r = 0 then L i l 0 else 0 := by
      by_cases h : r = 0
      · subst r; exact (Matrix.mul_single_apply_same ..).trans (by simp)
      · simp only [h, ite_false]
        exact Matrix.mul_single_apply_of_ne 1 0 0 l r h (L i)
    simp only [Matrix.mul_apply, hep, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hL, hR]
    by_cases hl : l = i <;> by_cases hk : k = j <;> simp [Matrix.single, hl, hk] <;> grind
  have hsur : Function.Surjective f := by
    intro A; change A ∈ S
    rw [Matrix.matrix_eq_sum_single A]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => hsingle _ _ _
  let b := (Module.finBasis ℝ V3).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
  let : FiniteDimensional ℝ (CliffordAlgebra Q) := Module.Finite.of_basis b
  have hdim : Module.finrank ℝ (CliffordAlgebra Q) = Module.finrank ℝ M4 := by
    rw [Module.finrank_eq_card_basis b]; simp [V3, Space3, M4, Module.finrank_matrix]
  exact ⟨AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hdim).mpr hsur, hsur⟩⟩

private def lorentzForm (n : ℕ) : QuadraticForm ℝ (V n) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (@B n)
    (by intro u v w; simp [B, inner_add_left]; ring)
    (by intro t v w; simp [B, real_inner_smul_left]; ring)
    (by intro u v w; simp [B, inner_add_right]; ring)
    (by intro t v w; simp [B, real_inner_smul_right]; ring))

/-- **The horosphere model of Euclidean space.** Let $n$ be a natural number ($n=0$ included),
let $W=\mathbb R^n\times\mathbb R\times\mathbb R$, whose elements $(x,a,b)$ have
$x\in\mathbb R^n$ and $a,b\in\mathbb R$, and give $W$ the symmetric bilinear form
$(x,a,b)\cdot(y,c,d)=\langle x,y\rangle-ad-bc$ of signature $(n+1,1)$, where
$\langle x,y\rangle$ is the Euclidean inner product. Put $n_0=(0,1,0)$, $n_\infty=(0,0,1)$,
$e_+=(0,-1,\tfrac12)$ and $e_-=(0,1,\tfrac12)$. Then $e_+\cdot e_+=1$, $e_-\cdot e_-=-1$,
$e_+\cdot e_-=0$, $n_0=\tfrac12(e_--e_+)$, $n_\infty=e_-+e_+$,
$n_0\cdot n_0=n_\infty\cdot n_\infty=0$ and $n_0\cdot n_\infty=-1$.

For $x\in\mathbb R^n$ let $F(x)=(x,1,\|x\|^2/2)$. Then $F$ is a bijection from $\mathbb R^n$
onto $\{v\in W : v\cdot v=0,\ v\cdot n_\infty=-1\}$, and $F(x)\cdot F(y)=-\tfrac12\|x-y\|^2$
for all $x,y\in\mathbb R^n$.

Let $\mathbb P(W)$ be the real projective space of lines in $W$ with the quotient topology,
write $[v]$ for the line of a nonzero $v\in W$, and let
$N=\{[v]\in\mathbb P(W) : v\cdot v=0\}$, the projective null quadric, with the subspace
topology. There is a homeomorphism $\Phi$ from the one-point compactification
$\mathbb R^n\cup\{\infty\}$ onto $N$ with $\Phi(x)=[F(x)]$ for $x\in\mathbb R^n$ and
$\Phi(\infty)=[n_\infty]$, and $N$ is homeomorphic to the unit sphere
$S^n=\{z\in\mathbb R^{n+1} : \|z\|=1\}$.

Let $q(v)=v\cdot v$ and let $\mathrm{Cl}(q)$ be the real Clifford algebra of $q$, with
canonical linear map $\iota:W\to\mathrm{Cl}(q)$ satisfying $\iota(v)^2=q(v)$. Then
$\iota(F(x))^2=0$ for every $x\in\mathbb R^n$, and if $n=3$ there is an isomorphism of real
algebras $\mathrm{Cl}(q)\cong M_4(\mathbb C)$, the algebra of complex $4\times4$ matrices.

Source: H. Li, D. Hestenes and A. Rockwood, *Generalized Homogeneous Coordinates for
Computational Geometry*, §2.2, (2.1)–(2.3), and §2.3, (2.25)–(2.28), Theorem 1 and (2.33),
authors’ copy pp. 3, 7, 9 (https://davidhestenes.net/geocalc/pdf/CompGeom-ch2.pdf) (states the
bases, the slice, the map $F$ with its bijectivity, the point at infinity and the distance
formula); the source does not state the two homeomorphisms or the isomorphism for $n=3$, which
are derived here, the homeomorphism of $N$ with $S^n$ from Mathlib's homeomorphism between the
one-point compactification of $\mathbb R^n$ and $S^n$. -/
theorem horosphere_null_cone_embedding (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let W := E × ℝ × ℝ
    let dot := fun u v : W => inner ℝ u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1
    let o : W := (0, 1, 0)
    let i : W := (0, 0, 1)
    let f := fun x : E => (x, (1 : ℝ), ‖x‖ ^ 2 / 2)
    let N := {p : ℙ ℝ W | dot p.rep p.rep = 0}
    let plus : W := (0, -1, 1 / 2)
    let minus : W := (0, 1, 1 / 2)
    dot plus plus = 1 ∧ dot minus minus = -1 ∧ dot plus minus = 0 ∧
    o = (1 / 2 : ℝ) • (minus - plus) ∧ i = minus + plus ∧
    dot o o = 0 ∧ dot i i = 0 ∧ dot o i = -1 ∧
    Set.BijOn f Set.univ {v | dot v v = 0 ∧ dot v i = -1} ∧
    (∀ x y, dot (f x) (f y) = -‖x - y‖ ^ 2 / 2) ∧
    (∃ e : OnePoint E ≃ₜ N, (∀ x : E, (e x).val = mk ℝ (f x) (by
      intro h; have := congrArg (fun u : W => u.2.1) h; norm_num at this)) ∧
      (e ∞).val = mk ℝ i (by
        intro h; have := congrArg (fun u : W => u.2.2) h; norm_num at this)) ∧
    Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
    ∃ Q : QuadraticForm ℝ W, (∀ v, Q v = dot v v) ∧
      (∀ x, CliffordAlgebra.ι Q (f x) ^ 2 = 0) ∧
      (n = 3 → Nonempty (CliffordAlgebra Q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)) := by
  dsimp only
  have hh : Set.BijOn (@F n) Set.univ {v | B v v = 0 ∧ B v (I n) = -1} := by
    refine ⟨fun x _ => ⟨f_null x, by simp [B]⟩, ?_, ?_⟩
    · intro x _ y _ h; exact congrArg Prod.fst h
    · rintro ⟨x, a, b⟩ ⟨hq, ha⟩
      simp [B] at hq ha
      refine ⟨x, Set.mem_univ x, ?_⟩
      change (x, 1, ‖x‖ ^ 2 / 2) = (x, a, b)
      congr 1; apply Prod.ext <;> dsimp <;> nlinarith
  let := quad_t2 (n := n)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ extend_bijective)
    (extend_continuous (n := n))
  refine ⟨by norm_num, by norm_num, by norm_num, by ext <;> norm_num, by ext <;> norm_num,
    by simp, by simp, by simp, hh, ?_, ⟨e, fun _ => rfl, rfl⟩, ?_,
    lorentzForm n, fun _ => rfl, ?_, ?_⟩
  · intro x y; simp only [one_mul, mul_one, norm_sub_sq_real]; ring
  · exact ⟨e.symm.trans (onePointEquivSphereOfFinrankEq (by simp))⟩
  · intro x; rw [sq, CliffordAlgebra.ι_sq_scalar, show lorentzForm n (F x) = 0 from f_null x,
      map_zero]
  · rintro rfl; apply spin_matrix_model
    intro v; change B v v = _; simp [B]; ring

end ConformalGeometry
