/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.ComplexPowerGerm
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap
public import MathlibExt.Geometry.Manifold.Instances.RiemannSphere
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! # Polynomial self-maps of the compactified complex plane -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Function
open Filter Topology Polynomial OnePoint Set
open scoped Polynomial OnePoint Topology
namespace ComplexPlaneDegree

/-- **A complex polynomial extends continuously to the Riemann sphere.**
A nonconstant polynomial fixes infinity in this extension. A constant instead extends
by the same finite constant, including at infinity. Thus continuity does not require
an incorrect properness assumption in degree zero.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public def compactify (P : ℂ[X]) : C(OnePoint ℂ, OnePoint ℂ) :=
  if h : 0 < P.degree then ⟨OnePoint.map P.eval, OnePoint.continuous_map P.continuous (by
    simpa only [coclosedCompact_eq_cocompact] using
      (isProperMap_iff_tendsto_cocompact.mp (P.isProperMap_eval h)).2)⟩
  else .const _ ((P.coeff 0 : ℂ) : OnePoint ℂ)

@[simp] public theorem compactify_coe (P : ℂ[X]) (z : ℂ) : compactify P z = ↑(P.eval z) := by
  unfold compactify; split_ifs with h
  · rfl
  · rw [eq_C_of_degree_le_zero (le_of_not_gt h)]; simp

@[simp] public theorem compactify_const (v : ℂ) (z : OnePoint ℂ) :
    compactify (C v) z = (v : OnePoint ℂ) := by
  simp [compactify, not_lt.mpr (degree_C_le : (C v).degree ≤ 0)]

public theorem compactify_infty (P : ℂ[X]) (h : 0 < P.degree) : compactify P ∞ = ∞ := by
  simp [compactify, h]

/-- **The reciprocal coordinate of a polynomial has a zero of order its degree at infinity.**
In the chart sending infinity to zero, a nonconstant polynomial of degree $d$ equals
$u^d/P^{\mathrm{rev}}(u)$ near zero. The reversed polynomial has nonzero constant term,
so this is the monomial of degree $d$ times a continuous nonvanishing factor.

Source: Derived for the topological degree computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public theorem reciprocal_germ (P : ℂ[X]) (h : 0 < P.degree) :
    ∀ᶠ z in 𝓝 (0 : ℂ), P.reverse.eval z ≠ 0 ∧
      compactify P (invCoe z) = invCoe (z ^ P.natDegree / P.reverse.eval z) := by
  have hP : P ≠ 0 := by rintro rfl; simp at h
  have hn : P.natDegree ≠ 0 := (natDegree_pos_iff_degree_pos.mpr h).ne'
  have nz : P.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hP
  filter_upwards [P.reverse.continuous.continuousAt.eventually_ne nz] with z hz
  refine ⟨hz, ?_⟩; by_cases h0 : z = 0
  · subst z; simp [hn, compactify_infty P h]
  · have := invertibleOfNonzero (inv_ne_zero h0)
    have e := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P
    have eq : P.reverse.eval z * (z⁻¹) ^ P.natDegree = P.eval z⁻¹ := by
      simpa [invOf_eq_inv] using e
    rw [invCoe_of_ne_zero h0, compactify_coe, invCoe_of_ne_zero (div_ne_zero (pow_ne_zero _ h0) hz)]
    congr 1; rw [← eq, inv_pow, inv_div, div_eq_mul_inv]

public theorem finite_germ (P : ℂ[X]) (a w : ℂ) (hne : P ≠ C w) :
    ∃ Q : ℂ[X], Q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, P.eval (z + a) - w = z ^ (P - C w).rootMultiplicity a * Q.eval z := by
  obtain ⟨q, hq, hdiv⟩ := (P - C w).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (sub_ne_zero.mpr hne) a
  refine ⟨q.comp (X + C a), ?_, fun z ↦ ?_⟩
  · simpa [eval_comp] using mt (dvd_iff_isRoot.mpr) hdiv
  · have e := congrArg (Polynomial.eval (z + a)) hq
    simpa [eval_comp] using e

/- The map on punctured pairs obtained by evaluating a function on a disk on which the
marked value is attained only at the center. Continuity is required only on that disk. -/
@[expose] public def diskPairMap {Y : Type} [TopologicalSpace Y] (y : Y) {r : ℝ} (hr : 0 < r)
    (g : C(Metric.ball (0 : ℂ) r, Y)) (hg : ∀ z, z.val ≠ 0 → g z ≠ y) :
    TopPair.ofSubset (X := TopCat.of (Metric.ball (0 : ℂ) r))
        ({⟨0, Metric.mem_ball_self hr⟩}ᶜ : Set (Metric.ball (0 : ℂ) r)) ⟶
      TopPair.ofSubset (X := TopCat.of Y) ({y}ᶜ : Set Y) :=
  TopPair.ofHom (TopCat.ofHom g) (TopCat.subspaceMap (TopCat.ofHom g)
    (fun _ hz ↦ hg _ (fun eq ↦ hz (Subtype.ext eq)))) (by ext; rfl)

private lemma disk_congr {Y : Type} [TopologicalSpace Y] (y : Y) {r : ℝ} (hr : 0 < r)
    {g h : C(Metric.ball (0 : ℂ) r, Y)} (eq : g = h) (hg hh) :
    diskPairMap y hr g hg = diskPairMap y hr h hh := by subst h; rfl

private def linearDisk {r : ℝ} (hr : 0 < r) := diskPairMap (0 : ℂ) hr
  (ContinuousMap.subtypeVal _) (fun _ hz ↦ hz)

private lemma disk_degree {r : ℝ} (hr : 0 < r) (m : ℕ)
    (g v : C(Metric.ball (0 : ℂ) r, ℂ))
    (hv : ∀ z, v z ≠ 0) (hg : ∀ z, g z = z.val ^ m * v z) :
    let hn : ∀ z, z.val ≠ 0 → g z ≠ 0 := fun z hz ↦ hg z ▸ mul_ne_zero (pow_ne_zero _ hz) (hv z)
    let F := relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2
    F.map (diskPairMap 0 hr g hn) = m • F.map (linearDisk hr) := by
  intro hn F
  have : ContractibleSpace (Metric.ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, Metric.mem_ball_self hr⟩
  apply AddCommGrpCat.ext; intro x
  change F.map (diskPairMap 0 hr g hn) x = m • F.map (linearDisk hr) x
  exact power_factor (D := Metric.ball (0 : ℂ) r) ⟨0, Metric.mem_ball_self hr⟩ (linearDisk hr)
    (diskPairMap 0 hr g hn) m v hv (fun z ↦ hg z.val) x

private lemma disk_iso {Y : Type} [TopologicalSpace Y] [T1Space Y] (c : C(ℂ, Y))
    (hc : IsOpenEmbedding c) (y : Y) (cy : c 0 = y) {r : ℝ} (hr : 0 < r) :
    IsIso ((relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2).map
      (diskPairMap y hr (c.comp (ContinuousMap.subtypeVal _)) (fun _ hz ↦
        cy ▸ hc.injective.ne hz))) := by
  subst y
  exact isIso_localSingularHomologyMap_of_isOpenEmbedding _ 2 (TopCat.ofHom
    (c.comp (ContinuousMap.subtypeVal _))) (hc.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
    ⟨0, Metric.mem_ball_self hr⟩ isClosed_singleton

-- The same chart on the target transports both sides. Only its injectivity away from
-- the center matters for this equality, not a choice of fundamental class or orientation.
private lemma chart_degree {Y : Type} [TopologicalSpace Y] {r : ℝ} (hr : 0 < r)
    (y : Y) (c : C(ℂ, Y)) (hc : Injective c) (cy : c 0 = y) (m : ℕ)
    (g v : C(Metric.ball (0 : ℂ) r, ℂ))
    (hv : ∀ z, v z ≠ 0) (hg : ∀ z, g z = z.val ^ m * v z) :
    let hn : ∀ z, z.val ≠ 0 → c (g z) ≠ y := fun z hz ↦ cy ▸ hc.ne (hg z ▸
      mul_ne_zero (pow_ne_zero _ hz) (hv z))
    let F := relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2
    F.map (diskPairMap y hr (c.comp g) hn) =
      m • F.map (diskPairMap y hr (c.comp (ContinuousMap.subtypeVal _))
        (fun _ hz ↦ cy ▸ hc.ne hz)) := by
  intro hn F
  let h : ∀ z, z.val ≠ 0 → g z ≠ 0 := fun z hz ↦ hg z ▸ mul_ne_zero (pow_ne_zero _ hz) (hv z)
  subst y
  let C := puncturedPairMap (TopCat.ofHom c) 0 (fun _ ↦ hc.ne)
  change F.map (diskPairMap 0 hr g h ≫ C) = m • F.map (linearDisk hr ≫ C)
  rw [F.map_comp, F.map_comp, disk_degree hr m g v hv hg, Preadditive.nsmul_comp]

/-- **Local homological degree in complex translation coordinates.**
On every sufficiently small disk about $a$, compare the maps on relative integral second
homology induced by $f$ and by translation taking $a$ to $w$. The latter is an isomorphism
by excision. Degree $m$ means that $f(a)=w$, the punctured disk misses $w$, and the first
map is $m$ times the second. Here we use only nonnegative degrees.

Source: Derived from the local degree at an isolated preimage in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, pp. 135–136, and Exercise 8, p. 155. -/
@[expose] public def HasLocalDegree (f : C(ℂ, ℂ)) (a w : ℂ) (m : ℕ) : Prop :=
    ∃ R > (0 : ℝ), ∀ r, (hr : 0 < r) → r ≤ R →
      let g : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ f (z.val + a), by fun_prop⟩
      let t : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ z.val + w, by fun_prop⟩
      ∃ hi : ∀ z, z.val ≠ 0 → g z ≠ w,
        let F := relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2
        g ⟨0, Metric.mem_ball_self hr⟩ = w ∧
        IsIso (F.map (diskPairMap w hr t (fun z h ↦ by simpa [t] using h))) ∧
        F.map (diskPairMap w hr g hi) = m •
          F.map (diskPairMap w hr t (fun z h ↦ by simpa [t] using h))

/-- **Local degree at a polynomial preimage is its multiplicity in the level polynomial.**
For $P(a)=w$ with $P-w$ nonzero, take sufficiently small complex disks about $a$.
On second integral homology relative to the puncture, $P$ induces exactly the multiplicity
of $a$ in $P-w$ times the translation that takes $a$ to $w$. This compares maps on local
homology in oriented complex coordinates, not just the cardinality of a polynomial fiber.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155, at a root. The arbitrary finite-value formula is derived here. -/
public theorem local_multiplicity (P : ℂ[X]) (a w : ℂ) (ha : P.eval a = w) (hne : P ≠ C w) :
    HasLocalDegree ⟨P.eval, P.continuous⟩ a w ((P - C w).rootMultiplicity a) := by
  unfold HasLocalDegree
  obtain ⟨Q, hQ, read⟩ := finite_germ P a w hne
  obtain ⟨R, hR, good⟩ := Metric.eventually_nhds_iff_ball.mp
    (Q.continuous.continuousAt.eventually_ne hQ)
  refine ⟨R, hR, fun r hr hle ↦ ?_⟩
  intro g t; let m := (P - C w).rootMultiplicity a
  let v : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ Q.eval z.val, by fun_prop⟩
  have hv (z) : v z ≠ 0 := good z.val (Metric.ball_subset_ball hle z.2)
  let u : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ P.eval (z.val + a) - w, by fun_prop⟩
  have hu (z) : u z = z.val ^ m * v z := read z.val
  let c : ℂ ≃ₜ ℂ := Homeomorph.addRight w
  have hi (z : Metric.ball (0 : ℂ) r) (hz : z.val ≠ 0) : g z ≠ w := by
    apply sub_ne_zero.mp; change u z ≠ 0; exact (hu z) ▸ mul_ne_zero (pow_ne_zero _ hz) (hv z)
  refine ⟨hi, ?_⟩; intro F
  refine ⟨by simpa [g] using ha, ?_, ?_⟩
  · exact disk_iso (c : C(ℂ, ℂ)) c.isOpenEmbedding w (zero_add w) hr
  have eq := chart_degree hr w (c : C(ℂ, ℂ)) c.injective (zero_add w) m u v hv hu
  have eg : g = (c : C(ℂ, ℂ)).comp u := by
    ext1 z; exact (sub_add_cancel (P.eval (z.val + a)) w).symm
  exact (congrArg F.map (disk_congr w hr eg _ _)).trans eq

private def atInfty : C(ℂ, OnePoint ℂ) := ⟨invCoe, RiemannSphere.continuous_invCoe⟩
private lemma atInfty_open : IsOpenEmbedding atInfty :=
  RiemannSphere.chartInfty.symm.isOpenEmbedding RiemannSphere.chartInfty_target

private def spherePair (P : ℂ[X]) :
    TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ)) ⟶
      TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ)) :=
  TopPair.ofHom (TopCat.ofHom (compactify P)) (TopCat.subspaceMap (TopCat.ofHom (compactify P))
    (show MapsTo (compactify P) {∞}ᶜ {∞}ᶜ from by
      intro z hz; induction z using OnePoint.rec with
      | infty => exact (hz rfl).elim
      | coe x => rw [compactify_coe]; exact OnePoint.coe_ne_infty _)) (by ext; rfl)

/-- **The local homology degree at infinity equals the degree of a nonconstant polynomial.**
For the polynomial extended to the Riemann sphere, the relative map at its unique preimage
of infinity multiplies second integral local homology by the polynomial's degree. Both
the source and target use the reciprocal complex coordinate, so the comparison uses the
same orientation on both sides.

Source: Derived in the proof of the degree assertion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public theorem infinity_degree (P : ℂ[X]) (h : 0 < P.degree) :
    let f := TopCat.ofHom (compactify P)
    let Q := TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ))
    ∀ M : Q ⟶ Q, TopPair.Hom.fst M = f →
      (relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2).map M = P.natDegree • 𝟙 _ := by
  intro f Q M hM
  obtain ⟨r, hr, read⟩ := Metric.eventually_nhds_iff_ball.mp (reciprocal_germ P h)
  let v : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ (P.reverse.eval z.val)⁻¹,
    (P.reverse.continuous.comp continuous_subtype_val).inv₀ (fun z ↦ (read _ z.2).1)⟩
  let u : C(Metric.ball (0 : ℂ) r, ℂ) := ⟨fun z ↦ z.val ^ P.natDegree * v z, by fun_prop⟩
  let i := atInfty.comp (ContinuousMap.subtypeVal (Metric.ball (0 : ℂ) r))
  let h0 : atInfty 0 = ∞ := invCoe_zero
  have hi (z : Metric.ball (0 : ℂ) r) (hz : z.val ≠ 0) : i z ≠ ∞ :=
    h0 ▸ atInfty_open.injective.ne hz
  let I₀ := diskPairMap ∞ hr i hi
  let F := relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2
  have : IsIso (F.map I₀) := disk_iso atInfty atInfty_open ∞ h0 hr
  apply (cancel_epi (F.map I₀)).mp
  rw [Preadditive.comp_nsmul, Category.comp_id, ← F.map_comp]
  have eq := chart_degree hr ∞ atInfty atInfty_open.injective h0 P.natDegree u v
    (fun z ↦ inv_ne_zero (read _ z.2).1) (fun _ ↦ rfl)
  have hval (z : Metric.ball (0 : ℂ) r) : TopPair.Hom.fst M (i z) = atInfty (u z) := by
    rw [hM]; exact (read z z.2).2.trans (by simp [u, v, atInfty, div_eq_mul_inv])
  have aux : ∀ hg, I₀ ≫ M = diskPairMap ∞ hr (atInfty.comp u) hg := by
    intro hg; ext z
    · apply Subtype.ext
      exact (ConcreteCategory.congr_hom M.w (TopPair.Hom.snd I₀ z)).trans (hval z.val)
    · exact hval z
  exact (congrArg F.map (aux _)).trans eq

private lemma quotient_mono :
    Mono (singularHomologyPairQuotientMap _ (AddCommGrpCat.of ℤ)
      (TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ))) 2) := by
  let Q := TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ))
  let S := (singularPairShortComplexFunctor _ (AddCommGrpCat.of ℤ)).obj Q
  have : ContractibleSpace Q.snd := (OnePoint.finitePartHomeomorph (X := ℂ)).symm.contractibleSpace
  have hz : IsZero (S.X₁.homology 2) :=
    isZero_singularHomology_of_contractible _ (AddCommGrpCat.of ℤ) 2 (by decide) Q.snd
  exact ((singularPairShortComplex_shortExact _ _ Q).homology_exact₂ 2).mono_g (hz.eq_zero_of_src _)

/-- **A complex polynomial acts on the top homology of the Riemann sphere by its degree.**
For any complex polynomial, applying the continuous extension to a singular two-cycle
multiplies its class by the polynomial degree. This is an equality of the actual induced
endomorphism with a scalar multiple of the identity; it is independent of which of the
two generators identifies the top integral homology with $\mathbb Z$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public theorem global_degree (P : ℂ[X]) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 2).obj (AddCommGrpCat.of ℤ)).map
      (TopCat.ofHom (compactify P)) = P.natDegree • 𝟙 _ := by
  by_cases h : 0 < P.degree
  · let M := spherePair P
    have eq := infinity_degree P h M rfl
    let j := singularHomologyPairQuotientMap _ (AddCommGrpCat.of ℤ)
      (TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) ({∞}ᶜ : Set (OnePoint ℂ))) 2
    have : Mono j := quotient_mono
    apply (cancel_mono j).mp
    have sq := singularHomologyPairQuotientMap_naturality _ (AddCommGrpCat.of ℤ) 2 M
    rw [eq, Preadditive.comp_nsmul, Category.comp_id] at sq
    exact sq.symm.trans ((congrArg (P.natDegree • ·) (Category.id_comp j).symm).trans
      (Preadditive.nsmul_comp _ _ _).symm)
  · let H := (singularHomologyFunctor AddCommGrpCat.{0} 2).obj (AddCommGrpCat.of ℤ)
    let a := TopCat.ofHom (ContinuousMap.const (OnePoint ℂ) PUnit.unit)
    let b := TopCat.ofHom (ContinuousMap.const PUnit ((P.coeff 0 : ℂ) : OnePoint ℂ))
    have eq : TopCat.ofHom (compactify P) = a ≫ b := by ext x; simp [compactify, h, a, b]
    change H.map _ = _; rw [eq, H.map_comp]
    have hz : IsZero (H.obj (TopCat.of PUnit)) :=
      isZero_singularHomology_of_contractible _ (AddCommGrpCat.of ℤ) 2 (by decide) PUnit
    have nd : P.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_not_gt h)
    rw [hz.eq_zero_of_tgt (H.map a), Limits.zero_comp, nd, zero_smul]

private def stereographic : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by
    simp [Complex.finrank_real_complex])).trans
    Homeomorph.ulift.symm

public def sphereMap (P : ℂ[X]) : TopCat.sphere.{0} 2 ⟶ TopCat.sphere.{0} 2 :=
  (TopCat.isoOfHomeo stereographic).inv ≫ TopCat.ofHom (compactify P) ≫
    (TopCat.isoOfHomeo stereographic).hom

/-- **The oriented degree of a complex polynomial on the standard two-sphere.**
In stereographic coordinates polynomial evaluation induces the scalar $\deg P$ on the
integral degree object of the standard sphere. The zero polynomial has its constant-map
degree zero here. Conjugating by a homeomorphism does not change the scalar.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public theorem sphere_degree (P : ℂ[X]) :
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 2 (sphereMap P) = P.natDegree • 𝟙 _ := by
  let Z := AddCommGrpCat.of ℤ
  let H := (singularHomologyFunctor AddCommGrpCat.{0} 2).obj Z
  let R := reducedSingularHomologyFunctor AddCommGrpCat.{0} Z 2
  let e : TopCat.of (OnePoint ℂ) ≅ TopCat.sphere.{0} 2 := TopCat.isoOfHomeo stereographic
  have ordinary : H.map (sphereMap P) = P.natDegree • 𝟙 _ := by
    change H.map (e.inv ≫ _ ≫ e.hom) = _
    rw [H.map_comp, H.map_comp, global_degree, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, ← H.map_comp, e.inv_hom_id, H.map_id]
  let j := (reducedSingularHomologyFunctorIso _ Z 2 (by decide)).hom.app (TopCat.sphere.{0} 2)
  have : IsIso j :=
    inferInstanceAs (IsIso ((reducedSingularHomologyFunctorIso _ Z 2 (by decide)).hom.app _))
  have rmap : R.map (sphereMap P) = P.natDegree • 𝟙 _ := by
    apply (cancel_mono j).mp
    have sq := (reducedSingularHomologyFunctorIso _ Z 2 (by decide)).hom.naturality (sphereMap P)
    change R.map (sphereMap P) ≫ j = j ≫ H.map (sphereMap P) at sq
    rw [ordinary, Preadditive.comp_nsmul, Category.comp_id] at sq
    exact sq.trans ((congrArg (P.natDegree • ·) (Category.id_comp j).symm).trans
      (Preadditive.nsmul_comp _ _ _).symm)
  let o := reducedSphereHomologyIso Z 2
  change o.inv ≫ R.map (sphereMap P) ≫ o.hom = _
  rw [rmap, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, o.inv_hom_id]

end ComplexPlaneDegree
end
