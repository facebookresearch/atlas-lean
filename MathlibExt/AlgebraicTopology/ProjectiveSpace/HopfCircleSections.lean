/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ProjectiveSpace.HopfCircle
public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import Mathlib.Topology.Covering.Basic
import MathlibExt.Topology.HomotopyGroups
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Contractible

/-!
# The finite complex projective circle bundle and its sections

The scalar relating two unit representatives is continuous on the fiber product. A global
section would therefore give a retraction from the sphere onto a circle orbit. A simply
connected sphere cannot admit such a retraction.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author’s online edition, §4.2, Examples 4.44–4.45, printed pp. 377–378.
-/

public noncomputable section

open Set Metric Function Topology CategoryTheory
open scoped LinearAlgebra.Projectivization

namespace Projectivization.HopfCircle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "S" => sphere (0 : V) 1
local notation "π" => CellAttachment.attaching V

abbrev SameLine (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  {z : sphere (0 : V) 1 × sphere (0 : V) 1 // CellAttachment.attaching V z.1 =
    CellAttachment.attaching V z.2}

private def scalar (z : SameLine V) : Circle := ((attaching_eq_iff ..).mp z.2).exists.choose
private theorem scalar_spec (z : SameLine V) : rotate (scalar z) z.val.1 = z.val.2 :=
  ((attaching_eq_iff ..).mp z.2).exists.choose_spec

private theorem scalar_ratio (f : V →L[ℂ] ℂ) (z : SameLine V) (hf : f z.val.1.val ≠ 0) :
    (scalar z : ℂ) = f z.val.2.val / f z.val.1.val := by
  apply (eq_div_iff hf).mpr
  exact (f.map_smul (scalar z : ℂ) z.val.1.val).symm.trans
    (congrArg (fun u : S => f u.val) (scalar_spec z))

/-- **The circle scalar relating two unit representatives varies continuously.**
On pairs of unit vectors representing the same projective point, division gives the
unique unit complex number whose action takes the first vector to the second. It is
continuous on the space of such pairs, without choosing global representatives of lines.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for the finite projective circle
bundle. Continuity of division on the fiber product in any complex normed space is derived here. -/
def division : C(SameLine V, Circle) where
  toFun := scalar
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr; intro z
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (ne_zero_of_mem_unit_sphere z.val.1)
    let l : C(SameLine V, ℂ) := ⟨fun w => f w.val.1.val,
      f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val.fst)⟩
    let r : C(SameLine V, ℂ) := ⟨fun w => f w.val.2.val,
      f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val.snd)⟩
    apply (Topology.IsInducing.subtypeVal (t := sphere (0 : ℂ) 1)).continuousAt_iff.mpr
    apply (r.continuous.continuousAt.div l.continuous.continuousAt hf).congr_of_eventuallyEq
    filter_upwards [(isOpen_ne_fun l.continuous continuous_const).mem_nhds hf] with w hw
    exact scalar_ratio f w hw

theorem division_spec (z : SameLine V) : rotate (division z) z.val.1 = z.val.2 := scalar_spec _

/-- **The fiber product of the projective unit sphere with itself is the sphere times the circle.**
Sending a pair to its first vector and its dividing scalar is a homeomorphism. Its
inverse retains the first vector and rotates it by the circle coordinate to give the second.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377. This global form of the free circle
action on fibers, in arbitrary complex normed dimension, is derived here. -/
def fiberProduct : SameLine V ≃ₜ S × Circle where
  toFun z := (z.val.1, division z)
  invFun z := ⟨(z.1, rotate z.2 z.1), (attaching_rotate ..).symm⟩
  left_inv z := Subtype.ext (Prod.ext (by rfl) (division_spec z))
  right_inv z := Prod.ext (by rfl)
    (((attaching_eq_iff ..).mp (attaching_rotate z.2 z.1).symm).unique (division_spec _) rfl)
  continuous_toFun := continuous_subtype_val.fst.prodMk division.continuous
  continuous_invFun := (continuous_fst.prodMk ((continuous_snd.subtype_val.smul
    continuous_fst.subtype_val).subtype_mk _)).subtype_mk _

@[simp] lemma fiberProduct_fst (z : SameLine V) : (fiberProduct z).1 = z.val.1 := by rfl

@[simp] lemma fiberProduct_snd (z : SameLine V) : (fiberProduct z).2 = division z := by rfl

private lemma no_circle_retract {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    (i : C(Circle, T)) (r : C(T, Circle)) (hi : r.comp i = ContinuousMap.id _) : False := by
  let F := FundamentalGroupoid.map i
  have fac : F ⋙ FundamentalGroupoid.map r = 𝟭 _ := by
    rw [← FundamentalGroupoid.map_comp, hi, FundamentalGroupoid.map_id]
  have : F.Faithful := Functor.Faithful.of_comp_eq fac
  let x := FundamentalGroupoid.mk (1 : Circle)
  have h : Subsingleton (FundamentalGroup Circle 1) :=
    ⟨fun a b => by
      ext : 1
      apply F.map_injective (X := x) (Y := x)
      exact Subsingleton.elim (α := Path.Homotopic.Quotient (i 1) (i 1)) _ _⟩
  obtain ⟨e⟩ := MathlibExt.Topology.HomotopyGroupsWanted.Topology.pi1_circle_mulEquiv_int
  have ss := (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans e).surjective.subsingleton
  exact (by decide : (0 : ℤ) ≠ 1) (ss.elim (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1))

/-- **A simply connected total sphere rules out a global projective phase choice.**
A continuous section of the projection to complex lines would retract the unit sphere
onto a circle orbit. If the sphere is simply connected there can be no such section.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.44–4.45, pp. 377–378, for the projective
circle bundle. The obstruction by a circle retract is derived here. -/
theorem no_section [SimplyConnectedSpace S] : ¬ ∃ s : C(ℙ ℂ V, S), RightInverse s π := by
  rintro ⟨s, hs⟩
  let q := π (Classical.arbitrary S)
  let i : C(Circle, S) := ⟨fun a => rotate a (s q), (continuous_subtype_val.smul
    (continuous_const : Continuous fun _ : Circle => (s q).val)).subtype_mk _⟩
  let d : C(S, SameLine V) := ⟨fun u => ⟨(s (π u), u), hs _⟩,
    ((s.continuous.comp (CellAttachment.attaching V).continuous).prodMk continuous_id).subtype_mk _⟩
  apply no_circle_retract i (division.comp d); apply ContinuousMap.ext; intro a
  have h : π (i a) = q := (attaching_rotate a (s q)).trans (hs q)
  have z := (d (i a)).property
  apply ((attaching_eq_iff ..).mp z).unique (division_spec (d (i a)))
  change rotate a (s (π (i a))) = i a; rw [h]; rfl

/-- **A nonempty complex projective unit-sphere bundle is not a covering space.**
Whenever the total sphere is nonempty, a circle orbit is a nonconstant continuous
family inside a single fiber. Thus the projection does not have discrete covering fibers,
even over complex projective dimension zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.42 and 4.44, p. 377. The non-covering criterion
for any nonempty complex normed unit sphere is derived here. -/
theorem not_isCoveringMap (u : S) : ¬ IsCoveringMap π := by
  intro cov
  let orb : C(Circle, S) := ⟨fun a => rotate a u,
    continuous_rotate.comp (continuous_id.prodMk continuous_const)⟩
  have eq := cov.const_of_comp orb.continuous
    (fun a b => (attaching_rotate a u).trans (attaching_rotate b u).symm) (-1) 1
  exact Circle.neg_ne_self 1 (((attaching_eq_iff u (orb 1)).mp (attaching_rotate 1 u).symm).unique
    eq rfl)

local notation "E" n => EuclideanSpace ℂ (Fin (n + 1))

private abbrev pairVec (a : Circle) : E 1 := WithLp.toLp 2 ![(1 : ℂ), (a : ℂ)]

private lemma pair_ne (a : Circle) : pairVec a ≠ 0 := by
  intro h; exact one_ne_zero (congrArg (fun v : E 1 => v 0) h : (1 : ℂ) = 0)

/- The overlap equator with orientation $a↦[1:a]$. -/
def equator : C(Circle, ℙ ℂ (E 1)) :=
  ⟨fun a => mk ℂ (pairVec a) (pair_ne a), continuous_mk (by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_subtype_val) _⟩

private lemma equator_mem (a : Circle) (i : Fin 2) :
    equator a ∈ affineOpen (EuclideanSpace.proj i) := by
  change mk ℂ (pairVec a) (pair_ne a) ∈ affineOpen (EuclideanSpace.proj i)
  apply (mk_mem_affineOpen (EuclideanSpace.proj (𝕜 := ℂ) i) (pairVec a) (pair_ne a)).mpr
  fin_cases i
  · exact one_ne_zero
  · exact a.coe_ne_zero

/-- **The projective-line change of phase winds once around the equator.**
On the parametrized overlap circle $a↦[1:a]$, the change from the zeroth chart to the
first multiplies a fiber coordinate by $a$; in the reverse direction it multiplies by
its inverse. In particular the transition function in the stated direction is the
identity circle map, not complex conjugation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.44–4.45, pp. 377–378. The oriented transition
on the specified projective-line equator is derived here from the phase coordinates. -/
theorem equator_transition (a b : Circle) : let f := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0
    let g := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1
    (trivialization f).coordChange (trivialization g) (equator a) b = a * b ∧
    (trivialization g).coordChange (trivialization f) (equator a) b = a⁻¹ * b := by
  intro f g
  have hf := equator_mem a 0; have hg := equator_mem a 1
  have ratio₁ : ratio f g (equator a) = (a : ℂ) := by
    rw [show equator a = mk ℂ (pairVec a) (pair_ne a) from rfl, ratio_mk]
    exact div_one _
  have ratio₀ : ratio g f (equator a) = ((a : ℂ)⁻¹) := by
    rw [show equator a = mk ℂ (pairVec a) (pair_ne a) from rfl, ratio_mk]
    exact one_div _
  have one : transition f g (equator a) = a := Circle.ext (by
    rw [transition_formula f g hf hg, ratio₁]; simp)
  have zero : transition g f (equator a) = a⁻¹ := Circle.ext (by
    rw [transition_formula g f hg hf, ratio₀]; simp)
  exact ⟨(coordChange_eq f g hf hg b).trans (congrArg (· * b) one),
    (coordChange_eq g f hg hf b).trans (congrArg (· * b) zero)⟩

/-- **No continuous angle realizes the projective-line transition on its overlap circle.**
The transition from the zeroth to the first phase chart, restricted to the circle
parametrized by $a↦[1:a]$, has no continuous real-valued argument.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.44–4.45, pp. 377–378. The argument obstruction
on this equator is derived here. -/
theorem no_equator_argument : let f := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0
    let g := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1
    ¬ ∃ t : C(Circle, ℝ), ∀ a, Circle.exp (t a) =
      (trivialization f).coordChange (trivialization g) (equator a) 1 := by
  intro f g ⟨t, ht⟩
  apply no_circle_retract t Circle.exp
  apply ContinuousMap.ext; intro a
  exact (ht a).trans ((equator_transition a 1).1.trans (mul_one _))

private lemma chart_cover (n : ℕ) (p : ℙ ℂ (E n)) :
    ∃ i : Fin (n + 1), p ∈ affineOpen (EuclideanSpace.proj i) := by
  by_contra! h; apply p.rep_ne_zero; ext i
  simpa [affineOpen] using h i

/-- **Standard phase charts cover finite complex projective space.**
In complex projective dimension $n$, every line lies in a chart whose second coordinate
is the phase of one of its $n+1$ homogeneous coordinates. The total space is the unit
sphere of the complex Euclidean coordinate space, of real dimension $2n+2$ before
taking the sphere. This includes the single-coordinate case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377. -/
theorem finite_projective_bundle (n : ℕ) (p : ℙ ℂ (E n)) :
    Module.finrank ℝ (E n) = 2 * (n + 1) ∧ ∃ i : Fin (n + 1),
      p ∈ (trivialization (EuclideanSpace.proj i)).baseSet ∧
      ∀ u : sphere (0 : E n) 1,
      CellAttachment.attaching (E n) u ∈ affineOpen (EuclideanSpace.proj i) →
      (((trivialization (EuclideanSpace.proj i)) u).2 : ℂ) = u.val i / (‖u.val i‖ : ℂ) := by
  obtain ⟨i, hi⟩ := chart_cover n p
  exact ⟨by rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]; simp,
    i, by simpa only [baseSet_trivialization] using hi,
    fun u hu => trivialization_coordinate _ u hu⟩

/-- **The finite complex projective circle bundle has a section only in dimension zero.**
A continuous choice of unit vector on every complex line in $n+1$ coordinates exists
if and only if $n=0$. Thus the standard phase trivializations do not glue to a single
global section in positive projective dimension.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.44–4.45, pp. 377–378. The exact criterion,
including the zero-dimensional endpoint, is derived here. -/
theorem finite_section_iff (n : ℕ) : (∃ s : C(ℙ ℂ (E n), sphere (0 : E n) 1),
    RightInverse s (CellAttachment.attaching (E n))) ↔ n = 0 := by
  constructor
  · intro h; by_contra hn
    have rank : Module.finrank ℝ (E n) = 2 * (n + 1) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]; simp
    have : SimplyConnectedSpace (sphere (0 : E n) 1) :=
      simplyConnectedSpace_sphere_of_three_le_finrank (by omega)
    exact no_section h
  · rintro rfl
    let f := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 1) 0
    have allp (p : ℙ ℂ (E 0)) : p ∈ affineOpen f := by
      obtain ⟨i, hi⟩ := chart_cover 0 p
      have eq : i = 0 := Fin.ext (by omega)
      rwa [eq] at hi
    let s : C(ℙ ℂ (E 0), sphere (0 : E 0) 1) :=
      ⟨fun p => ((chart f).symm (⟨p, allp p⟩, 1)).val, continuous_subtype_val.comp
        ((chart f).symm.continuous.comp ((continuous_id.subtype_mk allp).prodMk continuous_const))⟩
    refine ⟨s, fun p => ?_⟩
    exact (chart_fst f ((chart f).symm (⟨p, allp p⟩, 1))).symm.trans
      (congrArg (fun z : affineOpen f × Circle => z.1.val) ((chart f).apply_symm_apply _))

end Projectivization.HopfCircle
