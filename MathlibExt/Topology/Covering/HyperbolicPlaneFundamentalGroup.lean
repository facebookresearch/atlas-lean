/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.HyperbolicPlaneAction
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.NoncommCoprod
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-!
# The fundamental group of the non-Hausdorff dilation quotient

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Theorem 1.7, p. 29; §1.3, Proposition 1.31, p. 61,
  Proposition 1.40, p. 72,
  and Exercise 25, p. 81. Page numbers here are printed pages.
-/

public noncomputable section

open Function Set CategoryTheory Topology
open scoped unitInterval

namespace HyperbolicPlaneAction

abbrev projection : C(Plane, Space) := ⟨project, quotientCovering.continuous⟩

private def traceHomotopy : projection.Homotopy projection where
  toFun p := project (move p.1 p.2)
  continuous_toFun := quotientCovering.continuous.comp (continuous_move.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  map_zero_left z := congrArg project (move_zero z)
  map_one_left z := by
    change project (move 1 z) = project z; simpa only [Int.cast_one] using project_move 1 z

/-- **One dilation period as a based loop in the orbit space.**
At a point represented by $z$, the time interval from zero to one of the real dilation
flow projects to a loop. Its lift starting at $z$ ends at the next integer translate of $z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for the discrete action. The specified
flow loop used in the fundamental group computation is derived here. -/
def periodLoop (z : Plane) : Path (project z) (project z) := traceHomotopy.evalAt z

lemma periodLoop_apply (z : Plane) (t : I) : periodLoop z t = project (move t z) := by rfl

abbrev periodClass (z : Plane) : FundamentalGroup Space (project z) := .of (.mk (periodLoop z))

/-- **Integer displacement of a lifted loop.**
A loop based at the orbit of $z$ lifts from $z$ to a unique integer translate of $z$.
Sending its based homotopy class to this integer gives a homomorphism to the integers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.40(c), p. 72, for the endpoint description
for covering actions, specialized here to the dilation in Exercise 25, p. 81. -/
abbrev displacement (z : Plane) : FundamentalGroup Space (project z) →* Multiplicative ℤ :=
  MulOpposite.opMulEquiv.symm.toMonoidHom.comp (quotientCovering.fundamentalGroupToMulOpposite
    (⟨z, rfl⟩ : project ⁻¹' {project z}))

lemma displacement_period (z : Plane) :
    displacement z (periodClass z) = Multiplicative.ofAdd 1 := by
  let path : C(I, Plane) := ⟨fun t => move t z, continuous_move.comp
    (continuous_subtype_val.prodMk continuous_const)⟩
  have he : path 1 = Multiplicative.ofAdd (1 : ℤ) • z := by
    change move 1 z = move ((1 : ℤ) : ℝ) z; rw [Int.cast_one]
  have eq := quotientCovering.fundamentalGroupToMulOpposite_apply_mk_eq
    (e := (⟨z, rfl⟩ : project ⁻¹' {project z})) (γ := periodLoop z) (Γ := path) rfl (move_zero z) he
  exact congrArg MulOpposite.unop eq

private abbrev incl (z : Plane) := FundamentalGroup.map projection z

private lemma incl_injective (z : Plane) : Injective (incl z) := by
  intro x y h; apply CategoryTheory.End.ext
  exact quotientCovering.isCoveringMap.injective_path_homotopic_map z z
    (congrArg CategoryTheory.End.asHom h)

private lemma mem_range_iff (z : Plane) (x : FundamentalGroup Space (project z)) :
    x ∈ (incl z).range ↔ displacement z x = 1 := by
  let e : project ⁻¹' {project z} := ⟨z, rfl⟩
  have h := quotientCovering.isCoveringMap.mem_range_mapOfEq_iff_monodromy_eq e x
  rw [FundamentalGroup.mapOfEq_rfl] at h
  refine h.trans ((quotientCovering.fundamentalGroupToMulOpposite_eq_one_iff
    (e := e) (γ := x)).symm.trans ?_)
  exact MulOpposite.unop_injective.eq_iff.symm

private lemma commute_period (z : Plane) (x : FundamentalGroup Plane z) :
    Commute (incl z x) (periodClass z) := by
  have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso traceHomotopy).naturality x.asHom
  exact CategoryTheory.End.ext h.symm

private def sectionMap (z : Plane) : Multiplicative ℤ →* FundamentalGroup Space (project z) :=
  zpowersHom _ (periodClass z)
private lemma displacement_section (z : Plane) (n : Multiplicative ℤ) :
    displacement z (sectionMap z n) = n := by
  change displacement z (periodClass z ^ n.toAdd) = n
  rw [map_zpow, displacement_period]
  change Multiplicative.ofAdd (n.toAdd • (1 : ℤ)) = n
  rw [zsmul_eq_mul, mul_one]; rfl

private def combine (z : Plane) := (incl z).noncommCoprod (sectionMap z)
  (fun x n => (commute_period z x).zpow_right n.toAdd)

private lemma combine_bijective (z : Plane) : Bijective (combine z) := by
  have delta (x : FundamentalGroup Plane z) : displacement z (incl z x) = 1 :=
    (mem_range_iff z _).mp ⟨x, rfl⟩
  have level (p : FundamentalGroup Plane z × Multiplicative ℤ) :
      displacement z (combine z p) = p.2 := by
    change displacement z (incl z p.1 * sectionMap z p.2) = _
    rw [map_mul, delta, one_mul, displacement_section]
  constructor
  · rintro ⟨x, n⟩ ⟨y, m⟩ h
    have he : n = m := (level _).symm.trans ((congrArg (displacement z) h).trans (level _))
    subst m
    refine Prod.ext ?_ rfl
    exact incl_injective z (mul_right_cancel (show incl z x * sectionMap z n = _ from h))
  · intro g
    let n := displacement z g
    have e : displacement z (g * (sectionMap z n)⁻¹) = 1 := by rw [map_mul, map_inv,
      displacement_section, mul_inv_cancel]
    obtain ⟨x, hx⟩ := (mem_range_iff z _).mpr e
    refine ⟨(x, n), ?_⟩; change incl z x * sectionMap z n = g; rw [hx, inv_mul_cancel_right]

private def toComplex : Plane ≃ₜ {v : ℂ // v ≠ 0} :=
  Complex.equivRealProdCLM.symm.toHomeomorph.subtype fun _ =>
    (Complex.equivRealProdCLM.symm.map_ne_zero_iff).symm

private abbrev τ : ℂ := 2 * Real.pi * Complex.I
private lemma tau_ne : τ ≠ 0 := by norm_num [τ]
private abbrev punctured := {v : ℂ // v ≠ 0}
private abbrev cexp (v : ℂ) : punctured := ⟨Complex.exp v, Complex.exp_ne_zero v⟩
private abbrev logLift (w : punctured) : cexp ⁻¹' {w} :=
  ⟨Complex.log w.val, Subtype.ext (Complex.exp_log w.property)⟩
private def complexWinding (w : punctured) : FundamentalGroup punctured w ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (logLift w)).trans
    (MulOpposite.opMulEquiv.symm.trans (AddSubgroup.zmultiplesEquivInt tau_ne).toMultiplicative)
private abbrev coordinates : C(Plane, punctured) := toComplex.toHomotopyEquiv.toFun
private def coordinateIso (z : Plane) :
    FundamentalGroup Plane z ≃* FundamentalGroup punctured (coordinates z) :=
  FundamentalGroup.mulEquivOfHomeomorphAt toComplex z (coordinates z) rfl
private lemma coordinateIso_apply (z : Plane) (q : FundamentalGroup Plane z) :
    coordinateIso z q = FundamentalGroup.map coordinates z q :=
  (FundamentalGroup.mulEquivOfHomeomorphAt_apply toComplex z (coordinates z) rfl q).trans
    (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl coordinates z) q)

private def upstairs (z : Plane) : FundamentalGroup Plane z ≃* Multiplicative ℤ :=
  (coordinateIso z).trans (complexWinding (coordinates z))

private def angular (w : punctured) : Path w w where
  toFun t := ⟨Complex.exp ((t : ℝ) * τ) * w.val, mul_ne_zero (Complex.exp_ne_zero _) w.property⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp [τ, Complex.exp_two_pi_mul_I]

private lemma winding_angular (w : punctured) :
    complexWinding w (.of (.mk (angular w))) = Multiplicative.ofAdd 1 := by
  let lift : C(I, ℂ) := ⟨fun t => ((t : ℝ) : ℂ) * τ + Complex.log w.val, by fun_prop⟩
  let j : AddSubgroup.zmultiples τ := ⟨(1 : ℤ) • τ, AddSubgroup.zsmul_mem_zmultiples _ _⟩
  have eq : cexp ∘ lift = angular w := by
    funext t; apply Subtype.ext
    exact (Complex.exp_add _ _).trans (by rw [Complex.exp_log w.property]; rfl)
  have h := Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq
    (e := logLift w) (γ := angular w) (g := Multiplicative.ofAdd j) eq
    (by simp [lift]) (by change lift 1 = j.val + Complex.log w.val; simp [lift, j])
  have h' := congrArg MulOpposite.unop h
  exact (congrArg (AddSubgroup.zmultiplesEquivInt tau_ne).toMultiplicative h').trans
    (congrArg Multiplicative.ofAdd (AddSubgroup.zmultiplesEquivInt_apply_zsmul tau_ne 1))

/-- **One positive turn about the puncture.**
Based at a nonzero point of the plane, rotate it once counterclockwise about the origin at
constant angular speed, using the usual identification of the plane with the complex numbers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, p. 29, for the standard generator on the unit
circle based at $(1,0)$. Rotation from an arbitrary nonzero point is used here. -/
def rotationLoop (z : Plane) : Path z z where
  toFun t := toComplex.symm (angular (toComplex z) t)
  continuous_toFun := toComplex.symm.continuous.comp (angular _).continuous
  source' := by simp
  target' := by simp

private lemma upstairs_rotation (z : Plane) :
    upstairs z (.of (.mk (rotationLoop z))) = Multiplicative.ofAdd 1 := by
  have eq : (rotationLoop z).map toComplex.continuous = angular (toComplex z) := by
    apply Path.ext; funext t; exact toComplex.apply_symm_apply _
  change complexWinding _ (coordinateIso z _) = _
  rw [coordinateIso_apply]
  change complexWinding _ (.of (.mk ((rotationLoop z).map toComplex.continuous))) = _
  rw [eq]; exact winding_angular _

private def splitIso (z : Plane) :
    FundamentalGroup Plane z × Multiplicative ℤ ≃* FundamentalGroup Space (project z) :=
  MulEquiv.ofBijective (combine z) (combine_bijective z)

/-- **Two integer coordinates for the fundamental group of the dilation quotient.**
At every orbit represented by $z$ in the punctured plane, the fundamental group is the
direct product of two infinite cyclic groups. The first coordinate comes from winding in
the punctured plane. The second records the integer displacement of the endpoint of a
lift and sends one positive time period of the dilation flow to one.

Source: Computing this fundamental group is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. The explicit splitting by the dilation loop is derived here. -/
def fundamentalGroupIso (z : Plane) :
    FundamentalGroup Space (project z) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (splitIso z).symm.trans ((upstairs z).prodCongr (MulEquiv.refl _))

private lemma iso_combine (z : Plane) (p : FundamentalGroup Plane z × Multiplicative ℤ) :
    fundamentalGroupIso z (combine z p) = (upstairs z p.1, p.2) := by
  change ((upstairs z).prodCongr (MulEquiv.refl _)) ((splitIso z).symm (splitIso z p)) = _
  rw [MulEquiv.symm_apply_apply]; rfl

lemma fundamentalGroupIso_apply_lift (z : Plane) (x : FundamentalGroup Plane z) :
    (fundamentalGroupIso z (FundamentalGroup.map projection z x)).2 = 1 := by
  have h : combine z (x, 1) = incl z x := by change incl z x * sectionMap z 1 = _; simp
  exact (congrArg (fun y => (fundamentalGroupIso z y).2) h.symm).trans
    (congrArg Prod.snd (iso_combine z (x, 1)))

/-- **The positive dilation loop has coordinates zero and one.**
Under the winding and displacement identification of the fundamental group, the path
obtained by following the dilation flow for one positive period has coordinates $(0,1)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for the fundamental group computation
posed there. The coordinate convention and its value on this loop are derived here. -/
lemma fundamentalGroupIso_period (z : Plane) :
    fundamentalGroupIso z (periodClass z) = (1, Multiplicative.ofAdd 1) := by
  have h : combine z (1, Multiplicative.ofAdd 1) = periodClass z := by
    change incl z 1 * periodClass z ^ (1 : ℤ) = _; simp
  rw [← h, iso_combine]; simp

/-- **The displacement coordinate is the endpoint of a lifted loop.**
For every based loop class in the dilation orbit space, the second integer of the
fundamental group identification is the signed number of dilation steps between the
initial and final points of the lift from the chosen representative.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.40(c), p. 72, for the covering-action endpoint
description, and Exercise 25, p. 81, for this quotient. The coordinate formula is derived here. -/
lemma fundamentalGroupIso_displacement (z : Plane) (x : FundamentalGroup Space (project z)) :
    (fundamentalGroupIso z x).2 = displacement z x := by
  obtain ⟨⟨p, n⟩, rfl⟩ := (combine_bijective z).surjective x
  rw [iso_combine]
  change n = displacement z (incl z p * sectionMap z n)
  rw [map_mul, displacement_section, (mem_range_iff z _).mp ⟨p, rfl⟩, one_mul]

/-- **The projected positive rotation has coordinates one and zero.**
The image of a single counterclockwise turn about the origin under the orbit projection
has coordinates $(1,0)$ in the fundamental group, at any nonzero starting point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, p. 29, for the positive generator at $(1,0)$
on the unit circle; §1.3, Exercise 25, p. 81, poses the quotient computation. Its stated
normalization for projected rotations is derived here. -/
lemma fundamentalGroupIso_rotation (z : Plane) :
    fundamentalGroupIso z (FundamentalGroup.map projection z (.of (.mk (rotationLoop z)))) =
      (Multiplicative.ofAdd 1, 1) := by
  let g : FundamentalGroup Plane z := .of (.mk (rotationLoop z))
  have h : combine z (g, 1) = incl z g := by change incl z g * sectionMap z 1 = _; simp
  change fundamentalGroupIso z (incl z g) = _
  rw [← h, iso_combine]; exact Prod.ext (upstairs_rotation z) rfl

end HyperbolicPlaneAction
