/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Tactic

/-!
# Translation and log-slope coordinates on the positive affine group
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine

local notation "R" => Multiplicative ℝ

/-- **The dilation action**: `t` acts on the additive line by multiplication by $e^t$. -/
@[expose]
def dilations : R →* MulAut R :=
  (MulAutMultiplicative ℝ).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut ℝˣ ℝ).comp Real.expMonoidHom.toHomUnits)

/-- **The positive real affine group**, as the semidirect product of two copies of `ℝ` for
`dilations`: a translation coordinate and a log-slope. -/
abbrev Aff := R ⋊[dilations] R

/-- **The element with translation coordinate `b` and log-slope `t`.** It acts on the line by
$x \mapsto b + e^t x$ (`realize`). -/
@[expose]
def pair (b t : ℝ) : Aff := ⟨Multiplicative.ofAdd b,Multiplicative.ofAdd t⟩
/-- **The translation coordinate of `g`.** -/
abbrev shift (g : Aff) : ℝ := g.left.toAdd
/-- **The log-slope of `g`.** -/
abbrev time (g : Aff) : ℝ := g.right.toAdd

lemma pair_eta (g : Aff) : pair (shift g) (time g) = g := rfl
lemma mul_pair (b t c u : ℝ) : pair b t * pair c u = pair (b+exp t*c) (t+u) := rfl
lemma inv_pair (b t : ℝ) : (pair b t)⁻¹ = pair (exp (-t)*(-b)) (-t) := rfl
lemma pair_inj {b t c u : ℝ} : pair b t = pair c u ↔ b = c ∧ t = u :=
  ⟨fun e => ⟨congrArg shift e,congrArg time e⟩,fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩

/-- **The bijection $g \mapsto$ (`shift g`, `time g`) from `Aff` to `ℝ × ℝ`.** -/
@[expose]
def coordinates : Aff ≃ ℝ × ℝ := SemidirectProduct.equivProd

scoped instance affineTopology : TopologicalSpace Aff := .induced coordinates inferInstance
open scoped Topology.PositiveAffineLine

lemma cont_coord : Continuous coordinates := continuous_induced_dom
lemma cont_shift : Continuous shift := continuous_fst.comp cont_coord
lemma cont_time : Continuous time := continuous_snd.comp cont_coord
lemma cont_pair {X : Type*} [TopologicalSpace X] {b t : X → ℝ} (hb : Continuous b)
    (ht : Continuous t) : Continuous (fun x => pair (b x) (t x)) :=
  continuous_induced_rng.mpr (hb.prodMk ht)

scoped instance affineGroupTopology : IsTopologicalGroup Aff where
  continuous_mul := cont_pair ((cont_shift.comp continuous_fst).add
    ((continuous_exp.comp (cont_time.comp continuous_fst)).mul (cont_shift.comp continuous_snd)))
    ((cont_time.comp continuous_fst).add (cont_time.comp continuous_snd))
  continuous_inv := cont_pair ((continuous_exp.comp cont_time.neg).mul cont_shift.neg) cont_time.neg

/-- **`coordinates` as a homeomorphism onto the plane.** -/
@[expose]
def plane : Aff ≃ₜ ℝ × ℝ := coordinates.toHomeomorphOfIsInducing ⟨rfl⟩

/-- **The positive real affine group and the additive plane are homeomorphic but not isomorphic.**
Translation and log-slope give a homeomorphism from the positive affine group to the real plane.
Both spaces are connected. There is no group isomorphism between them, even after forgetting
the topologies.

Source: Finding such an example is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
The affine example is chosen here. -/
theorem connected_example : ConnectedSpace Aff ∧ ConnectedSpace (ℝ × ℝ) ∧
    Nonempty (Aff ≃ₜ ℝ × ℝ) ∧ IsEmpty (Aff ≃* Multiplicative (ℝ × ℝ)) := by
  refine ⟨plane.symm.surjective.connectedSpace plane.symm.continuous,inferInstance,⟨plane⟩,⟨?_⟩⟩
  intro e; have h := e.injective ((e.map_mul (pair 0 (log 2)) (pair 1 0)).trans
    ((mul_comm ..).trans (e.map_mul _ _).symm))
  rw [mul_pair,mul_pair,pair_inj] at h; norm_num [Real.exp_log] at h

end Topology.PositiveAffineLine
