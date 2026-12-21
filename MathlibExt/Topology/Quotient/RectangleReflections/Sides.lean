/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# The four side reflections of a rectangle
-/

public noncomputable section
open Function Set DihedralGroup
namespace Topology.RectangleReflections

/-- The identification of `ZMod 0` with `ℤ`. -/
@[expose]
def index : ZMod 0 ≃+* ℤ := RingEquiv.refl ℤ

/-- An action of the infinite dihedral group on `ℝ`: the rotation indexed by $i$ is
$x\mapsto x+2ai$ and the reflection indexed by $i$ is $x\mapsto-(x+2ai)$. -/
@[expose]
def move (a : ℝ) : DihedralGroup 0 → ℝ → ℝ
  | r i, x => x + 2 * a * (index i : ℝ)
  | sr i, x => -(x + 2 * a * (index i : ℝ))

lemma move_mul (a : ℝ) (g h : DihedralGroup 0) (x : ℝ) :
    move a (g*h) x = move a g (move a h x) := by
  cases g <;> cases h <;> simp [move] <;> ring

lemma move_one (a x : ℝ) : move a 1 x = x := by rw [one_def]; simp [move]

/-- The coordinatewise action of a pair of infinite dihedral elements on the plane, by `move a` on
the first coordinate and `move b` on the second. -/
@[expose]
def motion (a b : ℝ) (g : DihedralGroup 0 × DihedralGroup 0) (x : ℝ × ℝ) : ℝ × ℝ :=
  (move a g.1 x.1, move b g.2 x.2)

lemma motion_mul (a b : ℝ) (g h : DihedralGroup 0 × DihedralGroup 0) (x : ℝ × ℝ) :
    motion a b (g*h) x = motion a b g (motion a b h x) := by
  ext <;> apply move_mul

lemma motion_one (a b : ℝ) (x : ℝ × ℝ) : motion a b 1 x = x := by ext <;> apply move_one

/-- `motion a b` as a homomorphism into the permutations of the plane. -/
@[expose]
def representation (a b : ℝ) : DihedralGroup 0 × DihedralGroup 0 →* Equiv.Perm (ℝ × ℝ) where
  toFun g := { toFun := motion a b g, invFun := motion a b g⁻¹,
               left_inv := fun x => by rw [← motion_mul,inv_mul_cancel,motion_one],
               right_inv := fun x => by rw [← motion_mul,mul_inv_cancel,motion_one] }
  map_one' := Equiv.ext (motion_one a b)
  map_mul' g h := Equiv.ext (motion_mul a b g h)

lemma move_injective {a : ℝ} (ha : 0 < a) : Injective (move a) := by
  intro g h eq; have z := congrFun eq 0; have o := congrFun eq 1
  cases g with | r i | sr i => cases h with | r j | sr j =>
    simp only [move,zero_add] at z o
    first | congr 1; apply index.injective; exact_mod_cast
              (show (index i : ℝ) = (index j : ℝ) from
                mul_left_cancel₀ (by positivity : 2*a ≠ 0) (by linarith))
          | exfalso; linarith

lemma representation_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Injective (representation a b) := by
  intro g h eq; apply Prod.ext
  · apply move_injective ha; funext x; exact congrArg Prod.fst (Equiv.congr_fun eq (x,0))
  · apply move_injective hb; funext y; exact congrArg Prod.snd (Equiv.congr_fun eq (0,y))

/-- The four reflections in the sides of the rectangle: $x\mapsto-x$ and $x\mapsto2a-x$ on the
first coordinate, and the same on the second. -/
@[expose]
def generators : Set (DihedralGroup 0 × DihedralGroup 0) :=
  {(sr 0,1),(sr (-1),1),(1,sr 0),(1,sr (-1))}

private lemma generate_axis (f : DihedralGroup 0 →* DihedralGroup 0 × DihedralGroup 0)
    (h₀ : f (sr 0) ∈ Subgroup.closure generators)
    (h₁ : f (sr (-1)) ∈ Subgroup.closure generators) (g : DihedralGroup 0) :
    f g ∈ Subgroup.closure generators := by
  have rot : f (r 1) ∈ Subgroup.closure generators := by
    have e : sr (-1 : ZMod 0) * sr 0 = r 1 := by simp
    rw [← e,map_mul]; exact Subgroup.mul_mem _ h₁ h₀
  have allr (i : ZMod 0) : f (r i) ∈ Subgroup.closure generators := by
    have e : (r (1 : ZMod 0)) ^ (index i) = r i := by
      rw [r_one_zpow]; congr 1
    rw [← e, map_zpow]; exact Subgroup.zpow_mem _ rot _
  cases g with
  | r i => exact allr i
  | sr i => have e : sr (0 : ZMod 0) * r i = sr i := by simp
            rw [← e,map_mul]; exact Subgroup.mul_mem _ h₀ (allr i)

lemma generators_top : Subgroup.closure generators = ⊤ := by
  apply top_unique; rintro ⟨g,h⟩ _
  have first := generate_axis (MonoidHom.inl _ _) (Subgroup.subset_closure (by simp [generators]))
    (Subgroup.subset_closure (by simp [generators])) g
  have second := generate_axis (MonoidHom.inr _ _) (Subgroup.subset_closure (by simp [generators]))
    (Subgroup.subset_closure (by simp [generators])) h
  simpa using Subgroup.mul_mem _ first second

/-- **The four side reflections generate a faithful product of two infinite dihedral groups.**
For a rectangle with side lengths $a,b>0$, let its four side reflections act on the plane.
The subgroup of plane permutations they generate is isomorphic to $D_\infty\times D_\infty$:
translation in each factor is by twice its side length, and the two factors act independently.

Source: Identifying the group is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.6x, printed p. 158.
The marked permutation representation is derived here. -/
theorem side_group {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Injective (representation a b) ∧ (representation a b).range =
      Subgroup.closure (representation a b '' generators) := by
  refine ⟨representation_injective ha hb,?_⟩
  rw [← MonoidHom.map_closure, generators_top, MonoidHom.range_eq_map]

lemma side_actions (a b x y : ℝ) :
    motion a b (sr 0,1) (x,y) = (-x,y) ∧ motion a b (sr (-1),1) (x,y) = (2*a-x,y) ∧
    motion a b (1,sr 0) (x,y) = (x,-y) ∧ motion a b (1,sr (-1)) (x,y) = (x,2*b-y) := by
  simp [motion,move,one_def,-r_zero]; constructor <;> ring

end Topology.RectangleReflections
