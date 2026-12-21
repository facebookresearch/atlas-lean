/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Rigidity
import Mathlib.Tactic

/-!
# Testing continuity on the two marked generators
-/

public noncomputable section
open Function Set Topology
namespace Topology.IrrationalSlope

lemma expand {A : Type*} [AddCommGroup A] {a : ℝ} (ha : Irrational a) (f : groupAt a →+ A)
    (i j : ℤ) : f (coordinates ha (i,j)) =
      i • f (coordinates ha (1,0)) + j • f (coordinates ha (0,1)) := by
  have e : (i,j) = i • ((1,0) : ℤ × ℤ) + j • ((0,1) : ℤ × ℤ) := by simp
  conv_lhs => rw [e,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul]

/-- **Generator images test continuity of every additive map from an irrational-slope subgroup.**
Let $a$ be irrational and let $f:\mathbb Z+a\mathbb Z\to\mathbb R$ be additive, with the
real subspace topology on its domain. Then $f$ is continuous exactly when $f(a)=af(1)$.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem generator_test {a : ℝ} (ha : Irrational a) (f : groupAt a →+ ℝ) :
    Continuous f ↔ f (coordinates ha (0,1)) = f (coordinates ha (1,0))*a := by
  constructor
  · intro hf; obtain ⟨c,h,_⟩ := (scalar_iff (dense_group ha) f).mp hf
    simp [h,coe_coordinates]
  · intro h
    have e (x : groupAt a) : f x = f (coordinates ha (1,0))*x.val := by
      obtain ⟨⟨i,j⟩,rfl⟩ := (coordinates ha).surjective x
      rw [expand ha f i j,h,coe_coordinates]; simp only [zsmul_eq_mul]; ring
    rw [show (f : groupAt a → ℝ) = _ from funext e]
    exact continuous_const.mul continuous_subtype_val

/-- **First coordinate.** The coefficient $i$ of $i+ja\in$ `groupAt a`, for irrational $a$. -/
@[expose]
def first {a : ℝ} (ha : Irrational a) : groupAt a →+ ℤ :=
  (AddMonoidHom.fst ℤ ℤ).comp (coordinates ha).symm.toAddMonoidHom

/-- **Second coordinate.** The coefficient $j$ of $i+ja\in$ `groupAt a`, for irrational $a$. -/
@[expose]
def second {a : ℝ} (ha : Irrational a) : groupAt a →+ ℤ :=
  (AddMonoidHom.snd ℤ ℤ).comp (coordinates ha).symm.toAddMonoidHom

lemma first_read {a : ℝ} (ha : Irrational a) (i j : ℤ) : first ha (coordinates ha (i,j)) = i :=
  congrArg Prod.fst ((coordinates ha).symm_apply_apply (i,j))
lemma second_read {a : ℝ} (ha : Irrational a) (i j : ℤ) : second ha (coordinates ha (i,j)) = j :=
  congrArg Prod.snd ((coordinates ha).symm_apply_apply (i,j))

/-- **Neither integer coefficient projection is continuous on an irrational-slope subgroup.**
On $H_a=\mathbb Z+a\mathbb Z$ for irrational $a$, both maps $m+na\mapsto m$ and
$m+na\mapsto n$ to the discrete integers fail to be continuous.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem discontinuous_coefficients {a : ℝ} (ha : Irrational a) :
    ¬ Continuous (first ha) ∧ ¬ Continuous (second ha) := by
  have cast : Continuous (Int.castAddHom ℝ) := continuous_of_discreteTopology
  constructor
  · intro h; have e := (generator_test ha ((Int.castAddHom ℝ).comp (first ha))).mp (cast.comp h)
    simp [first_read] at e; exact ha.ne_zero e.symm
  · intro h; have e := (generator_test ha ((Int.castAddHom ℝ).comp (second ha))).mp (cast.comp h)
    simp [second_read] at e

lemma nondiscrete {a : ℝ} (ha : Irrational a) : ¬ DiscreteTopology (groupAt a) := by
  intro disc; exact (discontinuous_coefficients ha).1 continuous_of_discreteTopology

end Topology.IrrationalSlope
