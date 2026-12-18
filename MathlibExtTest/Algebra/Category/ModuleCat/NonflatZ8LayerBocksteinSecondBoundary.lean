/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatZ8LayerBocksteinFirstBoundary

/-!
# The actual second nonzero graded-layer Bockstein and exact support

At the next original power layer, the right value four again lies in the
secondary scalar-two kernel. Its original middle lift is value two in the
primary first range; its left lift is the nonzero class of value two in
K₂/K₁. The native connecting map has that actual nonzero quotient value.

The primary End cube is zero, so every later actual connecting map vanishes.
The actual native Bockstein family therefore has support {0,1}, with its
complete native six-term sequences still exact in every layer.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein
open MathlibExtTest.NonflatZ8LayerBocksteinData
open MathlibExtTest.NonflatZ8LayerBocksteinFirstBoundary

namespace MathlibExtTest.NonflatZ8LayerBocksteinSecondBoundary

/-- **The original two probe lies in the actual second primary kernel.**
The element is \(h_2\in K_2\), since the actual two successive
primary doublings send it to zero in \(\mathbb Z/8\).

Source: derived here. -/
def twoSecondKernel : (postOperator U (primary ^ 2)).ker :=
  ⟨probe 2, by
    rw [post_primary_square, primary_probe_values.2.1, primary_probe_values.2.2]⟩

/-- **The actual left next-layer value is the original two class.**
The element \(a_1=[h_2]\) lies in the original quotient \(K_2/K_1\).

Source: derived here. -/
def leftTwo : (kernelLayerRangeSequence U primary 1).X₁ :=
  Submodule.Quotient.mk twoSecondKernel

/-- **The original two class in the next left layer is nonzero.**
One has \(a_1\ne0\), because \(P_p(h_2)=h_4\ne0\).

**Context.** The actual quotient denominator is the original first
primary kernel; a hypothetical zero class contradicts the original four probe.

Source: derived here. -/
theorem leftTwo_nonzero : leftTwo ≠ 0 := by
  intro h
  have hk := Submodule.Quotient.mk_eq_zero.mp h
  change postOperator U (primary ^ 1) (probe 2) = 0 at hk
  rw [pow_one, primary_probe_values.2.1] at hk
  exact probe_four_nonzero hk

/-- **The actual middle lift is the original two probe in the first range.**
The value \(m_1=h_2\in I_1\) has retained original witness \(h_1\).

Source: derived here. -/
def middleTwoNext : (kernelLayerRangeSequence U primary 1).X₂ :=
  ⟨probe 2, probe 1, by simpa only [pow_one] using primary_probe_values.1⟩

/-- **The actual next right scalar-kernel value is the original four probe.**
The value \(y_1=h_4\in I_2\) is killed by scalar two and retains its
original primary-square witness \(h_1\).

Source: derived here. -/
def rightFourNext : (layerScalarEndomorphism U primary 1 (2 : ℤ)).τ₃.hom.ker :=
  ⟨⟨probe 4, probe 1, by
    rw [post_primary_square, primary_probe_values.1, primary_probe_values.2.1]⟩, by
      apply Subtype.ext
      change (2 : ℤ) • probe 4 = 0
      exact (post_primary (probe 4)).symm.trans primary_probe_values.2.2⟩

/-- **The original next middle lift maps to the actual next right value.**
The equation is \(g_1(m_1)=y_1\), using the original range advance.

Source: derived here. -/
theorem middleTwoNext_maps_rightFourNext :
    (kernelLayerRangeSequence U primary 1).g middleTwoNext = (rightFourNext : _) := by
  apply Subtype.ext
  change postOperator U primary (probe 2) = probe 4
  exact primary_probe_values.2.1

/-- **The next left class maps to the original doubled middle lift.**
The equation is \(f_1(a_1)=2m_1\), retaining the actual primary operator.

Source: derived here. -/
theorem leftTwo_maps_double_middleTwoNext :
    (kernelLayerRangeSequence U primary 1).f leftTwo =
      (layerScalarEndomorphism U primary 1 (2 : ℤ)).τ₂ middleTwoNext := by
  apply Subtype.ext
  change postOperator U (primary ^ 1) (probe 2) = (2 : ℤ) • probe 2
  rw [pow_one]
  exact post_primary (probe 2)

/-- **The actual second coordinate connecting map has its original nonzero quotient value.**
The equation is \(\partial_{1,2}(y_1)=[a_1]\).

**Context.** The two actual lift equations are proved; the native
concrete snake reader derives the boundary rather than assuming it.

Source: derived here. -/
theorem second_boundary_value :
    connectingCoordinates U primary 1 (2 : ℤ) rightFourNext = Submodule.Quotient.mk leftTwo :=
  connectingCoordinates_apply_of_lift primary 1 2 rightFourNext middleTwoNext leftTwo
    middleTwoNext_maps_rightFourNext leftTwo_maps_double_middleTwoNext

/-- **The actual second coordinate connecting map is nonzero.**
Its original right value maps to the nonzero class of \(a_1\) in
the actual left scalar-two quotient.

Source: derived here. -/
theorem second_coordinate_boundary_nonzero : connectingCoordinates U primary 1 (2 : ℤ) ≠ 0 := by
  intro h
  have hy := congrArg (fun f => f rightFourNext) h
  exact leftScalarTwo_quotient_nonzero 1 leftTwo leftTwo_nonzero
    (second_boundary_value.symm.trans hy)

/-- **The original second native connecting map itself is nonzero.**
One has \(\delta_{1,2}\ne0\), reflected from its actual module coordinates.

Source: derived here. -/
theorem second_native_boundary_nonzero : nativeConnecting U primary 1 (2 : ℤ) ≠ 0 := by
  intro h
  exact second_coordinate_boundary_nonzero
    ((connectingCoordinates_zero_iff primary 1 (2 : ℤ)).mpr h)

/-- **All original native connecting maps from layer two onward vanish.**
For every \(n\ge2\), one has \(\delta_{n,2}=0\).

**Context.** The original primary End cube is zero and the actual
right range object of each such layer is zero. No desired bound or boundary
zero is taken as an outcome premise.

Source: derived here. -/
theorem native_boundary_zero_above_one (n : ℕ) (hn : 2 ≤ n) :
    nativeConnecting U primary n (2 : ℤ) = 0 := by
  apply nativeConnecting_zero_of_nilpotent_bound primary 3 n 2 primary_cube_zero
  exact Nat.succ_le_succ hn

/-- **The actual native graded-layer Bockstein family has exact support {0,1}.**
One has \(\{n\mid\delta_{n,2}\ne0\}=\{0,1\}\).

**Context.** Both original nonzero connecting values are proved by
actual lifts, and the native nilpotent bound proves every later zero.
The family contains the original native snake maps, not a piecewise replacement.

Source: derived here. -/
theorem actual_native_boundary_support :
    {n : ℕ | nativeConnecting U primary n (2 : ℤ) ≠ 0} = {0, 1} := by
  apply Set.ext
  intro n
  cases n with
  | zero => simp only [Set.mem_setOf_eq, first_native_boundary_nonzero,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, true_iff]
  | succ n =>
      cases n with
      | zero => simp only [Set.mem_setOf_eq, second_native_boundary_nonzero,
          Set.mem_insert_iff, Set.mem_singleton_iff, Nat.one_ne_zero, or_true]
      | succ n =>
          have hn : 2 ≤ n + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
          have hz := native_boundary_zero_above_one (n + 2) hn
          have h0 : n + 2 ≠ 0 := Nat.succ_ne_zero (n + 1)
          have h1 : n + 2 ≠ 1 := by intro h; exact Nat.succ_ne_zero n (Nat.succ.inj h)
          change nativeConnecting U primary (n + 2) (2 : ℤ) ≠ 0 ↔ n + 2 ∈ ({0, 1} : Set ℕ)
          simp only [hz, ne_eq, not_true_eq_false, Set.mem_insert_iff,
            Set.mem_singleton_iff, h0, h1, or_self]

/-- **Every actual graded-layer six-term module sequence is exact.**
For every \(n\), the original coordinate long sequence with scalar two is exact.

**Context.** The native scalar-layer snake input and the actual six
module charts yield this exactness, independently of which boundaries vanish.

Source: derived here. -/
theorem original_all_layer_long_sequences_exact (n : ℕ) :
    (coordinateLongSequence U primary n (2 : ℤ)).Exact := coordinateLongSequence_exact _ _ _

end MathlibExtTest.NonflatZ8LayerBocksteinSecondBoundary
