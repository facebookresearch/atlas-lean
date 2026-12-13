/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.SheetSum
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The nontrivial integral line and its pullbacks
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularTopology.CircleMonodromy

abbrev flip : ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.neg ℤ

lemma flip_step (a : ℤ) : stepMap flip a = -2 * a := by change -a - a = _; ring

private lemma fixed_trivial : Subsingleton (fixed flip) := by
  apply subsingleton_of_forall_eq 0; intro x; apply Subtype.ext
  have h := x.property; change stepMap flip x.val = 0 at h; rw [flip_step] at h
  change x.val = 0; omega

private lemma flip_range : (stepMap flip).range = (Int.castAddHom (ZMod 2)).toIntLinearMap.ker := by
  ext z; change (∃ a, stepMap flip a = z) ↔ (z : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨a, rfl⟩; exact ⟨-a, (flip_step a).trans (by push_cast; ring)⟩
  · rintro ⟨a, rfl⟩; exact ⟨-a, (flip_step _).trans (by push_cast; ring)⟩

private def modTwo : quotient flip ≃ₗ[ℤ] ZMod 2 := (Submodule.quotEquivOfEq _ _ flip_range).trans
  ((Int.castAddHom (ZMod 2)).toIntLinearMap.quotKerEquivOfSurjective ZMod.intCast_surjective)

variable {c : ComplexShape ℕ} {i j : ℕ} (h : c.Rel i j) (ne : i ≠ j)

def parity (ne : i ≠ j) : (model flip h).homology j ≃ₗ[ℤ] ZMod 2 :=
  (quotientEquiv flip h ne).symm.trans modTwo

lemma parity_class (a : ℤ) : parity h ne (fibreClass flip h ne a) = (a : ZMod 2) := by
  rw [← quotient_mark]
  change modTwo ((quotientEquiv flip h ne).symm (quotientEquiv flip h ne _)) = _
  rw [LinearEquiv.symm_apply_apply]; unfold modTwo; rfl

private lemma noFixed (ne : i ≠ j) : IsZero ((model flip h).homology i) := by
  have := fixed_trivial
  exact ModuleCat.isZero_iff_subsingleton.mpr (fixedEquiv flip h ne).symm.injective.subsingleton

/-- **Cellular homology and cohomology of the circle with its integral sign line.**
In degrees zero and one the cellular homology groups are $\mathbb Z/2,0$ and the cellular
cohomology groups are $0,\mathbb Z/2$. Both theories vanish above degree one. In the two
nonzero groups the coordinate of a marked fibre element is its residue modulo two.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336. The cellular generator markings are derived here. -/
theorem sign_groups : Nonempty ((chains flip).homology 0 ≃ₗ[ℤ] ZMod 2) ∧
    IsZero ((chains flip).homology 1) ∧ IsZero ((cellularCochains flip).homology 0) ∧
    Nonempty ((cellularCochains flip).homology 1 ≃ₗ[ℤ] ZMod 2) ∧
    ∀ k, IsZero ((chains flip).homology (k + 2)) ∧
      IsZero ((cellularCochains flip).homology (k + 2)) := by
  let hc : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let hu : (ComplexShape.up ℕ).Rel 0 1 := rfl
  exact ⟨⟨parity hc (by decide)⟩, noFixed hc (by decide), noFixed hu (by decide),
    ⟨parity hu (by decide)⟩, fun k => ⟨outside flip hc _ (by omega) (by omega),
      outside flip hu _ (by omega) (by omega)⟩⟩

lemma flip_even (r : ℕ) : flip ^ (2 * r) = 1 := by
  have h : flip ^ 2 = 1 := LinearEquiv.ext fun x => by change - -x = x; exact neg_neg x
  rw [pow_mul, h, one_pow]
lemma flip_odd (r : ℕ) : flip ^ (2 * r + 1) = flip := by rw [pow_succ, flip_even, one_mul]

lemma norm_even (r : ℕ) (a : ℤ) : normMap flip (2 * r) a = 0 := by
  induction r with
  | zero => simp [norm_apply]
  | succ r ih => rw [Nat.mul_succ, show 2 * r+2 = (2 * r + 1)+1 by omega, norm_succ, norm_succ,
      flip_even, flip_odd, ih]; change 0 + a + -a = 0; abel
lemma norm_odd (r : ℕ) (a : ℤ) : normMap flip (2 * r + 1) a = a := by
  rw [norm_succ, norm_even, flip_even]; exact zero_add _

/-- **Even circle covers kill the sign norm and odd covers preserve the fibre mark.**
For even positive degree the pulled-back integral sign line is trivial. On coinvariants the
identity leg sends an upstairs integer to its parity and the norm leg from downstairs is zero.
For odd degree the line is still the sign line and both legs preserve the parity mark.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the groups. The cover readouts are derived here. -/
lemma sign_cover (r : ℕ) (a : ℤ) :
    parity h ne (homologyMap (longEdge flip h ne (2 * r)) j (fibreClass _ h ne a)) = (a : ZMod 2) ∧
    homologyMap (sheets flip h ne (2 * r)) j (fibreClass flip h ne a) = 0 ∧
    homologyMap (sheets flip h ne (2 * r + 1)) j (fibreClass flip h ne a) =
      fibreClass _ h ne a := by
  refine ⟨(congrArg (parity h ne) (map_fibreClass _ _ h ne _ _ _ a)).trans (parity_class h ne a),
    ?_, ?_⟩
  · unfold sheets; rw [map_fibreClass, norm_even, map_zero]
  · unfold sheets; rw [map_fibreClass, norm_odd]

end CellularTopology.CircleMonodromy
