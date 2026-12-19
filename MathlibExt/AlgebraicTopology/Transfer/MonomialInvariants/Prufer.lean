/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.RootsOfUnity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A Prüfer group with compatible lifts of the residue-field units

Use the additive quotient of the $p$-adic field by its integers. Division by $p^m$
identifies a cyclic subgroup of order $p^m$, and these nested groups exhaust the quotient.
-/

public noncomputable section
namespace MonomialTransfer.Prufer

variable (p : ℕ) [hp : Fact p.Prime]

abbrev lattice := (Algebra.linearMap ℤ_[p] ℚ_[p]).range
abbrev Group := ℚ_[p] ⧸ lattice p

private def fraction (m : ℕ) : ℤ_[p] →+ Group p where
  toFun a := (lattice p).mkQ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)
  map_zero' := by simp
  map_add' _ _ := by simp [add_div]

private lemma fraction_zero (m : ℕ) (a : ℤ_[p]) :
    fraction p m a = 0 ↔ PadicInt.toZModPow m a = 0 := by
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  have hn : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  constructor
  · rintro ⟨b, hb⟩; refine ⟨b, ?_⟩; apply Subtype.ext
    change (b : ℚ_[p]) = (a:ℚ_[p]) / _ at hb
    rw [eq_div_iff hn] at hb; simpa [mul_comm] using hb.symm
  · rintro ⟨b, rfl⟩; refine ⟨b, ?_⟩; change (b : ℚ_[p]) = _
    simp [PadicInt.coe_mul, hn, mul_div_cancel_left₀]

private lemma reduce_onto (m : ℕ) : Function.Surjective (@PadicInt.toZModPow p _ m) :=
  ZMod.ringHom_surjective _

/-- **Cyclic stages of the Prüfer group in the p-adic quotient.** In the additive quotient
of the $p$-adic field by its integers, the stage homomorphism from $\mathbb Z/p^m$ is the
map induced by sending an integral numerator to its class after division by $p^m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.5–6, printed pp. 324–325, for the cyclic stages
of the Prüfer group. The quotient-field realization is derived here. -/
def stage (m : ℕ) : ZMod (p ^ m) →+ Group p :=
  let r := (@PadicInt.toZModPow p _ m).toAddMonoidHom
  let f := fraction p m
  let e := QuotientAddGroup.quotientKerEquivOfSurjective r (reduce_onto p m)
  (QuotientAddGroup.lift r.ker f (fun a ha => (fraction_zero p m a).mpr ha)).comp
    e.symm.toAddMonoidHom

lemma stage_read (m : ℕ) (a : ℤ_[p]) : stage p m (PadicInt.toZModPow m a) =
    (lattice p).mkQ ((a:ℚ_[p]) / (p:ℚ_[p]) ^ m) := by
  let r := (@PadicInt.toZModPow p _ m).toAddMonoidHom
  let e := QuotientAddGroup.quotientKerEquivOfSurjective r (reduce_onto p m)
  have eq : e.symm (r a) = QuotientAddGroup.mk a := e.symm_apply_eq.mpr rfl
  have hk : r.ker ≤ (fraction p m).ker := fun z hz => (fraction_zero p m z).mpr hz
  unfold stage; change QuotientAddGroup.lift r.ker (fraction p m) hk (e.symm (r a)) = _
  rw [eq]; rfl

lemma stage_injective (m : ℕ) : Function.Injective (stage p m) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp; apply bot_unique; intro x hx
  obtain ⟨a, rfl⟩ := reduce_onto p m x
  have h : stage p m (PadicInt.toZModPow m a) = 0 := hx; rw [stage_read] at h
  exact (fraction_zero p m a).mp h

lemma stage_next (m : ℕ) (a : ℤ_[p]) : stage p (m + 1) (PadicInt.toZModPow _ (p * a)) =
    stage p m (PadicInt.toZModPow m a) := by
  rw [stage_read, stage_read]; congr 1; push_cast
  have hn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [pow_succ]; field_simp

/-- **The cyclic stages exhaust the p-adic Prüfer model.** Every element of the additive
quotient $\mathbb Q_p/\mathbb Z_p$ belongs to the image of a finite cyclic stage.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.5–6, printed pp. 324–325, for the increasing
union. The exhaustion in the p-adic model is derived here. -/
theorem exhaustion (x : Group p) : ∃ m, x ∈ (stage p m).range := by
  obtain ⟨y, rfl⟩ := (lattice p).mkQ_surjective x
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖y‖ (show (1:ℝ) < p by exact_mod_cast hp.out.one_lt)
  have hn : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have norm : ‖y * (p:ℚ_[p]) ^ m‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (show (0 : ℝ) < p by exact_mod_cast hp.out.pos) _)).mpr hm.le
  let a : ℤ_[p] := ⟨_, norm⟩
  exact ⟨m, PadicInt.toZModPow m a, (stage_read p m a).trans
    (congrArg (lattice p).mkQ (mul_div_cancel_right₀ y hn))⟩

-- Multiplicativity follows from uniqueness of the Teichmüller representatives on main.
def liftScalar : ZMod p →* ℤ_[p] where
  toFun a := (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq a).choose
  map_one' := (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq (1 : ZMod p)).unique
    (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq _).choose_spec.1 ⟨by simp, by simp⟩
  map_mul' a b := by
    let lift (v : ZMod p) := (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq v).choose
    have h (v : ZMod p) := (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq v).choose_spec.1
    apply (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq (a * b)).unique (h _)
    exact ⟨by rw [mul_pow, (h a).1, (h b).1], by rw [map_mul, (h a).2, (h b).2]⟩

lemma reduce_lift (v : ZMod p) : PadicInt.toZMod (liftScalar p v) = v :=
  (PadicInt.existsUnique_pow_eq_self_and_toZMod_eq v).choose_spec.1.2

lemma stage_scale (m : ℕ) (a u : ℤ_[p]) : u • stage p m (PadicInt.toZModPow m a) =
    stage p m (PadicInt.toZModPow m u * PadicInt.toZModPow m a) := by
  rw [← map_mul, stage_read, stage_read, ← map_smul]; congr 1
  change (u:ℚ_[p]) * (_ / _) = _; push_cast; ring

end MonomialTransfer.Prufer
