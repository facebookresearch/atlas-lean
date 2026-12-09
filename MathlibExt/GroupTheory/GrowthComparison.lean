/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Antisymmetrization
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-domination of generalized growth functions

Quasi-domination allows an affine change of radius and an affine change of value, with the
same positive constants in both changes. Mutual quasi-domination gives an equivalence
relation, and the equivalence classes form a partially ordered set. Alternating factorial
stairs give an incomparable pair. For discrete monotone growth functions, extension by
ceiling agrees up to quasi-equivalence with extension by floor.

## References

* C. Löh, *Geometric Group Theory*, lecture notes, summer semester 2022, version of
  July 29, 2022, Definition 5.2.1 and Examples 5.2.2–5.2.3, pp. 129–130.
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>
-/

open scoped NNReal

@[expose] public section

namespace GrowthComparison

/-- A generalized growth function is a nondecreasing map from the nonnegative reals to
 the nonnegative reals. -/
structure GrowthFunction where
  /-- The nondecreasing map that gives the value at each radius. -/
  toOrderHom : ℝ≥0 →o ℝ≥0

instance : CoeFun GrowthFunction (fun _ ↦ ℝ≥0 → ℝ≥0) := ⟨fun f ↦ f.toOrderHom⟩

/-- Every generalized growth function is nondecreasing in its radius. -/
theorem GrowthFunction.monotone (f : GrowthFunction) : Monotone f := f.toOrderHom.monotone

/-- `g` quasi-dominates `f` if positive constants `c` and `b` give the bound
`f r ≤ c * g (c * r + b) + b` at every radius `r`. -/
def QuasiDominated (f g : GrowthFunction) : Prop :=
  ∃ c b : ℝ≥0, 0 < c ∧ 0 < b ∧ ∀ r, f r ≤ c * g (c * r + b) + b

/-- A pointwise upper bound gives quasi-domination. -/
theorem QuasiDominated.of_pointwise_le {f g : GrowthFunction} (h : ∀ r, f r ≤ g r) :
    QuasiDominated f g := by
  refine ⟨1, 1, one_pos, one_pos, fun r ↦ ?_⟩
  have hm : g r ≤ g (r + 1) := g.monotone (le_add_of_nonneg_right zero_le_one)
  simpa only [one_mul] using (h r).trans (hm.trans (le_add_of_nonneg_right zero_le_one))

/-- Quasi-domination is transitive: compose the scales and increase the common additive
constant to cover both resulting shifts. -/
theorem QuasiDominated.trans {f g h : GrowthFunction}
    (hfg : QuasiDominated f g) (hgh : QuasiDominated g h) : QuasiDominated f h := by
  obtain ⟨c, b, hc, hb, h₁⟩ := hfg
  obtain ⟨d, e, hd, he, h₂⟩ := hgh
  let B := (c * e + b) + (d * b + e)
  have hout : c * e + b ≤ B := le_add_of_nonneg_right zero_le
  have hin : d * b + e ≤ B := le_add_of_nonneg_left zero_le
  refine ⟨c * d, B, mul_pos hc hd, lt_of_lt_of_le (by positivity) hout, fun r ↦ ?_⟩
  have hr : d * (c * r + b) + e ≤ (c * d) * r + B := by
    calc
      d * (c * r + b) + e = (c * d) * r + (d * b + e) := by ring
      _ ≤ _ := add_le_add_right hin _
  calc
    f r ≤ c * g (c * r + b) + b := h₁ r
    _ ≤ c * (d * h (d * (c * r + b) + e) + e) + b :=
      add_le_add_left (mul_le_mul_of_nonneg_left (h₂ _) hc.le) _
    _ = (c * d) * h (d * (c * r + b) + e) + (c * e + b) := by ring
    _ ≤ (c * d) * h ((c * d) * r + B) + B :=
      add_le_add (mul_le_mul_of_nonneg_left (h.monotone hr) zero_le) hout

instance : Preorder GrowthFunction where
  le := QuasiDominated
  le_refl _ := QuasiDominated.of_pointwise_le fun _ ↦ le_rfl
  le_trans _ _ _ := QuasiDominated.trans

/-- Two generalized growth functions are quasi-equivalent if each quasi-dominates the other. -/
def QuasiEquivalent (f g : GrowthFunction) : Prop := QuasiDominated f g ∧ QuasiDominated g f

/-- Quasi-equivalence of generalized growth functions is an equivalence relation. -/
theorem quasiEquivalent_equivalence : Equivalence QuasiEquivalent where
  refl f := ⟨le_refl f, le_refl f⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Growth types are quasi-equivalence classes, partially ordered by quasi-domination. -/
abbrev GrowthType := Antisymmetrization GrowthFunction (· ≤ ·)

/-- Send a generalized growth function to its quasi-equivalence class. -/
def growthType (f : GrowthFunction) : GrowthType := toAntisymmetrization (· ≤ ·) f

/-- Comparison of growth types agrees with quasi-domination of representatives. -/
theorem growthType_le_iff (f g : GrowthFunction) :
    growthType f ≤ growthType g ↔ QuasiDominated f g :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Equality of growth types is exactly quasi-equivalence of representatives. -/
theorem growthType_eq_iff (f g : GrowthFunction) :
    growthType f = growthType g ↔ QuasiEquivalent f g :=
  toAntisymmetrization_eq (· ≤ ·) f g

/-- Extend a discrete growth function by evaluating it at the ceiling of the radius. -/
noncomputable def ofNatCeil (f : ℕ →o ℕ) : GrowthFunction :=
  ⟨⟨fun r ↦ f ⌈(r : ℝ)⌉₊, fun _ _ hrs ↦ Nat.cast_le.mpr (f.monotone (Nat.ceil_mono hrs))⟩⟩

/-- Extend a discrete growth function by evaluating it at the floor of the radius. -/
noncomputable def ofNatFloor (f : ℕ →o ℕ) : GrowthFunction :=
  ⟨⟨fun r ↦ f ⌊(r : ℝ)⌋₊, fun _ _ hrs ↦ Nat.cast_le.mpr (f.monotone (Nat.floor_mono hrs))⟩⟩

/-- The ceiling and floor extensions have the same growth type. -/
theorem ofNatCeil_quasiEquivalent_ofNatFloor (f : ℕ →o ℕ) :
    QuasiEquivalent (ofNatCeil f) (ofNatFloor f) := by
  refine ⟨⟨1, 1, one_pos, one_pos, fun r ↦ ?_⟩, QuasiDominated.of_pointwise_le fun r ↦ ?_⟩
  · have h : ⌈(r : ℝ)⌉₊ ≤ ⌊(r : ℝ) + 1⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).2
      exact (Nat.ceil_lt_add_one (R := ℝ) (a := (r : ℝ)) r.2).le
    have hm : ofNatCeil f r ≤ ofNatFloor f (r + 1) := by
      change (f ⌈(r : ℝ)⌉₊ : ℝ≥0) ≤ f ⌊(r : ℝ) + 1⌋₊
      exact_mod_cast f.monotone h
    simpa only [one_mul] using hm.trans (le_add_of_nonneg_right zero_le_one)
  · change (f ⌊(r : ℝ)⌋₊ : ℝ≥0) ≤ f ⌈(r : ℝ)⌉₊
    exact_mod_cast f.monotone (Nat.floor_le_ceil (r : ℝ))

private def stage (n : ℕ) : ℕ := (n + 1).factorial

private theorem stage_mono : Monotone stage :=
  fun _ _ h ↦ Nat.factorial_le (Nat.add_le_add_right h 1)

private def stepValue (p m n : ℕ) : ℕ := if n % 2 = p ∧ stage n ≤ m then stage n else 0

-- At a stage of its parity, a staircase jumps to the new factorial height and
-- stays there until the next stage of that parity.
private noncomputable def staircase (p : ℕ) : GrowthFunction :=
  ⟨⟨fun r ↦ ((Finset.range (⌊(r : ℝ)⌋₊ + 1)).sup (stepValue p ⌊(r : ℝ)⌋₊) : ℕ), by
    intro r s h
    have hfloor : ⌊(r : ℝ)⌋₊ ≤ ⌊(s : ℝ)⌋₊ := Nat.floor_mono h
    apply Nat.cast_le.mpr
    refine Finset.sup_le_iff.mpr fun n hn ↦ ?_
    by_cases test : n % 2 = p ∧ stage n ≤ ⌊(r : ℝ)⌋₊
    · have ht : n % 2 = p ∧ stage n ≤ ⌊(s : ℝ)⌋₊ := ⟨test.1, test.2.trans hfloor⟩
      have hm : n ∈ Finset.range (⌊(s : ℝ)⌋₊ + 1) :=
        Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le (Nat.add_le_add_right hfloor 1))
      simpa only [stepValue, ite_eq_left test, ite_eq_left ht] using
        (Finset.le_sup (f := stepValue p ⌊(s : ℝ)⌋₊) hm)
    · simp [stepValue, test]⟩⟩

private theorem staircase_lower (p n : ℕ) (h : n % 2 = p) :
    (stage n : ℝ≥0) ≤ staircase p (stage n) := by
  change (stage n : ℝ≥0) ≤ ↑((Finset.range (⌊((stage n : ℝ≥0) : ℝ)⌋₊ + 1)).sup
    (stepValue p ⌊((stage n : ℝ≥0) : ℝ)⌋₊))
  simp only [NNReal.coe_natCast, Nat.floor_natCast, Nat.cast_le]
  have hm : n ∈ Finset.range (stage n + 1) := Finset.mem_range.mpr <|
    Nat.lt_succ_of_le ((Nat.le_succ n).trans (Nat.self_le_factorial (n + 1)))
  simpa [stepValue, h] using (Finset.le_sup (f := stepValue p (stage n)) hm)

private theorem staircase_upper (p n : ℕ) (h : (n + 1) % 2 ≠ p)
    (r : ℝ≥0) (hr : r < (stage (n + 2) : ℝ≥0)) : staircase p r ≤ stage n := by
  change (↑((Finset.range (⌊(r : ℝ)⌋₊ + 1)).sup (stepValue p ⌊(r : ℝ)⌋₊)) : ℝ≥0) ≤ _
  apply Nat.cast_le.mpr
  refine Finset.sup_le_iff.mpr fun j _ ↦ ?_
  by_cases ht : j % 2 = p ∧ stage j ≤ ⌊(r : ℝ)⌋₊
  · have hj : j < n + 2 := by
      by_contra! hbad
      have hf : (stage j : ℝ) ≤ (r : ℝ) :=
        (Nat.cast_le.mpr ht.2).trans (Nat.floor_le r.2)
      have hm : (stage (n + 2) : ℝ) ≤ stage j := Nat.cast_le.mpr (stage_mono hbad)
      exact (not_le_of_gt (show (r : ℝ) < (stage (n + 2) : ℝ) by exact_mod_cast hr)) (hm.trans hf)
    have hne : j ≠ n + 1 := fun he ↦ h (he ▸ ht.1)
    simpa only [stepValue, ite_eq_left ht] using stage_mono (show j ≤ n by omega)
  · simp [stepValue, ht]

private theorem affine_lt_stage_succ (c b : ℝ≥0) (n : ℕ) (h : c + b < (n : ℝ≥0) + 2) :
    c * (stage n : ℝ≥0) + b < (stage (n + 1) : ℝ≥0) := by
  have hpos : (0 : ℝ≥0) < stage n := by exact_mod_cast Nat.factorial_pos (n + 1)
  have h₁ : (1 : ℝ≥0) ≤ stage n := by exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (n + 1))
  calc
    c * (stage n : ℝ≥0) + b ≤ (c + b) * stage n := by
      rw [add_mul]
      exact add_le_add_right (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b from zero_le)) _
    _ < ((n : ℝ≥0) + 2) * stage n := mul_lt_mul_of_pos_right h hpos
    _ = (stage (n + 1) : ℝ≥0) := by
      simp only [stage, Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem staircase_not_dominated {p q : ℕ} (hp : p < 2) (hpq : p ≠ q) :
    ¬ QuasiDominated (staircase p) (staircase q) := by
  rintro ⟨c, b, _, _, bound⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((c + b : ℝ≥0) : ℝ)
  let n := 2 * K + (1 - p)
  have hpar : (n + 1) % 2 = p := by dsimp [n]; omega
  have hKn : (K : ℝ≥0) ≤ n := by exact_mod_cast (show K ≤ n by dsimp [n]; omega)
  have hcn : c + b < (n : ℝ≥0) := (show c + b < (K : ℝ≥0) by exact_mod_cast hK).trans_le hKn
  have h₁ : c + b < (n : ℝ≥0) + 2 := hcn.trans_le (le_add_of_nonneg_right zero_le)
  have hnn : (n : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := Nat.cast_le.mpr (Nat.le_succ n)
  have hs : c + b < ((n + 1 : ℕ) : ℝ≥0) + 2 :=
    (hcn.trans_le hnn).trans_le (le_add_of_nonneg_right zero_le)
  have hupper := staircase_upper q n (hpar.trans_ne hpq) _ (affine_lt_stage_succ c b (n + 1) hs)
  have hlo := (staircase_lower p (n + 1) hpar).trans (bound (stage (n + 1)))
  exact (not_le_of_gt (affine_lt_stage_succ c b n h₁))
    (hlo.trans (add_le_add_left (mul_le_mul_of_nonneg_left hupper zero_le) _))

/-- The partial order of generalized growth types is not total. The two witnesses jump
at alternate factorial radii; consecutive factorial heights have unbounded ratio. -/
theorem exists_incomparable_growth_types : ∃ a b : GrowthType, ¬ a ≤ b ∧ ¬ b ≤ a := by
  refine ⟨growthType (staircase 0), growthType (staircase 1), ?_, ?_⟩
  · exact fun h ↦ staircase_not_dominated (by decide : (0 : ℕ) < 2) (by decide : (0 : ℕ) ≠ 1)
      ((growthType_le_iff _ _).mp h)
  · exact fun h ↦ staircase_not_dominated (by decide : (1 : ℕ) < 2) (by decide : (1 : ℕ) ≠ 0)
      ((growthType_le_iff _ _).mp h)

/-- **Quasi-domination and quasi-equivalence of growth functions.** Generalized growth functions are
precisely the nondecreasing maps on the nonnegative reals. For growth functions `f` and `g`, `g`
quasi-dominates `f` if and only if there are `c, b > 0` such that `f(r) ≤ c · g(c · r + b) + b` for
every `r ≥ 0`. Mutual quasi-domination is an equivalence relation; its classes carry the induced
partial order, which is not total. A discrete growth function is assumed nondecreasing, as recorded
by `β : ℕ →o ℕ`; its ceiling and floor extensions are quasi-equivalent.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes,
summer semester 2022, version of July 29, 2022, Definition 5.2.1 and
Examples 5.2.2–5.2.3, pp. 129–130:
<https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>. Example 5.2.3 gives
the ceiling convention for group growth functions. The comparison with the floor extension for
every nondecreasing `β : ℕ → ℕ` is proved by
`GrowthComparison.ofNatCeil_quasiEquivalent_ofNatFloor`, not by the cited example. -/
theorem quasiDomination_and_quasiEquivalence :
    (∀ f : ℝ≥0 → ℝ≥0, Monotone f ↔ ∃ F : GrowthFunction, ⇑F = f) ∧
    (∀ f g : GrowthFunction, QuasiDominated f g ↔
      ∃ c b : ℝ≥0, 0 < c ∧ 0 < b ∧ ∀ r : ℝ≥0, f r ≤ c * g (c * r + b) + b) ∧
    (∀ f g : GrowthFunction, QuasiEquivalent f g ↔
      QuasiDominated f g ∧ QuasiDominated g f) ∧
    Equivalence QuasiEquivalent ∧
    IsPartialOrder GrowthType (· ≤ ·) ∧
    (∀ f g : GrowthFunction, growthType f = growthType g ↔ QuasiEquivalent f g) ∧
    (∀ f g : GrowthFunction, growthType f ≤ growthType g ↔ QuasiDominated f g) ∧
    Function.Surjective growthType ∧
    (∃ a b : GrowthType, ¬ a ≤ b ∧ ¬ b ≤ a) ∧
    (∀ β : ℕ →o ℕ,
      (∀ r : ℝ≥0, ofNatCeil β r = (β ⌈(r : ℝ)⌉₊ : ℝ≥0)) ∧
      (∀ r : ℝ≥0, ofNatFloor β r = (β ⌊(r : ℝ)⌋₊ : ℝ≥0)) ∧
      QuasiEquivalent (ofNatCeil β) (ofNatFloor β)) := by
  refine ⟨fun f ↦ ⟨fun hf ↦ ⟨⟨⟨f, hf⟩⟩, rfl⟩, ?_⟩, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl,
    quasiEquivalent_equivalence, inferInstance, growthType_eq_iff, growthType_le_iff,
    fun a ↦ ⟨ofAntisymmetrization (· ≤ ·) a, toAntisymmetrization_ofAntisymmetrization _ a⟩,
    exists_incomparable_growth_types,
    fun β ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, ofNatCeil_quasiEquivalent_ofNatFloor β⟩⟩
  rintro ⟨F, rfl⟩
  exact F.monotone

end GrowthComparison
