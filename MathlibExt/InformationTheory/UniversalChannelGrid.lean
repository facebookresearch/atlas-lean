/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Probability.TotalVariationDistancePMF
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.InformationTheory.TotalVariationProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace InformationTheory

open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker
open MathlibExt.InformationTheory.TotalVariationProduct

private theorem grid_atom_le_one {Y : Type*} (p : PMF Y) (y : Y) :
    (p y).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p y)

private noncomputable def channel_bin {Y : Type*} (K : ℕ) (p : PMF Y) (y : Y) :
    Fin (K + 1) :=
  ⟨⌊(K : ℝ) * (p y).toReal⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (grid_atom_le_one p y) (Nat.cast_nonneg K)⟩

private theorem same_bin_close {Y : Type*} {K : ℕ} (hK : 0 < K)
    {p q : PMF Y} {y : Y} (h : channel_bin K p y = channel_bin K q y) :
    |(p y).toReal - (q y).toReal| ≤ 1 / (K : ℝ) := by
  let a := (p y).toReal
  let b := (q y).toReal
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have he : ⌊(K : ℝ) * a⌋₊ = ⌊(K : ℝ) * b⌋₊ := congrArg Fin.val h
  have ha₀ := Nat.floor_le (mul_nonneg hk.le (show 0 ≤ a from ENNReal.toReal_nonneg))
  have hb₀ := Nat.floor_le (mul_nonneg hk.le (show 0 ≤ b from ENNReal.toReal_nonneg))
  have ha₁ := Nat.lt_floor_add_one ((K : ℝ) * a)
  have hb₁ := Nat.lt_floor_add_one ((K : ℝ) * b)
  rw [he] at ha₀ ha₁
  have hs : |(K : ℝ) * a - (K : ℝ) * b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [ha₀, hb₀, ha₁, hb₁]
  change |a - b| ≤ 1 / (K : ℝ)
  apply (le_div_iff₀ hk).mpr
  calc
    |a - b| * (K : ℝ) = |(a - b) * (K : ℝ)| := by rw [abs_mul, abs_of_pos hk]
    _ = |(K : ℝ) * a - (K : ℝ) * b| := by congr 1; ring
    _ ≤ 1 := hs

private theorem row_tv_le {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p q : PMF Y} {d : ℝ}
    (h : ∀ y, |(p y).toReal - (q y).toReal| ≤ d) :
    totalVariationDist p.toMeasure q.toMeasure ≤ (Fintype.card Y : ℝ) * d / 2 := by
  have he := (tvDist_toMeasure_eq_tsum_abs_sub p q).2
  rw [tvDist_eq_two_mul_totalVariationDist, tsum_fintype] at he
  have hs : (∑ y, |(p y).toReal - (q y).toReal|) ≤ (Fintype.card Y : ℝ) * d := by
    calc
      _ ≤ ∑ _y : Y, d := Finset.sum_le_sum fun y _ => h y
      _ = _ := by simp [nsmul_eq_mul]
  linarith

/-- **An in-family finite grid for universal channel coding.**
Let $X,Y$ be finite alphabets, let $F$ be a set of discrete memoryless channels from $X$ to
$Y$, each assigning a probability distribution on $Y$ to every input letter, and let $K>0$ be
an integer; $F$, $X$ and $Y$ may be empty. Then there is a finite subset $S$ of $F$ with at
most $(K+1)^{|X||Y|}$ elements (empty when $F$ is) such that every $W$ in $F$ has a
representative $V$ in $S$ with the following property. For every blocklength $n\ge0$, every
input word $x$ of length $n$ and every set $E$ of output words of length $n$, the
probabilities of $E$ under the product laws $\prod_i W(x_i)$ and $\prod_i V(x_i)$ differ by at
most $n|Y|/(2K)$. The same representative serves every blocklength, input word and event; at
$n=0$ both laws are the point mass on the empty word.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part IV, Exercise IV.8(b), p. 462. The exercise asks for universal codes
and suggests discretizing the stochastic matrices. The explicit in-family
covering count and finite-block event bound are proved here; this is the
discretization step, not the entire coding theorem.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem universal_channel_grid {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (F : Set (X → PMF Y)) (K : ℕ) (hK : 0 < K) :
    ∃ S : Finset (X → PMF Y),
      (∀ V ∈ S, V ∈ F) ∧
      S.card ≤ (K + 1) ^ (Fintype.card X * Fintype.card Y) ∧
      ∀ W ∈ F, ∃ V ∈ S, ∀ (n : ℕ) (x : Fin n → X) (E : Set (Fin n → Y)),
        |(Measure.pi (fun i => (W (x i)).toMeasure)).real E -
          (Measure.pi (fun i => (V (x i)).toMeasure)).real E| ≤
          (n : ℝ) * ((Fintype.card Y : ℝ) * (1 / (K : ℝ)) / 2) := by
  classical
  let Key := (X × Y) → Fin (K + 1)
  let key (W : X → PMF Y) : Key := fun xy => channel_bin K (W xy.1) xy.2
  let Hit := {k : Key // ∃ W ∈ F, key W = k}
  let _ : Fintype Hit := Fintype.ofFinite _
  let rep (i : Hit) : X → PMF Y := Classical.choose i.property
  have spec (i : Hit) : rep i ∈ F ∧ key (rep i) = i.val := Classical.choose_spec i.property
  let S := Finset.univ.image rep
  have count : Fintype.card Hit ≤ Fintype.card Key :=
    Fintype.card_le_of_injective (fun i : Hit => i.val) Subtype.val_injective
  refine ⟨S, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    exact (spec i).1
  · calc
      S.card ≤ (Finset.univ : Finset Hit).card := Finset.card_image_le
      _ = Fintype.card Hit := Finset.card_univ
      _ ≤ Fintype.card Key := count
      _ = _ := by simp [Key, Fintype.card_prod]
  · intro W hW
    let k : Hit := ⟨key W, W, hW, rfl⟩
    refine ⟨rep k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
    have hkey : key W = key (rep k) := (spec k).2.symm
    have hrow (x : X) :
        totalVariationDist (W x).toMeasure ((rep k) x).toMeasure ≤
          (Fintype.card Y : ℝ) * (1 / (K : ℝ)) / 2 := by
      apply row_tv_le
      intro y
      exact same_bin_close hK (congrFun hkey (x, y))
    intro n x E
    let μ (i : Fin n) := (W (x i)).toMeasure
    let ν (i : Fin n) := ((rep k) (x i)).toMeasure
    have hE : MeasurableSet E := E.toFinite.measurableSet
    calc
      |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤
          totalVariationDist (Measure.pi μ) (Measure.pi ν) :=
        abs_sub_le_totalVariationDist hE
      _ ≤ ∑ i, totalVariationDist (μ i) (ν i) := totalVariationDist_pi_le μ ν
      _ ≤ ∑ _i : Fin n, (Fintype.card Y : ℝ) * (1 / (K : ℝ)) / 2 :=
        Finset.sum_le_sum fun i _ => hrow (x i)
      _ = _ := by simp [nsmul_eq_mul]

end InformationTheory
