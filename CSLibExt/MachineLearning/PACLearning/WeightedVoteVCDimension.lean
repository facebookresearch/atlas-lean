/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.PACLearning.NetworkGrowth
import CSLibExt.MachineLearning.PACLearning.VectorGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # VC dimension of weighted votes

The class of weighted votes over a binary base class, its trace-growth
comparison against homogeneous linear thresholds, and the explicit finite
VC dimension bound.

A vote classifier is determined by exactly `T` base hypotheses (possibly
repeated) together with arbitrary real weights, fixed for the entire
classifier. Labels are encoded as `true = +1` and `false = -1` before
summing; the classifier predicts `true` exactly when the weighted sum is
strictly positive, and `false` otherwise. In particular score zero predicts
`false`. This tie convention is a representation choice made here.

There is no intercept term, no majority-only restriction, and no
independence or measure assumption. The domain is arbitrary and the base
class is a native binary `ConceptClass`, not necessarily finite.

The growth comparison bounds the number of vote patterns on `m` sample
points by the base growth at `m` to the power `T` times the growth of
homogeneous linear thresholds in `T` real coordinates at `m`. Repeated
feature vectors on a sample are allowed; the comparison does not assume
the map to `T`-dimensional feature space is injective. The homogeneous
threshold class below has no bias term and is distinct from affine
halfspaces (whose VC dimension is `T + 1`).

With `d` the finite VC dimension of the base class and `3 ≤ d`, `3 ≤ T`,
the vote class has finite VC dimension and its VC dimension (cast to `ℝ`)
is at most `T * (d + 1) * (3 * log (T * (d + 1)) + 2)` with the natural
logarithm. Finiteness is part of the conclusion: the `Nat.sSup`-based
`vcDim` numeral alone is vacuous for unbounded classes.

## Main definitions

- `weightedVoteClass`: votes over a base class with `T` voters.
- `homogeneousHalfspaceClass`: homogeneous linear thresholds in `T`
  coordinates, used only for the growth comparison.

## Main statements

- `growthFunction_weightedVote_le`: trace-growth comparison.
- `vcDim_weightedVote_le`: finite VC dimension and explicit bound.

## References

* Shai Shalev-Shwartz and Shai Ben-David, *Understanding Machine Learning:
  From Theory to Algorithms*, Cambridge University Press, 2014, equation
  (10.4) (printed p. 137) and Lemma 10.3 (printed p. 139). The vote
  definition and the VC dimension bound are attributed to this source; the
  growth inequality formalizes its counting step.

Padding a feature set to `m` points needs only `0 < T` (the constant maps
`ℕ → (Fin T → ℝ)` supply arbitrarily many distinct feature vectors); the
theorems state `3 ≤ T`, the source regime for these statements.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The class of weighted votes over base class `B` with exactly `T` voters.

A classifier is given by weights `w : Fin T → ℝ` (arbitrary reals, including
negative and zero) and hypotheses `h : Fin T → α → Bool` with each `h t ∈ B`
(possibly repeated), both fixed for the entire classifier. On input `x` the
score is `∑ t, w t * v t` where `v t = +1` if `h t x = true` and `-1`
otherwise; the classifier outputs `true` iff `0 < score`, hence `false` on
ties. No intercept term. -/
noncomputable def weightedVoteClass {α : Type*} (B : ConceptClass α Bool) (T : ℕ) :
    ConceptClass α Bool :=
  {c | ∃ (w : Fin T → ℝ) (h : Fin T → α → Bool), (∀ t, h t ∈ B) ∧
    c = fun x => decide (0 < ∑ t, w t * (if h t x then (1 : ℝ) else (-1)))}

/-- Homogeneous linear thresholds in `T` real coordinates, without bias.

Each concept is `z ↦ decide (0 < ∑ t, w t * z t)` for some fixed weight vector
`w`. This is the threshold family used by the growth comparison; it is not
the affine halfspace class. -/
noncomputable def homogeneousHalfspaceClass (T : ℕ) :
    ConceptClass (Fin T → ℝ) Bool :=
  {c | ∃ w : Fin T → ℝ, c = fun z => decide (0 < ∑ t, w t * z t)}

/-- Signed feature vectors of a tuple labeling: the `±1` embedding of
`u : s → (Fin T → Bool)` into `Fin T → ℝ`, as a finite set. -/
private noncomputable def tupleFeatures {α : Type*} {T : ℕ} (s : Finset α)
    (u : s → (Fin T → Bool)) : Finset (Fin T → ℝ) :=
  Finset.univ.image fun x : s => fun t' : Fin T => if u x t' then (1 : ℝ) else (-1)

/-- The feature space `Fin T → ℝ` contains an `m`-set as soon as `0 < T`,
via the constant maps. -/
private theorem exists_featureSample (T : ℕ) (hT : 0 < T) (m : ℕ) :
    ∃ s0 : Finset (Fin T → ℝ), s0.card = m := by
  classical
  obtain ⟨t0⟩ := Fin.pos_iff_nonempty.mp hT
  have hinj : Function.Injective (fun n : ℕ => fun _ : Fin T => (n : ℝ)) := by
    intro a b hab
    exact Nat.cast_injective (congrFun hab t0)
  refine ⟨(Finset.range m).image (fun n : ℕ => fun _ : Fin T => (n : ℝ)), ?_⟩
  exact (Finset.card_image_of_injective _ hinj).trans (Finset.card_range m)

/-- Vector-valued form of the growth comparison. On a sample, each vote
trace is determined by its `T`-tuple of base traces together with the
threshold trace on the signed feature image; the feature map need not be
injective. The base class may be infinite. -/
private theorem growthFunctionVec_weightedVote_le {α : Type*} (B : ConceptClass α Bool)
    (T m : ℕ) (hT : 3 ≤ T) :
    growthFunctionVec (weightedVoteClass B T) m ≤
      (growthFunctionVec B m) ^ T * growthFunctionVec (homogeneousHalfspaceClass T) m := by
  classical
  have hcard : ∀ s : Finset α, s.card = m →
      (traceSetVec (weightedVoteClass B T) s).card ≤
        (growthFunctionVec B m) ^ T * growthFunctionVec (homogeneousHalfspaceClass T) m := by
    intro s hs
    have hwit : ∀ t : ↥(traceSetVec (weightedVoteClass B T) s),
        ∃ h : Fin T → α → Bool, (∀ t', h t' ∈ B) ∧ ∃ w : Fin T → ℝ,
          ∀ x : s, t.val x = decide (0 < ∑ t', w t' * (if h t' ↑x then (1 : ℝ) else (-1))) := by
      intro t
      obtain ⟨c, hc, hcu⟩ := mem_traceSetVec.mp t.property
      obtain ⟨w, h, hmem, rfl⟩ := hc
      exact ⟨h, hmem, w, fun x => hcu x⟩
    choose h hmem using hwit
    have hwit₂ : ∀ t : ↥(traceSetVec (weightedVoteClass B T) s),
        ∃ w : Fin T → ℝ, ∀ x : s,
          t.val x = decide (0 < ∑ t', w t' * (if h t t' ↑x then (1 : ℝ) else (-1))) :=
      fun t => (hmem t).2
    choose w hvote using hwit₂
    have hmem' : ∀ (t : ↥(traceSetVec (weightedVoteClass B T) s)) (t' : Fin T),
        h t t' ∈ B :=
      fun t => (hmem t).1
    have hmemU : ∀ t : ↥(traceSetVec (weightedVoteClass B T) s),
        (fun x : s => fun t' : Fin T => h t t' ↑x) ∈
          traceSetVec (piClass fun _ : Fin T => B) s := by
      intro t
      rw [mem_traceSetVec]
      exact ⟨fun x t' => h t t' x, fun t' => hmem' t t', fun x => rfl⟩
    have hmemV : ∀ t : ↥(traceSetVec (weightedVoteClass B T) s),
        (fun y : ↥(tupleFeatures s (fun x : s => fun t' : Fin T => h t t' ↑x)) =>
          decide (0 < ∑ t', w t t' * y.val t')) ∈
          traceSetVec (homogeneousHalfspaceClass T)
            (tupleFeatures s (fun x : s => fun t' : Fin T => h t t' ↑x)) := by
      intro t
      rw [mem_traceSetVec]
      refine ⟨fun z => decide (0 < ∑ t', w t t' * z t'), ⟨w t, rfl⟩, fun y => rfl⟩
    have hdec : ∀ t : ↥(traceSetVec (weightedVoteClass B T) s),
        ∀ v : Σ u : ↥(traceSetVec (piClass fun _ : Fin T => B) s),
          ↥(traceSetVec (homogeneousHalfspaceClass T) (tupleFeatures s u.val)),
        v = (⟨⟨fun x : s => fun t' : Fin T => h t t' ↑x, hmemU t⟩,
          ⟨fun y : ↥(tupleFeatures s (fun x : s => fun t' : Fin T => h t t' ↑x)) =>
            decide (0 < ∑ t', w t t' * y.val t'), hmemV t⟩⟩ :
          Σ u : ↥(traceSetVec (piClass fun _ : Fin T => B) s),
            ↥(traceSetVec (homogeneousHalfspaceClass T) (tupleFeatures s u.val))) →
        (fun x : s => v.2.val ⟨fun t' : Fin T => if v.1.val x t' then (1 : ℝ) else (-1),
          Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩) = t.val := by
      intro t v hv
      subst hv
      funext x
      change decide (0 < ∑ t', w t t' * (if h t t' ↑x then (1 : ℝ) else (-1))) = t.val x
      exact (hvote t x).symm
    have hinj : Function.Injective
        (fun t : ↥(traceSetVec (weightedVoteClass B T) s) =>
          (⟨⟨fun x : s => fun t' : Fin T => h t t' ↑x, hmemU t⟩,
            ⟨fun y : ↥(tupleFeatures s (fun x : s => fun t' : Fin T => h t t' ↑x)) =>
              decide (0 < ∑ t', w t t' * y.val t'), hmemV t⟩⟩ :
            Σ u : ↥(traceSetVec (piClass fun _ : Fin T => B) s),
              ↥(traceSetVec (homogeneousHalfspaceClass T) (tupleFeatures s u.val)))) := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
      have e1 := hdec ⟨t₁, ht₁⟩ _ rfl
      have e2 := hdec ⟨t₂, ht₂⟩ _ h
      exact Subtype.ext (e1.symm.trans e2)
    have hkm : ∀ u : ↥(traceSetVec (piClass fun _ : Fin T => B) s),
        Fintype.card ↥(traceSetVec (homogeneousHalfspaceClass T) (tupleFeatures s u.val)) ≤
          growthFunctionVec (homogeneousHalfspaceClass T) m := by
      intro u
      rw [Fintype.card_coe]
      have hle := traceSetVec_card_le_growthFunctionVec (homogeneousHalfspaceClass T)
        (tupleFeatures s u.val)
      have h1 : (tupleFeatures s u.val).card ≤ s.card := by
        have himg := Finset.card_image_le (s := (Finset.univ : Finset s))
          (f := fun x : s => fun t' : Fin T => if u.val x t' then (1 : ℝ) else (-1))
        have huniv : (Finset.univ : Finset s).card = s.card := by
          rw [Finset.card_univ, Fintype.card_coe]
        unfold tupleFeatures
        exact himg.trans huniv.le
      have hcardm : (tupleFeatures s u.val).card ≤ m := by
        rw [hs] at h1
        exact h1
      have hex : ∃ s0 : Finset (Fin T → ℝ), s0.card = m :=
        exists_featureSample T (lt_of_lt_of_le (by norm_num) hT) m
      have hmono := growthFunctionVec_mono (C := homogeneousHalfspaceClass T) hcardm hex
      exact hle.trans hmono
    have hinj₂ : Function.Injective
        (fun v : Σ u : ↥(traceSetVec (piClass fun _ : Fin T => B) s),
          ↥(traceSetVec (homogeneousHalfspaceClass T) (tupleFeatures s u.val)) =>
          (Fin.castLE (hkm v.1) ((Fintype.equivFin _) v.2), v.1)) := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨houter, h1⟩ := h
      subst h1
      have h3 := Fin.castLE_injective (hkm u₁) houter
      have hv := (Fintype.equivFin _).injective h3
      subst hv
      rfl
    have hle := Fintype.card_le_of_injective _ (hinj₂.comp hinj)
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hle
    have hU : (traceSetVec (piClass fun _ : Fin T => B) s).card ≤
        (growthFunctionVec B m) ^ T := by
      have h1 := traceSetVec_card_le_growthFunctionVec (piClass fun _ : Fin T => B) s
      rw [hs] at h1
      have h2 := growthFunctionVec_pi_le (fun _ : Fin T => B) m
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      exact h1.trans h2
    calc (traceSetVec (weightedVoteClass B T) s).card
        ≤ growthFunctionVec (homogeneousHalfspaceClass T) m *
          (traceSetVec (piClass fun _ : Fin T => B) s).card := hle
      _ = (traceSetVec (piClass fun _ : Fin T => B) s).card *
          growthFunctionVec (homogeneousHalfspaceClass T) m := mul_comm _ _
      _ ≤ (growthFunctionVec B m) ^ T * growthFunctionVec (homogeneousHalfspaceClass T) m :=
          Nat.mul_le_mul hU le_rfl
  unfold growthFunctionVec
  apply csSup_le'
  rintro k ⟨t, ht, rfl⟩
  rw [← traceSetVec_card_eq_tracesCard]
  exact hcard t ht

/-- No `(T + 1)`-set is shattered by homogeneous thresholds: `T + 1`
vectors in `T` coordinates are linearly dependent, and labeling by the
sign of a dependence (normalized to have a positive coefficient)
contradicts any realizing normal. -/
private theorem homogeneousHalfspace_not_shatter_succ (T : ℕ) (s : Finset (Fin T → ℝ))
    (hs : s.card = T + 1) : ¬ SetShatters (homogeneousHalfspaceClass T) ↑s := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun x : s => (x.val : Fin T → ℝ)) := by
    intro hind
    have hle := LinearIndependent.fintype_card_le_finrank hind
    rw [Module.finrank_pi, Fintype.card_coe, hs, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hsum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hsum' : (∑ i, c i • (i.val : Fin T → ℝ)) = 0 := hsum
  have hnorm : ∃ d : s → ℝ, (∑ i, d i • (i.val : Fin T → ℝ)) = 0 ∧ ∃ x₁, 0 < d x₁ := by
    by_cases hpos : ∃ x, 0 < c x
    · exact ⟨c, hsum', hpos⟩
    · have hle : ∀ x, c x ≤ 0 := fun x => le_of_not_gt (fun hx => hpos ⟨x, hx⟩)
      have hlt : c x₀ < 0 := lt_of_le_of_ne (hle x₀) hx₀
      refine ⟨-c, ?_, x₀, ?_⟩
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum', neg_zero]
      · simpa using neg_pos.mpr hlt
  obtain ⟨d, hdsum, x₁, hx₁pos⟩ := hnorm
  set W' : Set (Fin T → ℝ) := Subtype.val '' {x : s | 0 < d x} with hW'def
  have hW'mem : ∀ x : s, (x.val ∈ W' ↔ 0 < d x) := by
    intro x
    rw [hW'def]
    constructor
    · rintro ⟨y, hy, hyx⟩
      simp only [Set.mem_ofPred_eq] at hy
      have heq : y = x := Subtype.ext hyx
      subst heq
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  intro hshat
  have hsub : W' ⊆ ↑s := by
    intro z hz
    rw [hW'def] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact Finset.mem_coe.mpr x.property
  obtain ⟨c', hcmem, hceq⟩ := hshat W' hsub
  obtain ⟨w, rfl⟩ := hcmem
  have key : ∀ x : s, (0 < ∑ t, w t * x.val t) ↔ 0 < d x := by
    intro x
    have hiff := Set.ext_iff.mp hceq x.val
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq, Finset.mem_coe] at hiff
    rw [hW'mem x] at hiff
    constructor
    · intro h
      exact hiff.mp ⟨h, x.property⟩
    · intro h
      exact (hiff.mpr h).1
  have hS0 : ∑ x : s, d x * (∑ t, w t * x.val t) = 0 := by
    have hcoord : ∀ t : Fin T, ∑ x : s, d x * x.val t = 0 := by
      intro t
      have h := congrArg (fun v : Fin T → ℝ => v t) hdsum
      simpa [Finset.sum_apply] using h
    calc ∑ x : s, d x * (∑ t, w t * x.val t)
        = ∑ x : s, ∑ t, d x * (w t * x.val t) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = ∑ t, ∑ x : s, d x * (w t * x.val t) := Finset.sum_comm
      _ = ∑ t, w t * (∑ x : s, d x * x.val t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = ∑ t, w t * 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hcoord t]
      _ = 0 := by simp
  have hSpos : 0 < ∑ x : s, d x * (∑ t, w t * x.val t) := by
    apply Finset.sum_pos'
    · intro x _
      by_cases hx : 0 < d x
      · have hsx : 0 < ∑ t, w t * x.val t := (key x).mpr hx
        exact (mul_pos hx hsx).le
      · have hdx : d x ≤ 0 := le_of_not_gt hx
        have hsx : (∑ t, w t * x.val t) ≤ 0 :=
          le_of_not_gt (fun h => hx ((key x).mp h))
        exact mul_nonneg_of_nonpos_of_nonpos hdx hsx
    · exact ⟨x₁, Finset.mem_univ x₁, mul_pos hx₁pos ((key x₁).mpr hx₁pos)⟩
  rw [hS0] at hSpos
  exact lt_irrefl 0 hSpos

/-- Every set shattered by homogeneous thresholds has at most `T` points. -/
private theorem card_le_of_shatters_homogeneous (T : ℕ) (W : Finset (Fin T → ℝ))
    (hW : SetShatters (homogeneousHalfspaceClass T) ↑W) : W.card ≤ T := by
  by_contra hcon
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (show T + 1 ≤ W.card by omega)
  exact homogeneousHalfspace_not_shatter_succ T t htcard
    (hW.subset (Finset.coe_subset.mpr htsub))

/-- Homogeneous thresholds have VC dimension at most `T`. -/
private theorem vcDim_homogeneousHalfspace_le (T : ℕ) :
    vcDim (homogeneousHalfspaceClass T) ≤ T := by
  unfold vcDim
  apply csSup_le'
  rintro n ⟨W, hWcard, hWshat⟩
  rw [← hWcard]
  exact card_le_of_shatters_homogeneous T W hWshat

/-- Homogeneous thresholds have finite VC dimension. -/
private theorem hasFiniteVCDim_homogeneousHalfspace (T : ℕ) :
    HasFiniteVCDim (homogeneousHalfspaceClass T) :=
  hasFiniteVCDim_iff.mpr ⟨T, card_le_of_shatters_homogeneous T⟩

/-- Sauer closed form for homogeneous thresholds, widened to radius `T`. -/
private theorem growthFunction_homogeneous_le_exp (T m : ℕ) (hT1 : 1 ≤ T) (hTm : T ≤ m) :
    (growthFunction (homogeneousHalfspaceClass T) m : ℝ) ≤
      (Real.exp 1 * (m : ℝ) / (T : ℝ)) ^ T := by
  have hH := hasFiniteVCDim_homogeneousHalfspace T
  have hM1 := growthFunction_le_sum (homogeneousHalfspaceClass T) m hH
  have hcast : (growthFunction (homogeneousHalfspaceClass T) m : ℝ) ≤
      ((∑ k ∈ Finset.Iic (vcDim (homogeneousHalfspaceClass T)), m.choose k : ℕ) : ℝ) := by
    exact_mod_cast hM1
  rw [Nat.cast_sum] at hcast
  have hle : vcDim (homogeneousHalfspaceClass T) ≤ T := vcDim_homogeneousHalfspace_le T
  have hsum : (∑ k ∈ Finset.Iic (vcDim (homogeneousHalfspaceClass T)), (m.choose k : ℝ)) ≤
      ∑ k ∈ Finset.Iic T, (m.choose k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hle)
      (fun _ _ _ => Nat.cast_nonneg _)
  have hsum2 : (∑ k ∈ Finset.Iic T, (m.choose k : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (T : ℝ)) ^ T := by
    rw [← Nat.range_succ_eq_Iic]
    exact Real.sum_choose_le_exp_mul_div_pow hT1 hTm
  exact hcast.trans (hsum.trans hsum2)

/-- `2 / 3 ≤ log 2`, via `exp 2 ≤ 8` and `log 8 = 3 * log 2`. -/
private theorem log_two_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp 2 ≤ 8 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [heq]
    have h8 : (2.7182818286 : ℝ) ^ 2 < 8 := by norm_num
    have hsq : Real.exp 1 * Real.exp 1 = (Real.exp 1) ^ 2 := by ring
    rw [hsq]
    exact h.trans h8.le
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ≤ Real.log 8 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  rw [hlog8] at h2
  linarith

/-- `log 3 ≤ 5 / 3`, via `3 ≤ exp (5 / 3)`. -/
private theorem log_three_le : Real.log 3 ≤ 5 / 3 := by
  have hexp : (3 : ℝ) ≤ Real.exp (5 / 3) := by
    have h1 : (1 : ℝ) + 2 / 3 = 5 / 3 := by norm_num
    have h2 : Real.exp (5 / 3) = Real.exp 1 * Real.exp (2 / 3) := by
      rw [← h1, Real.exp_add]
    rw [h2]
    nlinarith [Real.exp_one_gt_d9, Real.add_one_le_exp (2 / 3 : ℝ),
      Real.exp_pos (2 / 3 : ℝ), Real.exp_pos (1 : ℝ)]
  have hle : Real.log 3 ≤ Real.log (Real.exp (5 / 3)) :=
    Real.log_le_log (by norm_num) hexp
  rw [Real.log_exp] at hle
  exact hle

/-- The Sauer product is at most `m ^ L`: the `e ^ L` cancels against
`d ^ (d * T) * T ^ T` since `d, T ≥ 3 > e`. -/
private theorem exp_cancel (m d T : ℕ) (hd3 : 3 ≤ d) (hT3 : 3 ≤ T) (hm1 : 1 ≤ m) :
    ((Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d) ^ T * (Real.exp 1 * (m : ℝ) / (T : ℝ)) ^ T ≤
      (m : ℝ) ^ (T * (d + 1)) := by
  have hE3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hTR : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hd0 : (0 : ℝ) < d := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hT0 : (0 : ℝ) < T := by
    have h : 0 < T := by omega
    exact_mod_cast h
  have hE1 : (Real.exp 1) ^ (d * T) ≤ (d : ℝ) ^ (d * T) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (hE3.trans hdR) _
  have hE2 : (Real.exp 1) ^ T ≤ (T : ℝ) ^ T :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (hE3.trans hTR) _
  have hDpos : (0 : ℝ) < (d : ℝ) ^ (d * T) * (T : ℝ) ^ T :=
    mul_pos (pow_pos hd0 _) (pow_pos hT0 _)
  have hED : (Real.exp 1) ^ (T * (d + 1)) ≤ (d : ℝ) ^ (d * T) * (T : ℝ) ^ T := by
    have hexp : (Real.exp 1) ^ (T * (d + 1)) =
        (Real.exp 1) ^ (d * T) * (Real.exp 1) ^ T := by
      rw [← pow_add, show d * T + T = T * (d + 1) by ring]
    rw [hexp]
    exact mul_le_mul hE1 hE2 (pow_nonneg (Real.exp_pos 1).le _)
      (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← pow_mul, div_pow, div_pow, div_mul_div_comm, ← pow_add]
  have hL : d * T + T = T * (d + 1) := by ring
  rw [hL, mul_pow, div_le_iff₀ hDpos]
  have h := mul_le_mul_of_nonneg_right hED
    (pow_nonneg (Nat.cast_nonneg m) (T * (d + 1)))
  rwa [mul_comm ((d : ℝ) ^ (d * T) * (T : ℝ) ^ T)] at h

/-- Real inversion: `2 ^ m ≤ m ^ L` forces `m ≤ L * (3 * log L + 2)`,
via the tangent estimate for `log` at `3 * L`. -/
private theorem invert_two_pow_le (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (h : (2 : ℝ) ^ m ≤ (m : ℝ) ^ L) :
    (m : ℝ) ≤ (L : ℝ) * (3 * Real.log (L : ℝ) + 2) := by
  have hm0 : 0 < m := by omega
  have hL0 : 0 < L := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  have hlog : (m : ℝ) * Real.log 2 ≤ (L : ℝ) * Real.log m := by
    have h2pos : (0 : ℝ) < 2 ^ m := by positivity
    have hmpos : (0 : ℝ) < (m : ℝ) ^ L := pow_pos hmR L
    have hle := Real.log_le_log h2pos h
    rwa [Real.log_pow, Real.log_pow] at hle
  have h3L : (0 : ℝ) < 3 * (L : ℝ) := mul_pos (by norm_num) hLR
  have htan : Real.log (m : ℝ) ≤ Real.log (3 * (L : ℝ)) + (m : ℝ) / (3 * (L : ℝ)) - 1 := by
    have hpos : (0 : ℝ) < (m : ℝ) / (3 * (L : ℝ)) := div_pos hmR h3L
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (ne_of_gt hmR) (ne_of_gt h3L)] at hle
    linarith
  have hstep : (m : ℝ) * Real.log 2 ≤
      (L : ℝ) * (Real.log (3 * (L : ℝ)) + (m : ℝ) / (3 * (L : ℝ)) - 1) :=
    hlog.trans (mul_le_mul_of_nonneg_left htan hLR.le)
  have hfrac : (L : ℝ) * ((m : ℝ) / (3 * (L : ℝ))) = (m : ℝ) / 3 := by
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLR
    have h3Lne : (3 : ℝ) * (L : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hLne
    field_simp
  have hmain : (m : ℝ) / 3 ≤ (L : ℝ) * (Real.log (3 * (L : ℝ)) - 1) := by
    have h2 : (m : ℝ) * (2 / 3) ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left log_two_ge hmR.le
    have hexpand : (L : ℝ) * (Real.log (3 * (L : ℝ)) + (m : ℝ) / (3 * (L : ℝ)) - 1) =
        (L : ℝ) * (Real.log (3 * (L : ℝ)) - 1) + (m : ℝ) / 3 := by
      calc (L : ℝ) * (Real.log (3 * (L : ℝ)) + (m : ℝ) / (3 * (L : ℝ)) - 1)
          = (L : ℝ) * Real.log (3 * (L : ℝ)) + (L : ℝ) * ((m : ℝ) / (3 * (L : ℝ))) - L := by
            ring
        _ = (L : ℝ) * Real.log (3 * (L : ℝ)) + (m : ℝ) / 3 - L := by rw [hfrac]
        _ = (L : ℝ) * (Real.log (3 * (L : ℝ)) - 1) + (m : ℝ) / 3 := by ring
    rw [hexpand] at hstep
    have h := h2.trans hstep
    linarith
  have hln3L : Real.log (3 * (L : ℝ)) = Real.log 3 + Real.log (L : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hLR)
  have hm3X : (m : ℝ) ≤ 3 * ((L : ℝ) * (Real.log (3 * (L : ℝ)) - 1)) := by
    linarith [hmain]
  rw [hln3L] at hm3X
  have hlog3 : Real.log 3 + Real.log (L : ℝ) - 1 ≤ 5 / 3 + Real.log (L : ℝ) - 1 := by
    linarith [log_three_le]
  have hmono : 3 * ((L : ℝ) * (Real.log 3 + Real.log (L : ℝ) - 1)) ≤
      3 * ((L : ℝ) * (5 / 3 + Real.log (L : ℝ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hlog3 hLR.le
  have heq : 3 * ((L : ℝ) * (5 / 3 + Real.log (L : ℝ) - 1)) =
      (L : ℝ) * (3 * Real.log (L : ℝ) + 2) := by ring
  rw [heq] at hmono
  exact hm3X.trans hmono

/-- Trace-growth comparison for weighted votes.

For `m` sample points, the number of vote patterns is bounded by the base
growth at `m` to the power `T` times the growth of homogeneous linear
thresholds in `T` coordinates at `m`. Padding needs only `0 < T` to supply
`m` distinct feature vectors; the hypothesis `3 ≤ T` is the source regime
for this statement. Repeated feature vectors on the sample are allowed. -/
theorem growthFunction_weightedVote_le {α : Type*} (B : ConceptClass α Bool)
    (T m : ℕ) (hT : 3 ≤ T) :
    growthFunction (weightedVoteClass B T) m ≤
      (growthFunction B m) ^ T * growthFunction (homogeneousHalfspaceClass T) m := by
  have h := growthFunctionVec_weightedVote_le B T m hT
  simp only [growthFunctionVec_bool_eq] at h
  exact h

/-- Weighted votes over a finite-VC base class have finite VC dimension with
an explicit bound.

With `d = vcDim B`, `3 ≤ d` and `3 ≤ T`, the vote class has finite VC
dimension and `(vcDim (weightedVoteClass B T) : ℝ) ≤ T * (d + 1) * (3 * log
(T * (d + 1)) + 2)` with the natural logarithm. -/
theorem vcDim_weightedVote_le {α : Type*} (B : ConceptClass α Bool) (T d : ℕ)
    (hB : HasFiniteVCDim B) (hd : vcDim B = d) (hd3 : 3 ≤ d) (hT : 3 ≤ T) :
    HasFiniteVCDim (weightedVoteClass B T) ∧
      (vcDim (weightedVoteClass B T) : ℝ) ≤
        ((T * (d + 1) : ℕ) : ℝ) *
          (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) := by
  classical
  have hper : ∀ W : Finset α, SetShatters (weightedVoteClass B T) ↑W →
      (W.card : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) *
        (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) := by
    intro W hW
    have h2m : 2 ^ W.card ≤ (growthFunction B W.card) ^ T *
        growthFunction (homogeneousHalfspaceClass T) W.card := by
      have hshat := setShatters_iff_card_traceFamily.mp hW
      have hle := traceFamily_card_le_growthFunction (weightedVoteClass B T) W
      have hgw := growthFunction_weightedVote_le B T W.card hT
      rw [← hshat]
      exact hle.trans hgw
    rcases lt_or_ge W.card (max d T) with hsmall | hlarge
    · have h1 : (W.card : ℝ) ≤ ((max d T : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hsmall
      have h2 : ((max d T : ℕ) : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        apply max_le_iff.mpr
        constructor
        · exact (calc d < d + 1 := Nat.lt_succ_self d
            _ = 1 * (d + 1) := (Nat.one_mul _).symm
            _ ≤ T * (d + 1) := Nat.mul_le_mul (by omega) le_rfl).le
        · calc T = T * 1 := (Nat.mul_one _).symm
            _ ≤ T * (d + 1) := Nat.mul_le_mul le_rfl (by omega)
      have h3 : ((T * (d + 1) : ℕ) : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) *
          (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) := by
        have hlog : (0 : ℝ) ≤ Real.log ((T * (d + 1) : ℕ) : ℝ) := by
          apply Real.log_nonneg
          have h1T : (1 : ℕ) ≤ T := by omega
          have h1d : (1 : ℕ) ≤ d + 1 := by omega
          have hmul := Nat.mul_le_mul h1T h1d
          have hnat : (1 : ℕ) ≤ T * (d + 1) := by simpa using hmul
          exact_mod_cast hnat
        have hLnn : (0 : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        have h12 : (1 : ℝ) ≤ 3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2 := by
          linarith [hlog]
        calc ((T * (d + 1) : ℕ) : ℝ) = ((T * (d + 1) : ℕ) : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((T * (d + 1) : ℕ) : ℝ) * (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h12 hLnn
      exact h1.trans (h2.trans h3)
    · have hdW : d ≤ W.card := le_trans (le_max_left d T) hlarge
      have hTW : T ≤ W.card := le_trans (le_max_right d T) hlarge
      have hm1 : 1 ≤ W.card := le_trans (le_trans (by norm_num) hd3) hdW
      have hd1 : 1 ≤ vcDim B := by rw [hd]; exact le_trans (by norm_num) hd3
      have hdm : vcDim B ≤ W.card := by rw [hd]; exact hdW
      have hGB : (growthFunction B W.card : ℝ) ≤
          (Real.exp 1 * (W.card : ℝ) / (d : ℝ)) ^ d := by
        have hGB0 := growthFunction_le_exp_pow B W.card hB hd1 hdm
        rwa [hd] at hGB0
      have hT1 : 1 ≤ T := le_trans (by norm_num) hT
      have hGH : (growthFunction (homogeneousHalfspaceClass T) W.card : ℝ) ≤
          (Real.exp 1 * (W.card : ℝ) / (T : ℝ)) ^ T :=
        growthFunction_homogeneous_le_exp T W.card hT1 hTW
      have h2mR : (2 : ℝ) ^ W.card ≤ ((W.card : ℝ)) ^ (T * (d + 1)) := by
        have hcast : ((2 ^ W.card : ℕ) : ℝ) ≤
            (((growthFunction B W.card) ^ T *
              growthFunction (homogeneousHalfspaceClass T) W.card : ℕ) : ℝ) := by
          exact_mod_cast h2m
        simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hcast
        have hle1 : (growthFunction B W.card : ℝ) ^ T ≤
            ((Real.exp 1 * (W.card : ℝ) / (d : ℝ)) ^ d) ^ T :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hGB T
        have hnn : (0 : ℝ) ≤ ((Real.exp 1 * (W.card : ℝ) / (d : ℝ)) ^ d) ^ T := by
          positivity
        have hmul := mul_le_mul hle1 hGH (Nat.cast_nonneg _) hnn
        have hcancel := exp_cancel W.card d T hd3 hT hm1
        exact hcast.trans (hmul.trans hcancel)
      have hL1 : 1 ≤ T * (d + 1) := by
        have h1T : (1 : ℕ) ≤ T := by omega
        have h1d : (1 : ℕ) ≤ d + 1 := by omega
        have hmul := Nat.mul_le_mul h1T h1d
        simpa using hmul
      exact invert_two_pow_le W.card (T * (d + 1)) hm1 hL1 h2mR
  have hLnn : (0 : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < ((T * (d + 1) : ℕ) : ℝ) := by
    have h1T : (1 : ℕ) ≤ T := by omega
    have h1d : (1 : ℕ) ≤ d + 1 := by omega
    have hmul := Nat.mul_le_mul h1T h1d
    have hnat : (1 : ℕ) ≤ T * (d + 1) := by simpa using hmul
    have hle : (1 : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlogL : Real.log ((T * (d + 1) : ℕ) : ℝ) ≤ ((T * (d + 1) : ℕ) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hLpos
    linarith
  set N : ℕ := (T * (d + 1)) * (3 * (T * (d + 1)) + 2) with hN
  have hNbound : ∀ W : Finset α, SetShatters (weightedVoteClass B T) ↑W → W.card ≤ N := by
    intro W hW
    have hperW := hper W hW
    have hBle : ((T * (d + 1) : ℕ) : ℝ) * (3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2) ≤ (N : ℝ) := by
      have h1 : 3 * Real.log ((T * (d + 1) : ℕ) : ℝ) + 2 ≤
          3 * ((T * (d + 1) : ℕ) : ℝ) + 2 := by
        linarith [hlogL]
      have h2 := mul_le_mul_of_nonneg_left h1 hLnn
      have hNeq : (N : ℝ) =
          ((T * (d + 1) : ℕ) : ℝ) * (3 * ((T * (d + 1) : ℕ) : ℝ) + 2) := by
        simp [hN]
      rw [hNeq]
      exact h2
    have hle : (W.card : ℝ) ≤ (N : ℝ) := hperW.trans hBle
    exact Nat.cast_le.mp hle
  have hfin : HasFiniteVCDim (weightedVoteClass B T) := hasFiniteVCDim_iff.mpr ⟨N, hNbound⟩
  refine ⟨hfin, ?_⟩
  rcases Set.eq_empty_or_nonempty
    {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters (weightedVoteClass B T) (↑W)}
    with hempty | hne
  · have h0 : vcDim (weightedVoteClass B T) = 0 := by
      unfold vcDim
      rw [hempty]
      exact csSup_empty
    rw [h0, Nat.cast_zero]
    apply mul_nonneg hLnn
    have hlognn : (0 : ℝ) ≤ Real.log ((T * (d + 1) : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have h1T : (1 : ℕ) ≤ T := by omega
      have h1d : (1 : ℕ) ≤ d + 1 := by omega
      have hmul := Nat.mul_le_mul h1T h1d
      have hnat : (1 : ℕ) ≤ T * (d + 1) := by simpa using hmul
      exact_mod_cast hnat
    linarith
  · have hfin' : BddAbove
        {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters (weightedVoteClass B T) (↑W)} := hfin
    obtain ⟨W, hWcard, hW⟩ := Nat.sSup_mem hne hfin'
    have hperW := hper W hW
    unfold vcDim
    rw [← hWcard]
    exact hperW

end Cslib.MachineLearning.PACLearning
