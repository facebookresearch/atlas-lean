/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sizes and leading terms for tree-child and normal networks

The number of vertices and the number of leaves index different counting sequences.
The degree sum determines one size from the other when the reticulation number is fixed.
Stirling's formula converts the leaf-labelled exponential scale to an odd double factorial.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildNormalCount

open TreeOfBlobs Filter Asymptotics

private theorem sum_fibers {E V : Type*} [Finite E] [Fintype V] (f : E → V) :
    (∑ v, Nat.card {e // f e = v}) = Nat.card E := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f)

private theorem sum_indicator {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ v, if p v then 1 else 0 : ℕ) = Nat.card {v // p v} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- **Vertex count from leaves and reticulations.** In a finite rooted binary phylogenetic
network with root of outdegree two, bijectively labelled leaves, tree vertices of degree
(1,2) and reticulations of degree (2,1), the number of vertices plus one is twice the sum of
the numbers of leaves and reticulations. No tree-child or normality assumption is needed.

Sources: Fuchs, Gittenberger and Mansouri, *Counting Phylogenetic Networks with Few
Reticulation Vertices: Tree-Child and Normal Networks*, §5, Lemma 2,
https://arxiv.org/abs/1803.11325. -/
theorem vertex_card_add_one {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) :
    Nat.card V + 1 = 2 * (Nat.card X + Nat.card {v // Nat.card {e // N.tgt e = v} = 2}) := by
  classical
  let _ := Fintype.ofFinite V
  let i (v : V) := Nat.card {e // N.tgt e = v}
  let o (v : V) := Nat.card {e // N.src e = v}
  let L (v : V) : ℕ := if v ∈ Set.range N.leaf then 1 else 0
  let R (v : V) : ℕ := if i v = 2 then 1 else 0
  have hi (v : V) : i v + (if v = N.root then 1 else 0) = 1 + R v := by
    by_cases hv : v = N.root
    · subst v
      simp [R, i, N.indeg_root]
    · rcases N.degree_cases v hv with h | h | h <;> simp [R, i, hv, h.1]
  have ho (v : V) : o v + 2 * L v + R v = 2 := by
    by_cases hv : v = N.root
    · subst v
      simp [o, L, R, i, N.mem_range_leaf, N.indeg_root, N.outdeg_root]
    · rcases N.degree_cases v hv with h | h | h <;>
        simp [o, L, R, i, N.mem_range_leaf, h.1, h.2]
  have hL : ∑ v, L v = Nat.card X :=
    (sum_indicator (fun v => v ∈ Set.range N.leaf)).trans
      (Nat.card_congr (Equiv.ofInjective N.leaf N.leaf_injective)).symm
  have hR := sum_indicator (fun v => i v = 2)
  change ∑ v, R v = _ at hR
  have hIn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hi v)
  have hOut := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => ho v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hL, hR] at hIn hOut
  have hsi : ∑ v, i v = Nat.card E := sum_fibers N.tgt
  have hso : ∑ v, o v = Nat.card E := sum_fibers N.src
  have hin : Nat.card E + 1 = Nat.card V + Nat.card {v // i v = 2} := by
    simpa [hsi, ← Nat.card_eq_fintype_card] using hIn
  have hout : Nat.card E + 2 * Nat.card X + Nat.card {v // i v = 2} = 2 * Nat.card V := by
    simpa [hso, ← Nat.card_eq_fintype_card, Nat.mul_comm] using hOut
  change Nat.card V + 1 = 2 * (Nat.card X + Nat.card {v // i v = 2})
  omega

/-- The coefficient of `(1 - (-1)^n) (√2/e)^n n^(n+2k-1)` in the vertex-labelled
normal and tree-child counting scale, as a function of the reticulation number `k`:
`√2 / (4^k k!)`.

Sources: Fuchs, Huang and Yu, *Counting Phylogenetic Networks with Few Reticulation
Vertices: A Second Approach*, Remark 1, equation (2), https://arxiv.org/abs/2104.07842. -/
noncomputable def vertexConstant (k : ℕ) : ℝ := Real.sqrt 2 / (4 ^ k * (k.factorial : ℝ))

private theorem odd_factorial_equivalent :
    (fun n : ℕ => (Nat.doubleFactorial (2 * n - 1) : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt 2 * (2 * (n : ℝ) / Real.exp 1) ^ n) := by
  have s := Stirling.factorial_isEquivalent_stirling
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have h := (s.comp_tendsto hd).div
    ((IsEquivalent.refl (u := fun n : ℕ => (2 : ℝ) ^ n)).mul s)
  refine (h.congr_left (w := fun n : ℕ => (Nat.doubleFactorial (2 * n - 1) : ℝ)) ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hf := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.doubleFactorial_two_mul] at hf
    change ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ)) = _
    apply (div_eq_iff (by positivity)).2
    rw [hf, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [Pi.div_apply, Function.comp_apply, Pi.mul_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (2 * (n : ℝ)) * Real.pi = 2 * (2 * n * Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_eq_iff (by positivity)).2
    rw [show 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
      show 2 * n = n + n by omega, pow_add, mul_pow]
    ring

/-- **Double-factorial normalization of the leaf-labelled scale.** For each fixed `k ≥ 1`,
as the number `ℓ` of leaves tends to infinity, `(2^(k-1)/k!) ℓ^(2k-1) (2ℓ-1)!!` is
asymptotic to `2^(3k-1) c_k (2/e)^ℓ ℓ^(ℓ+2k-1)`, where `c_k = √2/(4^k k!)` is the
vertex-labelled coefficient. This compares the two explicit scales, not the network counts.

Sources: Fuchs, Gittenberger and Mansouri, §5, Theorem 3, https://arxiv.org/abs/1803.11325;
Fuchs, Huang and Yu, Theorem 1 and Remark 1, https://arxiv.org/abs/2104.07842.
The double-factorial form is derived here by Stirling's formula. -/
theorem leaf_scale_equivalent (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => (2 : ℝ) ^ (k - 1) / k.factorial * (n : ℝ) ^ (2 * k - 1) *
      Nat.doubleFactorial (2 * n - 1)) ~[atTop]
    (fun n : ℕ => (2 : ℝ) ^ (3 * k - 1) * vertexConstant k * (2 / Real.exp 1) ^ n *
      (n : ℝ) ^ (n + 2 * k - 1)) := by
  have hpow : (2 : ℝ) ^ (3 * k - 1) = 4 ^ k * 2 ^ (k - 1) := by
    rw [show 3 * k - 1 = 2 * k + (k - 1) by omega, pow_add, pow_mul]
    norm_num
  have h := (IsEquivalent.refl (u := fun n : ℕ =>
    (2 : ℝ) ^ (k - 1) / k.factorial * (n : ℝ) ^ (2 * k - 1))).mul odd_factorial_equivalent
  refine h.congr_right (Eventually.of_forall fun n => ?_)
  simp only [Pi.mul_apply, vertexConstant, hpow, show n + 2 * k - 1 = n + (2 * k - 1) by omega,
    pow_add, show 2 * (n : ℝ) / Real.exp 1 = (2 / Real.exp 1) * n by ring, mul_pow]
  field_simp

end Domains.Biology.Phylogenetics.TreeChildNormalCount
