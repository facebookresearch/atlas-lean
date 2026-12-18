/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.AvoidInstance
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBall
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# The remote point problem

For a circuit class `𝒞` and `0 < δ < 1/2`, the `δ`-remote point problem asks, given a Boolean
circuit `C : {0,1}^n → {0,1}^m` with `n < m` whose output coordinates are computed by circuits of
`𝒞`, for a word `y ∈ {0,1}^m` at Hamming distance at least `δ m` from every output of `C`.

## Main definitions

* `IsRemotePoint ι δ C y`: the word `y` is at Hamming distance at least `δ m` from every output
  of `C`.
* `remotePoint ι 𝒞 δ hδpos hδlt`: the relation between the instances of the `δ`-remote point
  problem for `𝒞` and their answers, with the fact that every circuit whose output coordinates are
  computed by circuits of `𝒞` and with `m ≥ n / (1 - H(δ)) + 1` has an answer, where `H` is the
  binary entropy in bits.

## Implementation notes

An answer exists by counting. For `0 ≤ δ ≤ 1/2`, the closed Hamming ball of radius `⌊δ m⌋` about
a word of length `m` has at most `exp (m · Real.binEntropy δ) = 2 ^ (H(δ) m)` words (the entropy
bound `sum_choose_mul_pow_le_exp` of `MathlibExt.InformationTheory.HammingBallVolume`, with
`q = 2`). The at most `2 ^ n` outputs of `C` give balls with fewer than `2 ^ m` words in all when
`n < (1 - H(δ)) m`, and a word outside all of them is at distance more than `δ m` from every
output.

## References

* [Y. Chen, Y. Huang, J. Li and H. Ren, *Range Avoidance, Remote Point, and Hard Partial Truth
  Tables via Satisfying-Pairs Algorithms* (§1.1.2, Problem 1.5)][chen2023remotepoint]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RemotePointWanted

open Cslib.Circuits Cslib.RangeAvoidanceWanted

/-- An output word whose Hamming distance from every circuit output is at least `δ * m`. -/
def IsRemotePoint {σ : Signature.{0}} (ι : Interpretation σ Bool) (δ : ℝ)
    {n m : ℕ} (C : Circuit σ n m) (y : Fin m → Bool) : Prop :=
  ∀ x : Fin n → Bool, δ * (m : ℝ) ≤ (hammingDist y (C.eval ι x) : ℝ)

/- For a map `f` from binary words of length `n` to binary words of length `m`, some word of
length `m` lies outside the closed Hamming balls of radius `⌊δ m⌋` about the values of `f`, so at
distance more than `δ m` from each of them, when `0 ≤ δ ≤ 1/2` and `n log 2 + m H₂(δ) < m log 2`
with `H₂` the binary entropy in nats: the balls have at most `2 ^ n · exp (m H₂(δ)) < 2 ^ m`
words in all. -/
private theorem exists_forall_le_hammingDist {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcount : (n : ℝ) * Real.log 2 + m * Real.binEntropy δ < m * Real.log 2) :
    ∃ y : Fin m → Bool, ∀ x, δ * m ≤ (hammingDist y (f x) : ℝ) := by
  classical
  set e : ℕ := ⌊δ * m⌋₊
  set S : Finset (Fin m → Bool) := Finset.univ.image f
  set B : Finset (Fin m → Bool) := S.biUnion fun c => Hamming.ball c e with hB
  have hball : ∀ c : Fin m → Bool,
      ((Hamming.ball c e).card : ℝ) ≤ Real.exp (m * Real.binEntropy δ) := by
    intro c
    have hvol := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
      (q := 2) (n := m) (e := e) le_rfl hδ0 (by norm_num; linarith)
      (Nat.floor_le (by positivity))
    rw [Real.qaryEntropy_two] at hvol
    rw [Hamming.card_ball, Fintype.card_fin, Fintype.card_bool]
    exact hvol
  have hcardS : (S.card : ℝ) ≤ 2 ^ n := by
    have : S.card ≤ 2 ^ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
        _ = 2 ^ n := by simp
    exact_mod_cast this
  have hcardB : (B.card : ℝ) < 2 ^ m := by
    calc (B.card : ℝ) ≤ ∑ c ∈ S, ((Hamming.ball c e).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, Real.exp (m * Real.binEntropy δ) := Finset.sum_le_sum fun c _ => hball c
      _ = S.card * Real.exp (m * Real.binEntropy δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ n * Real.exp (m * Real.binEntropy δ) :=
          mul_le_mul_of_nonneg_right hcardS (Real.exp_pos _).le
      _ = Real.exp (n * Real.log 2 + m * Real.binEntropy δ) := by
          rw [Real.exp_add, Real.exp_nat_mul (Real.log 2) n, Real.exp_log (by norm_num)]
      _ < Real.exp (m * Real.log 2) := Real.exp_lt_exp.mpr hcount
      _ = 2 ^ m := by rw [Real.exp_nat_mul (Real.log 2) m, Real.exp_log (by norm_num)]
  have hlt : B.card < (Finset.univ : Finset (Fin m → Bool)).card := by
    have : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
    rw [this]
    exact_mod_cast hcardB
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, fun x => ?_⟩
  by_contra hfar
  push Not at hfar
  apply hy
  rw [hB, Finset.mem_biUnion]
  refine ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x), ?_⟩
  rw [Hamming.mem_ball, hammingDist_comm]
  exact Nat.le_floor hfar.le

/-- The `δ`-remote point problem for a circuit class `𝒞`, with `0 < δ < 1/2`.
An instance is a Boolean circuit with more outputs than inputs, each output coordinate
computed by a circuit in `𝒞`, as in `classAvoid`. An answer is an output-length Boolean
word at Hamming distance at least `δ` times the output length from every circuit output.
The subtype specifies exactly the valid instance/answer pairs; zero inputs are allowed.
It also requires an answer for every instance whose output coordinates are computed by
circuits in `𝒞` and whose output length is at least `n / (1 - H(δ)) + 1`, where
`H(δ) = Real.binEntropy δ / Real.log 2` is the base-2 binary entropy.

The sufficient binary-entropy stretch bound above is derived here by counting Hamming balls.

Source: Y. Chen, Y. Huang, J. Li and H. Ren, "Range avoidance, remote point, and hard
partial truth tables via satisfying-pairs algorithms", STOC 2023, ECCC TR23-072, §1.1.2,
Problem 1.5 and the following paragraph (remote-point problem and Chernoff bound only). -/
public def remotePoint {σ : Signature.{0}}
    (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ) (δ : ℝ)
    (hδpos : 0 < δ) (hδlt : δ < 1 / 2) :
    { R : (I : AvoidInstance σ) → (Fin I.m → Bool) → Prop //
      (∀ (I : AvoidInstance σ) (y : Fin I.m → Bool),
        R I y ↔ I.n < I.m ∧ OutputsIn ι 𝒞 I.circuit ∧ IsRemotePoint ι δ I.circuit y) ∧
      (∀ (I : AvoidInstance σ),
        OutputsIn ι 𝒞 I.circuit →
        (I.n : ℝ) / (1 - Real.binEntropy δ / Real.log 2) + 1 ≤ (I.m : ℝ) →
        ∃ y : Fin I.m → Bool, R I y) } :=
  ⟨fun I y => I.n < I.m ∧ OutputsIn ι 𝒞 I.circuit ∧ IsRemotePoint ι δ I.circuit y,
    fun _ _ => Iff.rfl, fun I hclass hm => by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hH0 : 0 < Real.binEntropy δ := Real.binEntropy_pos hδpos (by linarith)
      have hH1 : Real.binEntropy δ < Real.log 2 :=
        Real.binEntropy_lt_log_two.mpr (by norm_num at hδlt ⊢; exact hδlt.ne)
      have hgap : 0 < 1 - Real.binEntropy δ / Real.log 2 := by
        rw [sub_pos, div_lt_one hlog]
        exact hH1
      have hgap1 : 1 - Real.binEntropy δ / Real.log 2 ≤ 1 := by
        have : 0 ≤ Real.binEntropy δ / Real.log 2 := div_nonneg hH0.le hlog.le
        linarith
      have hn0 : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
      have hnle : (I.n : ℝ) ≤ I.n / (1 - Real.binEntropy δ / Real.log 2) := by
        rw [le_div_iff₀ hgap]
        nlinarith
      have hdiv : (I.n : ℝ) < (1 - Real.binEntropy δ / Real.log 2) * I.m := by
        have h1 : (I.n : ℝ) / (1 - Real.binEntropy δ / Real.log 2) < I.m := by linarith
        rwa [div_lt_iff₀ hgap, mul_comm] at h1
      have hcount : (I.n : ℝ) * Real.log 2 + I.m * Real.binEntropy δ < I.m * Real.log 2 := by
        have h2 : (I.n : ℝ) * Real.log 2 <
            (1 - Real.binEntropy δ / Real.log 2) * I.m * Real.log 2 :=
          mul_lt_mul_of_pos_right hdiv hlog
        have h3 : (1 - Real.binEntropy δ / Real.log 2) * I.m * Real.log 2 =
            I.m * Real.log 2 - I.m * Real.binEntropy δ := by
          field_simp
        linarith
      obtain ⟨y, hy⟩ := exists_forall_le_hammingDist (I.circuit.eval ι) hδpos.le hδlt.le hcount
      refine ⟨y, ?_, hclass, hy⟩
      have : (I.n : ℝ) + 1 ≤ I.m := by linarith
      exact_mod_cast this⟩

end Cslib.RemotePointWanted
