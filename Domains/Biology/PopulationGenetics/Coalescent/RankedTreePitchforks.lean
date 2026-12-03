/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Cherries and pitchforks of an unordered ranked binary tree

A pitchfork is a fringe subtree with three leaves: the root has a leaf child and a cherry
child in either order. Its three-leaf block is counted once, even if it persists across ranks.
Deleting all leaves gives a tree on `m = n - 1` increasing internal ranks. Unlike a generating
polynomial for the random-joining law, the enumerator counts each distinct ranked shape once.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, §3.2, Propositions 3–4,
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.Coalescent

open Finset
open scoped Pointwise

/-- All distinct three-leaf blocks that occur at some rank. -/
def threeBlocks {n : ℕ} (L : List (Finset (Finset (Fin n)))) : Finset (Finset (Fin n)) :=
  (L.toFinset.biUnion id).filter fun B => B.card = 3

private theorem threeBlocks_relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L : List (Finset (Finset (Fin n)))) :
    threeBlocks (L.map (σ • ·)) = σ • threeBlocks L := by
  ext B
  simp only [threeBlocks, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
    id_eq, Finset.mem_smul_finset]
  constructor
  · rintro ⟨⟨_, ⟨S, hS, rfl⟩, hB⟩, hc⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_smul_finset.mp hB
    exact ⟨A, ⟨⟨S, hS, hA⟩, (Finset.card_smul_finset σ A).symm.trans hc⟩, rfl⟩
  · rintro ⟨A, ⟨⟨S, hS, hA⟩, hc⟩, rfl⟩
    exact ⟨⟨σ • S, ⟨S, hS, rfl⟩, Finset.smul_mem_smul_finset_iff σ |>.mpr hA⟩,
      (Finset.card_smul_finset σ A).trans hc⟩

/-- The number of three-leaf fringe subtrees of a ranked, unordered shape. -/
def RankedTreeShape.pitchforks {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  Quotient.lift (fun h : LabeledRankedHistory n 1 => (threeBlocks h.lineages).card)
    (by
      rintro h h' ⟨σ, e⟩
      rw [← e, threeBlocks_relabel, Finset.card_smul_finset]) t

/-- The pitchfork statistic computed on the ancestral partitions of a history. -/
def RankedHistory.pitchforks {n : ℕ} (h : RankedHistory n) : ℕ :=
  (threeBlocks (partitionsOf h)).card

@[simp] theorem RankedHistory.pitchforks_rankedTreeShape {m : ℕ} (h : RankedHistory (m + 1)) :
    h.rankedTreeShape.pitchforks = h.pitchforks := rfl

namespace RankedTreeCherries

/-- Matrix and marks of a history: the matrix distinguishes *all* ranks, so distinct
shapes of the same pair of marks still contribute separately to the enumerator. -/
def markedKey {n : ℕ} (h : RankedHistory n) := (h.fMatrix, h.cherries, h.pitchforks)

/-- The matrix-and-marks key identifies precisely the quotient by leaf relabeling. -/
theorem markedKey_eq_iff {m : ℕ} (a b : RankedHistory (m + 1)) :
    markedKey a = markedKey b ↔ a.rankedTreeShape = b.rankedTreeShape := by
  constructor
  · intro h
    exact (RankedHistory.rankedTreeShape_eq_iff a b).2
      ((RankedHistory.fMatrix_eq_fMatrix_iff a b).1 (congrArg Prod.fst h))
  · intro h
    exact Prod.ext (congrArg RankedTreeShape.fMatrix h) (Prod.ext
      (congrArg RankedTreeShape.cherries h) (congrArg RankedTreeShape.pitchforks h))

/-- The exponent vector of `x^k v^j`; `false` marks cherries and `true` marks pitchforks. -/
noncomputable def markDegrees (k j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false k + Finsupp.single true j

private theorem markDegrees_eq_iff (a b k j : ℕ) :
    markDegrees a b = markDegrees k j ↔ a = k ∧ b = j := by
  constructor
  · intro h
    exact ⟨by simpa [markDegrees] using DFunLike.congr_fun h false,
      by simpa [markDegrees] using DFunLike.congr_fun h true⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The unweighted number of ranked shapes on `m + 1` leaves with exactly `k` cherries and
`j` pitchforks. The finite image removes repeated leaf labelings before counting. -/
def jointCount (m k j : ℕ) : ℕ :=
  ((Finset.univ.image (markedKey (n := m + 1))).filter fun t => t.2 = (k, j)).card

/-- The unweighted two-mark enumerator `P_m` of shapes with `m` internal ranks (`m + 1`
leaves). The homogeneous polynomial of Disanto and Wiehe is `Y_m = z^m P_m / m!` for `m ≥ 1`.
The variables `X false` and `X true` mark cherries and pitchforks respectively. -/
noncomputable def jointPolynomial (m : ℕ) : MvPolynomial Bool ℚ :=
  ∑ t ∈ Finset.univ.image (markedKey (n := m + 1)),
    MvPolynomial.monomial (markDegrees t.2.1 t.2.2) 1

/-- Extracting a coefficient counts distinct ranked shapes, not labeled histories. -/
theorem coeff_jointPolynomial (m k j : ℕ) :
    (jointPolynomial m).coeff (markDegrees k j) = (jointCount m k j : ℚ) := by
  simp only [jointPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    markDegrees_eq_iff, jointCount, Prod.ext_iff]
  simp

/-- One internal rank means two leaves, one cherry and no pitchfork: `P_1 = x`. -/
theorem jointPolynomial_one : jointPolynomial 1 = MvPolynomial.X false := by
  let h : RankedHistory 2 := fun _ => Classical.ofNonempty
  have hunique : ∀ a b : RankedHistory 2, a = b := by decide +kernel
  have he : Finset.univ.image (markedKey (n := 2)) = {markedKey h} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hunique a h]
    · exact fun ht => ⟨h, ht.symm⟩
  have hc : ∀ a : RankedHistory 2, a.cherries = 1 ∧ a.pitchforks = 0 := by decide +kernel
  rw [jointPolynomial, he, Finset.sum_singleton]
  simp [markedKey, (hc h).1, (hc h).2, markDegrees, MvPolynomial.X]

/-- Joint probability computed by counting the equiprobable labeled histories (as opposed to
`jointCount`, which counts each unlabeled shape once). -/
def jointMass (n k j : ℕ) : ℚ :=
  ((Finset.univ.filter (fun h : RankedHistory n => h.cherries = k ∧ h.pitchforks = j)).card : ℚ) /
    Fintype.card (RankedHistory n)

/-- The joint history count divided by the number of histories agrees with random joining. -/
theorem randomJoining_jointMass (n k j : ℕ) :
    ((randomJoining n) {h : RankedHistory n | h.cherries = k ∧ h.pitchforks = j}).toReal =
      (jointMass n k j : ℝ) := by
  let s := Finset.univ.filter (fun h : RankedHistory n => h.cherries = k ∧ h.pitchforks = j)
  have hs : (s : Set (RankedHistory n)) = {h | h.cherries = k ∧ h.pitchforks = j} := by
    ext h
    simp [s]
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
  simp [jointMass, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Given a positive cherry marginal, the conditional probability of `j` pitchforks is the
joint probability divided by that marginal, and the conditional event measure is normalized. -/
theorem cond_pitchforks_of_cherries (n k j : ℕ) (hk : 0 < mass n k) :
    let A := {h : RankedHistory n | h.cherries = k}
    let B := {h : RankedHistory n | h.pitchforks = j}
    let ν := ProbabilityTheory.cond (randomJoining n) A
    ν A = 1 ∧ (ν B).toReal = (jointMass n k j : ℝ) / (mass n k : ℝ) := by
  dsimp only
  constructor
  · apply ProbabilityTheory.cond_apply_self _ (MeasureTheory.measure_ne_top _ _)
    intro hz
    have h := randomJoining_cherries n k
    rw [hz, ENNReal.toReal_zero] at h
    exact (ne_of_gt (show (0 : ℝ) < (mass n k : ℝ) by exact_mod_cast hk)) h.symm
  · rw [ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_inv, randomJoining_cherries]
    change (mass n k : ℝ)⁻¹ *
      ((randomJoining n) {h : RankedHistory n | h.cherries = k ∧ h.pitchforks = j}).toReal = _
    rw [randomJoining_jointMass, div_eq_mul_inv, mul_comm]

end RankedTreeCherries

end MathlibExt.Biology.PopulationGenetics.Coalescent
