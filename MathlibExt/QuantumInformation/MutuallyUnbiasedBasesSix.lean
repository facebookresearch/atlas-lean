/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Number of mutually unbiased bases in 6 dimensions

Defines mutually unbiased pairs and families of orthonormal bases in dimension six,
and proves that an exact maximum family size exists. A finite cover of the compact
unit ball bounds family sizes because the first vectors of two mutually unbiased
bases (distinct members of a family) are at distance at least one. The numerical
value of the maximum is not determined.

Source: UnsolvedMath record `AMR-027-0602`, numeric id 2800602
(Bandeira, 42 Open Problems in Data Science (2016), Open Problem 6.2).

W. K. Wootters, B. D. Fields, Optimal state-determination by mutually unbiased measurements,
Ann. Physics 191 (1989) 363-381, https://doi.org/10.1016/0003-4916(89)90322-9;
Published Lean statement and solution interface for MutuallyUnbiasedBasesSix,
https://raw.githubusercontent.com/openai/math/main/lean/docs/266.md.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted

open scoped InnerProductSpace

/-- Pairwise mutually unbiased orthonormal bases in dimension 6:
squared modulus of each cross inner product is exactly `1 / 6`. -/
def IsMUBPair
    (b₁ b₂ : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))) : Prop :=
  ∀ i j : Fin 6, ‖⟪b₁ i, b₂ j⟫_ℂ‖ ^ 2 = (1 / 6 : ℝ)

/-- Pairwise mutually unbiased family of `N` bases in dimension 6. -/
def IsMUBFamily
    (N : ℕ) (F : Fin N → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))) :
    Prop :=
  ∀ i j : Fin N, i ≠ j → IsMUBPair (F i) (F j)

/-- `N` is the number of mutually unbiased bases in 6 dimensions: a
pairwise mutually unbiased family of size `N` exists and no such
family of size `N + 1` exists. -/
def IsMaxMUBNumberSix (N : ℕ) : Prop :=
  (∃ F : Fin N → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
    IsMUBFamily N F) ∧
    ¬ ∃ F : Fin (N + 1) →
      OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      IsMUBFamily (N + 1) F

/-- MUB number in dimension 6 ([AMR-027-0602]): there is an exact
maximum number of pairwise mutually unbiased bases. Partial scope: the
source asks for the unknown numerical value; this captures only that an
exact maximum exists. -/
def conjecture : Prop :=
  ∃ N, IsMaxMUBNumberSix N

private theorem first_vectors_separated
    (b₁ b₂ : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (h : IsMUBPair b₁ b₂) : 1 ≤ dist (b₁ 0) (b₂ 0) := by
  have hsq := h 0 0
  have hn := norm_nonneg ⟪b₁ 0, b₂ 0⟫_ℂ
  have hr := Complex.re_le_norm ⟪b₁ 0, b₂ 0⟫_ℂ
  have hlt : ‖⟪b₁ 0, b₂ 0⟫_ℂ‖ < 1 / 2 := by nlinarith
  have hd := norm_sub_sq (𝕜 := ℂ) (b₁ 0) (b₂ 0)
  rw [b₁.norm_eq_one, b₂.norm_eq_one] at hd
  change ‖b₁ 0 - b₂ 0‖ ^ 2 = 1 ^ 2 - 2 * (⟪b₁ 0, b₂ 0⟫_ℂ).re + 1 ^ 2 at hd
  rw [dist_eq_norm]
  have hnonneg := norm_nonneg (b₁ 0 - b₂ 0)
  nlinarith

private theorem family_sizes_bddAbove :
    BddAbove {N : ℕ | ∃ F : Fin N →
      OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)), IsMUBFamily N F} := by
  classical
  obtain ⟨t, _, ht, hcover⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 6)) 1).finite_cover_balls
      (show (0 : ℝ) < 1 / 2 by norm_num)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  rintro N ⟨F, hF⟩
  have covered (i : Fin N) : ∃ c : t, dist (F i 0) c < 1 / 2 := by
    have hi : F i 0 ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 6)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, (F i).norm_eq_one]
    obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨c, hct⟩, Metric.mem_ball.mp hc⟩
  let c (i : Fin N) : t := Classical.choose (covered i)
  have hc (i : Fin N) : dist (F i 0) (c i) < 1 / 2 :=
    Classical.choose_spec (covered i)
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hsep := first_vectors_separated (F i) (F j) (hF i j hne)
    have hi := hc i
    have hj := hc j
    rw [hij] at hi
    have htri := dist_triangle (F i 0) (c i) (F j 0)
    rw [hij, dist_comm (c j).val (F j 0)] at htri
    linarith
  simpa using Fintype.card_le_of_injective c hinj

/--
Resolved true: The registered target is implied by a classical peer-reviewed bound (and by the
Lean five-basis bound); only the entry's intended exact value remains open-in-review (N(6)=3 is
an unrefereed computation). This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Wootters, B. D. Fields, Optimal
state-determination by mutually unbiased measurements, Ann. Physics 191 (1989) 363-381,
https://doi.org/10.1016/0003-4916(89)90322-9; Published Lean statement and solution interface
for MutuallyUnbiasedBasesSix,
https://raw.githubusercontent.com/openai/math/main/lean/docs/266.md. Moved from
`OpenConjectures/QuantumInformation/MutuallyUnbiasedBasesSix`.
-/
public theorem conjecture_holds : conjecture := by
  have hnonempty : {N : ℕ | ∃ F : Fin N →
      OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)), IsMUBFamily N F}.Nonempty := by
    refine ⟨1, fun _ ↦ EuclideanSpace.basisFun (Fin 6) ℂ, ?_⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨N, hN, hbound⟩ := family_sizes_bddAbove.exists_isGreatest_of_nonempty hnonempty
  refine ⟨N, hN, ?_⟩
  intro hsucc
  exact Nat.not_succ_le_self N (hbound hsucc)

end MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted
