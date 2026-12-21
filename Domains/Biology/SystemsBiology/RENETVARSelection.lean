/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.RecursiveElasticNetVAR
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# RENET-VAR selection from finite regularization paths

The input records the candidate penalty knots and their raw slope vectors for each gene, round,
and ridge value. The specification checks their optimality for the current weights. It does not
implement a numerical path solver. Scores and stopping times are computed from the actual fits;
no arbitrary degrees of freedom or criterion values are inputs.
-/

@[expose] public section

namespace Domains.Biology.RecursiveElasticNetVAR

open MathlibExt.Probability.Statistics.ElasticNet Set Matrix
open scoped NNReal

noncomputable section

/-- For a finite real design `X`, real slopes `b` and nonnegative ridge `r`, restrict `X` to
its columns with nonzero slopes, obtaining `A`. For `r>0` the estimated degrees of freedom are
`tr(A (AᵀA + rI)⁻¹ Aᵀ)`. For `r=0` use the rank of `A`, including singular and empty active
sets (the projection-trace convention, not the totalized inverse of a singular Gram matrix).

Sources: Shimamura et al., Methods, Eq. (14), <https://doi.org/10.1186/1752-0509-3-41>.
The zero-ridge rank convention extends the formula to singular active designs. -/
def activeDegreesOfFreedom {τ ι : Type*} [Fintype τ] [Fintype ι] (X : Matrix τ ι ℝ)
    (b : ι → ℝ) (r : ℝ≥0) : ℝ := by
  classical
  let A : Matrix τ {k // b k ≠ 0} ℝ := X.submatrix id Subtype.val
  exact if b = 0 then 0 else if r = 0 then A.rank
    else (A * (A.transpose * A + (r : ℝ) • 1)⁻¹ * A.transpose).trace

/-- For `N` regression rows, a real design, response and slopes, nonnegative ridge `r` and the
choice BIC (`aicc=false`) or AICc (`true`), set `v=RSS/N`, `d` the active degrees of freedom.
The score is `N + N log(v)` plus `d log(N)` for BIC or `2Nd/(N−d−1)` for AICc. Return `⊤`
for no rows, a nonpositive residual variance, or a nonpositive AICc denominator.

Sources: Shimamura et al., Methods, Eqs. (14)–(17), <https://doi.org/10.1186/1752-0509-3-41>.
Here `N` is the paper's `n−1`; undefined scores are excluded from selection. -/
def modelCriterion {ι : Type*} [Fintype ι] {N : ℕ} (aicc : Bool) (X : Matrix (Fin N) ι ℝ)
    (z : Fin N → ℝ) (r : ℝ≥0) (b : ι → ℝ) : WithTop ℝ :=
  let v := (∑ t, (z t - X t ⬝ᵥ b) ^ 2) / N
  let d := activeDegreesOfFreedom X b r
  if 0 < N ∧ 0 < v ∧ (aicc = true → d + 1 < N) then
    ((N + N * Real.log v + (if aicc then 2 * N * d / (N - d - 1) else d * Real.log N) : ℝ) :
      WithTop ℝ)
  else ⊤

/-- For genes indexed by `ι` and `u+1` candidate knots, one trial round records each response
column's candidate `(λ₁, raw slopes)` pairs and its chosen index. A record alone certifies no
fit or selection: `IsRENETFit` checks the objectives, criteria and update.

Sources: Shimamura et al., Algorithm RENET-VAR, step 3(a)–(c),
<https://doi.org/10.1186/1752-0509-3-41>. -/
structure CandidateRound (ι : Type*) (u : ℕ) where
  /-- For each response gene and each of the `u+1` candidate indices, the nonnegative `λ₁`
  and its real, uncorrected coefficient vector indexed by predictor gene.

Sources: Shimamura et al., Algorithm RENET-VAR, step 3(a), Eq. (18),
<https://doi.org/10.1186/1752-0509-3-41>. -/
  candidate : ι → Fin (u + 1) → ℝ≥0 × (ι → ℝ)
  /-- A candidate index for each response gene among `u+1` possibilities. The fitting
  relation requires this index to attain the minimum criterion, with ties allowed.

Sources: Shimamura et al., Algorithm RENET-VAR, step 3(c),
<https://doi.org/10.1186/1752-0509-3-41>. -/
  chosen : ι → Fin (u + 1)

/-- For one of a round's `u+1` candidates for response `j`, the reported vector is its raw
vector multiplied by `1+r` for the corrected variant and unchanged otherwise, with `r≥0`.

Sources: Shimamura et al., Algorithm RENET-VAR, Eq. (18) and its bias-corrected version,
<https://doi.org/10.1186/1752-0509-3-41>. -/
def reported {ι : Type*} {u : ℕ} (q : CandidateRound ι u) (corrected : Bool) (r : ℝ≥0)
    (j : ι) (a : Fin (u + 1)) : ι → ℝ :=
  (if corrected then 1 + (r : ℝ) else 1) • (q.candidate j a).2

/-- At a given trial round on any gene index type with `u+1` candidates, the reported matrix
has column `j` equal to its selected raw coefficient vector, multiplied by `1+r` exactly
when bias correction is used (`r≥0`). Rows index predictors; columns index responses.

Sources: Shimamura et al., Algorithm RENET-VAR, step 3(c) and corrected Eq. (18),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def CandidateRound.matrix {ι : Type*} {u : ℕ} (q : CandidateRound ι u) (corrected : Bool)
    (r : ℝ≥0) : Matrix ι ι ℝ := fun i j => reported q corrected r j (q.chosen j) i

/-- For a finite set of genes, a real `N`-row design, a response per gene, a nonnegative ridge,
a criterion and correction choice, sum each gene's criterion at its chosen reported candidate.
An undefined summand gives `⊤`; an empty gene set sums to zero.

Sources: Shimamura et al., Algorithm RENET-VAR, Eq. (19), <https://doi.org/10.1186/1752-0509-3-41>.
-/
def summedCriterion {ι : Type*} [Fintype ι] {N u : ℕ} (q : CandidateRound ι u)
    (aicc corrected : Bool) (X : Matrix (Fin N) ι ℝ) (z : ι → Fin N → ℝ) (r : ℝ≥0) : WithTop ℝ :=
  ∑ j, modelCriterion aicc X (z j) r (reported q corrected r j (q.chosen j))

/-- For zero-based trial scores in `ℝ ∪ {+∞}` and `m+1` allowed rounds, retain round zero
initially. Accept each successor while its score does not increase; after the first strict
increase keep the previous round even if a later score is smaller. A tie is accepted.

Sources: Shimamura et al., Algorithm RENET-VAR, stopping rule after Eq. (19),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def retainedRound (score : ℕ → WithTop ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if retainedRound score n = n ∧ score (n + 1) ≤ score n then n + 1
             else retainedRound score n

/-- Given `m+1` rounds and any extended-real trial scores, the retained index is at most `m`;
no result can be read past the iteration cap.

Sources: derived from Shimamura et al., Algorithm RENET-VAR, step 4,
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem retainedRound_le (score : ℕ → WithTop ℝ) (m : ℕ) : retainedRound score m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ n ih => unfold retainedRound; split <;> omega

/-- For any extended-real scores and a cap of `m+1` rounds, every comparison before the
retained round is nonincreasing. If it is not the last allowed round, its immediate successor
strictly increases the score. Thus the rule tests the first increase and accepts equality.

Sources: derived from Shimamura et al., Algorithm RENET-VAR, stopping rule after Eq. (19),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem retainedRound_spec (score : ℕ → WithTop ℝ) (m : ℕ) :
    (∀ i < retainedRound score m, score (i + 1) ≤ score i) ∧
      (retainedRound score m < m → score (retainedRound score m) <
        score (retainedRound score m + 1)) := by
  induction m with
  | zero => simp [retainedRound]
  | succ n ih =>
    have hb := retainedRound_le score n
    by_cases h : retainedRound score n = n ∧ score (n + 1) ≤ score n
    · rw [retainedRound, ite_eq_left h]
      refine ⟨fun i hi => ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact ih.1 i (by rwa [h.1])
      · exact h.2
    · rw [retainedRound, ite_eq_right h]
      refine ⟨ih.1, fun _ => ?_⟩
      rcases lt_or_eq_of_le hb with hlt | heq
      · exact ih.2 hlt
      · rw [heq]
        exact lt_of_not_ge (fun hle => h ⟨heq, hle⟩)

/-- For zero-based scores and a cap of `m+1` rounds, a fixed ridge's output scores `⊤` if its
initial summed criterion is undefined. Otherwise it scores the last accepted round up to
that cap, stopping on the first strict increase.

Sources: Shimamura et al., Algorithm RENET-VAR, Eqs. (18)–(19) and grid selection,
<https://doi.org/10.1186/1752-0509-3-41>; undefined criteria are excluded. -/
def retainedScore (score : ℕ → WithTop ℝ) (m : ℕ) : WithTop ℝ :=
  if score 0 = ⊤ then ⊤ else score (retainedRound score m)

/-- For a series on finitely many genes, positive offset `δ`, choices of BIC or AICc and bias
correction, `m+1` rounds, `u+1` candidate knots per gene and round and a nonempty `g+1` grid of
nonnegative ridge values, the RENET-VAR selection relation holds exactly as follows:

* The lag design has at least two rows and no zero sample deviation. Use empirical predictor
  z-scores and centered next-time responses.
* For every ridge, in each round through the stopping test (or cap), check that every raw
  candidate minimizes its weighted loss at its own nonnegative `λ₁`. Weights start at one;
  later they are `1/(|previous selected reported coefficient|+δ)`, separately for each gene.
* Each chosen index minimizes its gene's BIC or AICc among the candidates, evaluated on the
  reported, possibly corrected slopes. Sum the chosen scores over genes. A round with no finite
  candidate for a gene has infinite summed score and yields no retained fit.
* Retain the round before the first strict increase (or the last allowed round); an undefined
  first round excludes that ridge. The selected grid index must attain the smallest finite
  retained score and `B` must be its retained matrix. Ties may be resolved either way.

The supplied trial records are indexed by round but nothing after the first excluded round or
cap is constrained. Candidate knot generation is separate from checking Eq. (18).

Sources: Shimamura et al., Methods, Eqs. (14)–(19), Algorithm RENET-VAR, steps 1–4 and the
final ridge-grid minimum, <https://doi.org/10.1186/1752-0509-3-41>. -/
def IsRENETFit {ι : Type*} [Fintype ι] {N u g : ℕ} (y : Fin (N + 1) → ι → ℝ)
    (δ : {d : ℝ // 0 < d}) (aicc corrected : Bool) (m : ℕ) (ridge : Fin (g + 1) → ℝ≥0)
    (trial : Fin (g + 1) → ℕ → CandidateRound ι u) (choice : Fin (g + 1)) (B : Matrix ι ι ℝ) :
    Prop :=
  let X := lagDesign y
  let z := centeredResponse y
  let S k n := summedCriterion (trial k n) aicc corrected X z (ridge k)
  let last k := retainedRound (S k) m
  let W (k : Fin (g + 1)) (j : ι) : ℕ → ι → ℝ
    | 0 => 1
    | l + 1 => fun i => weight δ ((trial k l).matrix corrected (ridge k) i j)
  AdmitsStandardization y ∧
    (∀ k n, n ≤ (if S k 0 = ⊤ then 0 else min m (last k + 1)) → ∀ j a,
      let q := trial k n
      let p := q.candidate j a
      IsMinOn (weightedObjective X (z j) p.1 (ridge k) (W k j n)) univ p.2 ∧
        modelCriterion aicc X (z j) (ridge k) (reported q corrected (ridge k) j (q.chosen j)) ≤
        modelCriterion aicc X (z j) (ridge k) (reported q corrected (ridge k) j a)) ∧
    retainedScore (S choice) m ≠ ⊤ ∧ (∀ k, retainedScore (S choice) m ≤ retainedScore (S k) m) ∧
    B = (trial choice (last choice)).matrix corrected (ridge choice)

end

end Domains.Biology.RecursiveElasticNetVAR
