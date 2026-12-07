/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.ProliferationProcess
public import Mathlib.Combinatorics.SimpleGraph.Star
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation times of proliferation processes on two small graphs

Exact fixation times on the path with three vertices and on the paw graph, with mutant fitness
`r = 2`. They concern the monotonicity of the fixation time in the proliferation parameter
(Theorem 2.3 of the reference) and the threshold for the ratio of the mean fixation times of the
Moran process and of Bernoulli proliferation (Theorem 2.4).

## Main results

* `fixationTime_path_increasing`: on the path `0 - 1 - 2`, the fixation time of a single mutant at
  a leaf, under Bernoulli or binomial proliferation, is larger for `p = 1/20` than for `p = 1/40`.
* `meanFixationTime_paw_ratio`: on the paw graph (`pawGraph`), the ratio of the mean fixation times
  of the Moran process and of Bernoulli proliferation is above `1` at `p = 1/40`, below `1` at
  `p = 1/10` and above `1` at `p = 1`.

## Implementation notes

The fixation probabilities and times are read from rational tables that solve the first-step
equations. `decide +kernel` checks the equations in `ℚ`, and the real quantities are their casts.

## References

* F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
  evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace Domains.Biology.Ecology.ProliferationCounterexamples

open Domains.Biology.Ecology.ProliferationProcess
open Domains.Biology.Ecology.BirthDeathMoran (dispersal)
open Domains.Biology.Ecology.BdDbMoran (fixationProbFrom)

/-! ### Exact computation with rational tables -/

section Exact

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

-- The rational counterparts of the fitness, the dispersal weights and the one-step averages of
-- Bernoulli and binomial proliferation and of the Moran process, for exact evaluation.
private def fitQ (r : ℚ) (S : Finset V) (v : V) : ℚ := if v ∈ S then r else 1

private def dispQ (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : ℚ :=
  if G.degree v = 0 then (if v = u then 1 else 0)
  else if G.Adj v u then ((G.degree v : ℕ) : ℚ)⁻¹ else 0

private def expB (G : SimpleGraph V) [DecidableRel G.Adj] (r p : ℚ) (S : Finset V)
    (g : Finset V → ℚ) : ℚ :=
  ∑ v, fitQ r S v / (∑ w, fitQ r S w) *
    (if v ∈ S then p * g (S ∪ G.neighborFinset v) + (1 - p) * g S
      else ∑ u, dispQ G v u * g (S.erase u))

private def expBin (G : SimpleGraph V) [DecidableRel G.Adj] (r p : ℚ) (S : Finset V)
    (g : Finset V → ℚ) : ℚ :=
  ∑ v, fitQ r S v / (∑ w, fitQ r S w) *
    (if v ∈ S then ∑ A ∈ (G.neighborFinset v).powerset,
        p ^ #A * (1 - p) ^ (#(G.neighborFinset v) - #A) * g (S ∪ A)
      else ∑ u, dispQ G v u * g (S.erase u))

private def expM (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) (S : Finset V)
    (g : Finset V → ℚ) : ℚ :=
  ∑ u, ∑ v, fitQ r S u / (∑ w, fitQ r S w) * dispQ G u v *
    g (if u ∈ S then insert v S else S.erase v)

private theorem dispQ_cast (v u : V) : ((dispQ G v u : ℚ) : ℝ) = dispersal G v u := by
  unfold dispQ dispersal
  split_ifs <;> push_cast <;> rfl

omit [Fintype V] in
private theorem fitQ_cast (r : ℚ) (S : Finset V) (v : V) :
    ((fitQ r S v : ℚ) : ℝ) = Domains.Biology.Ecology.DeathBirthMoran.fitness (r : ℝ) S v := by
  unfold fitQ Domains.Biology.Ecology.DeathBirthMoran.fitness
  split_ifs <;> simp

-- The one-step averages of the real processes are the casts of the rational ones.
private theorem sum_bernoulliMatrix_mul_cast (r p : ℚ) (S : Finset V) (g : Finset V → ℚ) :
    ∑ T, bernoulliMatrix G (r : ℝ) (p : ℝ) S T * (g T : ℝ) = (expB G r p S g : ℝ) := by
  unfold bernoulliMatrix
  rw [sum_transitionMatrix_mul_eq_moveExp]
  unfold expB moveExp
  push_cast
  refine sum_congr rfl fun v _ => ?_
  simp only [fitQ_cast]
  congr 1
  split_ifs
  · rw [sum_bernoulliKernel_mul (h := fun A => ((g (S ∪ A) : ℚ) : ℝ)), union_empty]
    push_cast
    ring
  · push_cast
    simp only [dispQ_cast]

private theorem sum_binomialMatrix_mul_cast (r p : ℚ) (S : Finset V) (g : Finset V → ℚ) :
    ∑ T, binomialMatrix G (r : ℝ) (p : ℝ) S T * (g T : ℝ) = (expBin G r p S g : ℝ) := by
  unfold binomialMatrix
  rw [sum_transitionMatrix_mul_eq_moveExp]
  unfold expBin moveExp
  push_cast
  refine sum_congr rfl fun v _ => ?_
  simp only [fitQ_cast]
  congr 1
  split_ifs
  · push_cast
    simp only [binomialKernel]
  · push_cast
    simp only [dispQ_cast]

private theorem sum_moran_mul_cast (r : ℚ) (S : Finset V) (g : Finset V → ℚ) :
    ∑ T, Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => (r : ℝ))
      (fun _ => 1) S T * (g T : ℝ) = (expM G r S g : ℝ) := by
  rw [Domains.Biology.Ecology.BirthDeathMoran.sum_transitionMatrix_mul]
  unfold expM
  push_cast
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hfit : ∀ w, Domains.Biology.Ecology.BirthDeathMoran.fitness (fun _ => (r : ℝ))
      (fun _ => 1) S w = ((fitQ r S w : ℚ) : ℝ) := fun w => by
    unfold fitQ Domains.Biology.Ecology.BirthDeathMoran.fitness
    split_ifs <;> simp
  simp only [hfit, dispQ_cast, Domains.Biology.Ecology.DeathBirthMoran.replace]

-- A table `φ` solving the first-step equations of the fixation probability and a table `θ`
-- solving those of the fixation time give both quantities.
private def TableOK (E : Finset V → (Finset V → ℚ) → ℚ) (φ θ : Finset V → ℚ) : Prop :=
  φ ∅ = 0 ∧ φ univ = 1 ∧ θ ∅ = 0 ∧ θ univ = 0 ∧
    ∀ S : Finset V, S ≠ ∅ → S ≠ univ → φ S = E S φ ∧ θ S = φ S + E S θ

private instance (E : Finset V → (Finset V → ℚ) → ℚ) (φ θ : Finset V → ℚ) :
    Decidable (TableOK E φ θ) := by
  unfold TableOK
  infer_instance

private theorem fixationTime_of_table [Nonempty V] {P : Matrix (Finset V) (Finset V) ℝ}
    (hP : IsGood P) {E : Finset V → (Finset V → ℚ) → ℚ}
    (hE : ∀ S (g : Finset V → ℚ), ∑ T, P S T * (g T : ℝ) = (E S g : ℝ)) {φ θ : Finset V → ℚ}
    (h : TableOK E φ θ) {S : Finset V} (hS : φ S ≠ 0) :
    fixationProbFrom P S = φ S ∧ fixationTime P S = ((θ S / φ S : ℚ) : ℝ) := by
  obtain ⟨hφ0, hφ1, hθ0, hθ1, hsys⟩ := h
  obtain ⟨hst, h0, hV, hreach⟩ := hP
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hΦ : ∀ T, fixationProbFrom P T = (φ T : ℝ) := fun T => by
    have h2 : fixationProbFrom P T = limUnder atTop fun n => (P ^ n) T univ := rfl
    rw [h2]
    refine Matrix.limUnder_pow_apply_eq_of_harmonic hst (B := {U | U = ∅ ∨ U = univ})
      (fun b hb => by rcases hb with rfl | rfl; · exact h0
                      · exact hV) (fun U hU => ?_) (z := univ) (Or.inr rfl)
      (φ := fun U => (φ U : ℝ)) (fun U hU => ?_) (by simp [hφ1])
      (fun b hb hbV => by rcases hb with rfl | rfl; · simp [hφ0]
                          · exact absurd rfl hbV) T
    · obtain ⟨n, b, hb, hpos⟩ := hreach U (fun h => hU (Or.inl h)) (fun h => hU (Or.inr h))
      exact ⟨n, b, by simpa using hb, hpos⟩
    · have h1 := (hsys U (fun h => hU (Or.inl h)) (fun h => hU (Or.inr h))).1
      rw [hE, h1]
  refine ⟨hΦ S, ?_⟩
  have hsum := hasSum_fixationTime hst h0 hV hreach (θ := fun T => (θ T : ℝ)) (by simp [hθ0])
    (by simp [hθ1]) (fun T h1 h2 => by
      rw [hE, hΦ T, (hsys T h1 h2).2]
      push_cast
      ring) (S := S) (by rw [hΦ S]; exact_mod_cast hS)
  unfold fixationTime
  rw [hsum.tsum_eq, hΦ S]
  push_cast
  ring

end Exact

-- The fixation probability and time of the three processes from rational tables.
private theorem fixationTime_bernoulli_of_table {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r p : ℚ}
    (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ θ : Finset V → ℚ} (h : TableOK (expB G r p) φ θ)
    {S : Finset V} (hS : φ S ≠ 0) :
    fixationTime (bernoulliMatrix G (r : ℝ) (p : ℝ)) S = ((θ S / φ S : ℚ) : ℝ) :=
  (fixationTime_of_table (transitionMatrix_isGood hG (bernoulliKernel_isKernel
    (by exact_mod_cast hp0) (by exact_mod_cast hp1)) (by exact_mod_cast hr))
    (fun S g => sum_bernoulliMatrix_mul_cast r p S g) h hS).2

private theorem fixationTime_binomial_of_table {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r p : ℚ}
    (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ θ : Finset V → ℚ}
    (h : TableOK (expBin G r p) φ θ) {S : Finset V} (hS : φ S ≠ 0) :
    fixationTime (binomialMatrix G (r : ℝ) (p : ℝ)) S = ((θ S / φ S : ℚ) : ℝ) :=
  (fixationTime_of_table (transitionMatrix_isGood hG (binomialKernel_isKernel
    (by exact_mod_cast hp0) (by exact_mod_cast hp1)) (by exact_mod_cast hr))
    (fun S g => sum_binomialMatrix_mul_cast r p S g) h hS).2

private theorem fixationTime_moran_of_table {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≠ 0) {r : ℚ} (hr : 0 < r) {φ θ : Finset V → ℚ}
    (h : TableOK (expM G r) φ θ) {S : Finset V} (hS : φ S ≠ 0) :
    fixationTime (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G (fun _ => (r : ℝ))
      (fun _ => 1)) S = ((θ S / φ S : ℚ) : ℝ) := by
  have hgood : IsGood (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix G
      (fun _ => (r : ℝ)) (fun _ => 1)) := by
    rw [← transitionMatrix_moranKernel hdeg]
    exact transitionMatrix_isGood hG (moranKernel_isKernel hdeg) (by exact_mod_cast hr)
  exact (fixationTime_of_table hgood (fun S g => sum_moran_mul_cast r S g) h hS).2

/-! ### The path on three vertices -/

section Path

-- Tables of the fixation probabilities `φ` and of `θ = φ T` on the path `0 - 1 - 2`, with
-- `r = 2`, for Bernoulli and binomial proliferation with `p = 1/40` and `p = 1/20`.
private def phiP3B40 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 1/211
  else if S = {1} then 1/41
  else if S = {0, 1} then 11/211
  else if S = {2} then 1/211
  else if S = {0, 2} then 221/2321
  else if S = {1, 2} then 11/211
  else if S = univ then 1 else 0

private def thetaP3B40 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 2780/44521
  else if S = {1} then 80/1681
  else if S = {0, 1} then 13700/44521
  else if S = {2} then 2780/44521
  else if S = {0, 2} then 2637350/5387041
  else if S = {1, 2} then 13700/44521
  else if S = univ then 0 else 0

private def phiP3B20 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 1/56
  else if S = {1} then 1/21
  else if S = {0, 1} then 3/28
  else if S = {2} then 1/56
  else if S = {0, 2} then 61/336
  else if S = {1, 2} then 3/28
  else if S = univ then 1 else 0

private def thetaP3B20 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 185/784
  else if S = {1} then 40/441
  else if S = {0, 1} then 275/392
  else if S = {2} then 185/784
  else if S = {0, 2} then 6725/7056
  else if S = {1, 2} then 275/392
  else if S = univ then 0 else 0

private def phiP3Bin40 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 1/211
  else if S = {1} then 1069/354269
  else if S = {0, 1} then 11/211
  else if S = {2} then 1/211
  else if S = {0, 2} then 221/2321
  else if S = {1, 2} then 11/211
  else if S = univ then 1 else 0

private def thetaP3Bin40 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 2780/44521
  else if S = {1} then 2515968200/125506524361
  else if S = {0, 1} then 13700/44521
  else if S = {2} then 2780/44521
  else if S = {0, 2} then 2637350/5387041
  else if S = {1, 2} then 13700/44521
  else if S = univ then 0 else 0

private def phiP3Bin20 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 1/56
  else if S = {1} then 71/6146
  else if S = {0, 1} then 3/28
  else if S = {2} then 1/56
  else if S = {0, 2} then 61/336
  else if S = {1, 2} then 3/28
  else if S = univ then 1 else 0

private def thetaP3Bin20 : Finset (Fin 3) → ℚ := fun S =>
  if S = {0} then 185/784
  else if S = {1} then 3088975/37773316
  else if S = {0, 1} then 275/392
  else if S = {2} then 185/784
  else if S = {0, 2} then 6725/7056
  else if S = {1, 2} then 275/392
  else if S = univ then 0 else 0


private theorem tableP3B40 :
    TableOK (expB (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 40)) phiP3B40 thetaP3B40 := by
  decide +kernel

private theorem tableP3B20 :
    TableOK (expB (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 20)) phiP3B20 thetaP3B20 := by
  decide +kernel

private theorem tableP3Bin40 :
    TableOK (expBin (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 40)) phiP3Bin40 thetaP3Bin40 := by
  decide +kernel

private theorem tableP3Bin20 :
    TableOK (expBin (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 20)) phiP3Bin20 thetaP3Bin20 := by
  decide +kernel

/-- **The fixation time of a proliferation process can increase with `p`.** On the path
`0 - 1 - 2` (the star with centre `1` on `Fin 3`, `SimpleGraph.starGraph 1`), with mutant fitness
`r = 2` and a single mutant at the leaf `0`, the fixation time (`fixationTime`) of Bernoulli
proliferation (`bernoulliMatrix`) is `T(1/40) = 2780/211` for `p = 1/40` and
`T(1/20) = 185/14` for `p = 1/20`, and binomial proliferation (`binomialMatrix`) has the same two
fixation times. Since `2780/211 < 185/14`, there exist a graph, a start vertex, a fitness `r > 0`
and parameters `0 < p' < p ≤ 1` with `T(r, p') < T(r, p)`, for each of the two processes.

Source's version: Alcalde Cuesta, Guerberoff and Lozano Rojo state that for any graph, any
fitness `r > 0` and any vertex `v`, `T^β_{v}(r, p') ≥ T^β_{v}(r, p)` if `0 < p' ≤ p`, for Bernoulli
and binomial proliferation (Theorem 2.3). The values above are derived here.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1 (the
version read), Section 2, Theorem 2.3. -/
theorem fixationTime_path_increasing :
    fixationTime (bernoulliMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 40)) {0} =
        2780 / 211 ∧
      fixationTime (bernoulliMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 20)) {0} =
        185 / 14 ∧
      fixationTime (binomialMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 40)) {0} =
        2780 / 211 ∧
      fixationTime (binomialMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 20)) {0} =
        185 / 14 ∧
      (2780 / 211 : ℝ) < 185 / 14 := by
  have hG := SimpleGraph.connected_starGraph (1 : Fin 3)
  have h1 := fixationTime_bernoulli_of_table hG (by norm_num) (by norm_num) (by norm_num)
    tableP3B40 (S := {0}) (by decide +kernel)
  have h2 := fixationTime_bernoulli_of_table hG (by norm_num) (by norm_num) (by norm_num)
    tableP3B20 (S := {0}) (by decide +kernel)
  have h3 := fixationTime_binomial_of_table hG (by norm_num) (by norm_num) (by norm_num)
    tableP3Bin40 (S := {0}) (by decide +kernel)
  have h4 := fixationTime_binomial_of_table hG (by norm_num) (by norm_num) (by norm_num)
    tableP3Bin20 (S := {0}) (by decide +kernel)
  have v1 : thetaP3B40 {0} / phiP3B40 {0} = 2780 / 211 := by decide +kernel
  have v2 : thetaP3B20 {0} / phiP3B20 {0} = 185 / 14 := by decide +kernel
  have v3 : thetaP3Bin40 {0} / phiP3Bin40 {0} = 2780 / 211 := by decide +kernel
  have v4 : thetaP3Bin20 {0} / phiP3Bin20 {0} = 185 / 14 := by decide +kernel
  rw [v1] at h1
  rw [v2] at h2
  rw [v3] at h3
  rw [v4] at h4
  push_cast at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, by norm_num⟩

end Path

/-! ### The paw graph -/

section Paw

/-- **The paw graph.** The simple graph on `Fin 4` whose edges are `0 1`, `0 2`, `1 2` and `0 3`:
a triangle on `0`, `1`, `2` with the pendant vertex `3` attached to `0`.

Source: introduced here, for the counterexample `meanFixationTime_paw_ratio` to Theorem 2.4 of
F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1 (the
version read). -/
def pawGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 2)

instance : DecidableRel pawGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (((a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 2)) ∨
    ((b = 0 ∧ a ≠ 0) ∨ (b = 1 ∧ a = 2)))))

private theorem pawGraph_connected : pawGraph.Connected := by
  have h0 : ∀ u : Fin 4, pawGraph.Reachable u 0 := fun u => by
    by_cases hu : u = 0
    · rw [hu]
    · exact SimpleGraph.Adj.reachable (by simp [pawGraph, SimpleGraph.fromRel_adj, hu])
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

private theorem pawGraph_degree_ne_zero (v : Fin 4) : pawGraph.degree v ≠ 0 := by
  revert v
  decide +kernel

-- Tables of the fixation probabilities `φ` and of `θ = φ T` on the paw graph, with `r = 2`,
-- for the Moran process and for Bernoulli proliferation with `p = 1/40`, `1/10` and `1`.
private def phiPawM : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 17104/45043
  else if S = {1} then 23736/45043
  else if S = {0, 1} then 31894/45043
  else if S = {2} then 23736/45043
  else if S = {0, 2} then 31894/45043
  else if S = {1, 2} then 35358/45043
  else if S = {0, 1, 2} then 39232/45043
  else if S = {3} then 33288/45043
  else if S = {0, 3} then 38836/45043
  else if S = {1, 3} then 40338/45043
  else if S = {0, 1, 3} then 1387/1453
  else if S = {2, 3} then 40338/45043
  else if S = {0, 2, 3} then 1387/1453
  else if S = {1, 2, 3} then 43770/45043
  else if S = univ then 1 else 0

private def thetaPawM : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 849740953324/160280876071
  else if S = {1} then 31733839533024/3686460149633
  else if S = {0, 1} then 35547092201922/3686460149633
  else if S = {2} then 31733839533024/3686460149633
  else if S = {0, 2} then 35547092201922/3686460149633
  else if S = {1, 2} then 44652310354566/3686460149633
  else if S = {0, 1, 2} then 40277039017386/3686460149633
  else if S = {3} then 36413327718864/3686460149633
  else if S = {0, 3} then 35671230310188/3686460149633
  else if S = {1, 3} then 26057778206562/3686460149633
  else if S = {0, 1, 3} then 671341548189/118918069343
  else if S = {2, 3} then 26057778206562/3686460149633
  else if S = {0, 2, 3} then 671341548189/118918069343
  else if S = {1, 2, 3} then 11466374499264/3686460149633
  else if S = univ then 0 else 0

private def phiPawB40 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 1/41
  else if S = {1} then 23/7073
  else if S = {0, 1} then 55319/1660869
  else if S = {2} then 23/7073
  else if S = {0, 2} then 55319/1660869
  else if S = {1, 2} then 73/7073
  else if S = {0, 1, 2} then 1219/21219
  else if S = {3} then 1/141
  else if S = {0, 3} then 23/423
  else if S = {1, 3} then 3756323/74434323
  else if S = {0, 1, 3} then 340356659/2456332659
  else if S = {2, 3} then 3756323/74434323
  else if S = {0, 2, 3} then 340356659/2456332659
  else if S = {1, 2, 3} then 9190791157/56495651157
  else if S = univ then 1 else 0

private def thetaPawB40 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 100/1681
  else if S = {1} then 7632280/150081987
  else if S = {0, 1} then 1611236223110/10114448062257
  else if S = {2} then 7632280/150081987
  else if S = {0, 2} then 1611236223110/10114448062257
  else if S = {1, 2} then 29981000/150081987
  else if S = {0, 1, 2} then 258099740/450245961
  else if S = {3} then 3020/19881
  else if S = {0, 3} then 27160/59643
  else if S = {1, 3} then 24534320305489030/60945152845151619
  else if S = {0, 1, 3} then 2557704569300379640/2011190043890003427
  else if S = {2, 3} then 24534320305489030/60945152845151619
  else if S = {0, 2, 3} then 2557704569300379640/2011190043890003427
  else if S = {1, 2, 3} then 1363420972119659638540/1063919533217811812883
  else if S = univ then 0 else 0

private def phiPawB10 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 1/11
  else if S = {1} then 16/291
  else if S = {0, 1} then 36947/230472
  else if S = {2} then 16/291
  else if S = {0, 2} then 36947/230472
  else if S = {1, 2} then 41/291
  else if S = {0, 1, 2} then 248/873
  else if S = {3} then 1/11
  else if S = {0, 3} then 8/33
  else if S = {1, 3} then 247739/1005114
  else if S = {0, 1, 3} then 28041/60916
  else if S = {2, 3} then 247739/1005114
  else if S = {0, 2, 3} then 28041/60916
  else if S = {1, 2, 3} then 679527/1340152
  else if S = univ then 1 else 0

private def thetaPawB10 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 25/121
  else if S = {1} then 273430/254043
  else if S = {0, 1} then 6486428615/4426445232
  else if S = {2} then 273430/254043
  else if S = {0, 2} then 6486428615/4426445232
  else if S = {1, 2} then 771050/254043
  else if S = {0, 1, 2} then 3190565/762129
  else if S = {3} then 230/121
  else if S = {0, 3} then 1015/363
  else if S = {1, 3} then 8273396345165/3030762458988
  else if S = {0, 1, 3} then 2355820305155/551047719816
  else if S = {2, 3} then 8273396345165/3030762458988
  else if S = {0, 2, 3} then 2355820305155/551047719816
  else if S = {1, 2, 3} then 193391193026885/48492199343808
  else if S = univ then 0 else 0

private def phiPawB1 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 1/2
  else if S = {1} then 56/81
  else if S = {0, 1} then 5099/5832
  else if S = {2} then 56/81
  else if S = {0, 2} then 5099/5832
  else if S = {1, 2} then 76/81
  else if S = {0, 1, 2} then 238/243
  else if S = {3} then 4/5
  else if S = {0, 3} then 14/15
  else if S = {1, 3} then 56908/60345
  else if S = {0, 1, 3} then 59599/60345
  else if S = {2, 3} then 56908/60345
  else if S = {0, 2, 3} then 59599/60345
  else if S = {1, 2, 3} then 418882/422415
  else if S = univ then 1 else 0

private def thetaPawB1 : Finset (Fin 4) → ℚ := fun S =>
  if S = {0} then 5/8
  else if S = {1} then 80056/19683
  else if S = {0, 1} then 18637201/5668704
  else if S = {2} then 80056/19683
  else if S = {0, 2} then 18637201/5668704
  else if S = {1, 2} then 103232/19683
  else if S = {0, 1, 2} then 238178/59049
  else if S = {3} then 116/25
  else if S = {0, 3} then 256/75
  else if S = {1, 3} then 31517140544/10924557075
  else if S = {0, 1, 3} then 21985936487/10924557075
  else if S = {2, 3} then 31517140544/10924557075
  else if S = {0, 2, 3} then 21985936487/10924557075
  else if S = {1, 2, 3} then 16563215738/10924557075
  else if S = univ then 0 else 0

private theorem tablePawM : TableOK (expM pawGraph 2) phiPawM thetaPawM := by
  decide +kernel

private theorem tablePawB40 : TableOK (expB pawGraph 2 (1 / 40)) phiPawB40 thetaPawB40 := by
  decide +kernel

private theorem tablePawB10 : TableOK (expB pawGraph 2 (1 / 10)) phiPawB10 thetaPawB10 := by
  decide +kernel

private theorem tablePawB1 : TableOK (expB pawGraph 2 1) phiPawB1 thetaPawB1 := by
  decide +kernel

-- The mean fixation time from the tables.
private theorem meanFixationTime_of_table {P : Matrix (Finset (Fin 4)) (Finset (Fin 4)) ℝ}
    {φ θ : Finset (Fin 4) → ℚ} (hT : ∀ v : Fin 4, fixationTime P {v} =
      ((θ {v} / φ {v} : ℚ) : ℝ)) :
    meanFixationTime P = (((∑ v : Fin 4, θ {v} / φ {v}) / 4 : ℚ) : ℝ) := by
  unfold meanFixationTime
  simp only [hT, Fintype.card_fin]
  push_cast
  rfl

/-- **The fixation time ratio of Bernoulli proliferation can cross `1` twice.** On the paw graph
(`pawGraph`), with mutant fitness `r = 2`, write `T^M_1` for the mean fixation time
(`meanFixationTime`) of the birth-death Moran process (`BirthDeathMoran.transitionMatrix`) and
`T^B_1(p)` for that of Bernoulli proliferation with parameter `p` (`bernoulliMatrix`). Then
`T^M_1 = 28802580870260271787/1920227459977583632`, `T^B_1(1/40) = 4320957900/313482433`,
`T^B_1(1/10) = 2394325/153648` and `T^B_1(1) = 640121/136080`, so the ratio
`P(p) = T^M_1 / T^B_1(p)` is above `1` at `p = 1/40`, below `1` at `p = 1/10` and above `1` at
`p = 1`.

Source's version: Alcalde Cuesta, Guerberoff and Lozano Rojo state that for any graph and any
fitness `r > 0` there is a parameter `p_t^β(r)` with `P^β(r, p) ≤ 1` for `p ≤ p_t^β` and
`P^β(r, p) ≥ 1` for `p ≥ p_t^β` (Theorem 2.4). The values above are derived here.

Source: F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for
evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, arXiv:2601.09737v1 (the
version read), Section 2, Theorem 2.4. -/
theorem meanFixationTime_paw_ratio :
    meanFixationTime (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix pawGraph
        (fun _ => 2) (fun _ => 1)) = 28802580870260271787 / 1920227459977583632 ∧
      meanFixationTime (bernoulliMatrix pawGraph 2 (1 / 40)) = 4320957900 / 313482433 ∧
      meanFixationTime (bernoulliMatrix pawGraph 2 (1 / 10)) = 2394325 / 153648 ∧
      meanFixationTime (bernoulliMatrix pawGraph 2 1) = 640121 / 136080 ∧
      1 < (28802580870260271787 / 1920227459977583632 : ℝ) / (4320957900 / 313482433) ∧
      (28802580870260271787 / 1920227459977583632 : ℝ) / (2394325 / 153648) < 1 ∧
      1 < (28802580870260271787 / 1920227459977583632 : ℝ) / (640121 / 136080) := by
  have hG := pawGraph_connected
  have hM := meanFixationTime_of_table (fun v => fixationTime_moran_of_table hG
    pawGraph_degree_ne_zero (by norm_num) tablePawM (S := {v}) (by revert v; decide +kernel))
  have hB40 := meanFixationTime_of_table (fun v => fixationTime_bernoulli_of_table hG
    (by norm_num) (by norm_num) (by norm_num) tablePawB40 (S := {v})
    (by revert v; decide +kernel))
  have hB10 := meanFixationTime_of_table (fun v => fixationTime_bernoulli_of_table hG
    (by norm_num) (by norm_num) (by norm_num) tablePawB10 (S := {v})
    (by revert v; decide +kernel))
  have hB1 := meanFixationTime_of_table (fun v => fixationTime_bernoulli_of_table hG
    (by norm_num) (by norm_num) (by norm_num) tablePawB1 (S := {v})
    (by revert v; decide +kernel))
  have vM : (∑ v : Fin 4, thetaPawM {v} / phiPawM {v}) / 4 =
      28802580870260271787 / 1920227459977583632 := by decide +kernel
  have vB40 : (∑ v : Fin 4, thetaPawB40 {v} / phiPawB40 {v}) / 4 = 4320957900 / 313482433 := by
    decide +kernel
  have vB10 : (∑ v : Fin 4, thetaPawB10 {v} / phiPawB10 {v}) / 4 = 2394325 / 153648 := by
    decide +kernel
  have vB1 : (∑ v : Fin 4, thetaPawB1 {v} / phiPawB1 {v}) / 4 = 640121 / 136080 := by
    decide +kernel
  rw [vM] at hM
  rw [vB40] at hB40
  rw [vB10] at hB10
  rw [vB1] at hB1
  push_cast at hM hB40 hB10 hB1
  exact ⟨hM, hB40, hB10, hB1, by norm_num, by norm_num, by norm_num⟩

end Paw

end Domains.Biology.Ecology.ProliferationCounterexamples
