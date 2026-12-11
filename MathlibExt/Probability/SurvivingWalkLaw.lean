/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

/-!
# The finite walk conditioned on surviving a sequence of masks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claims 4.20–4.21, pp. 96–97. The source computes the probability of staying in one fixed set
from uniform start on a regular walk, and gives a spectral bound. This contribution characterizes
the full conditional law with changing masks; it does not claim another expander hitting estimate.
-/

@[expose] public section

namespace MathlibExt.Probability.SurvivingWalk

open Finset InhomogeneousPathSums
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Step weights killed at departure.**
Given finite states with decidable equality, time-indexed allowed sets $A_i$ and nonnegative
transition weights $K_i(u,v)$, erase a row at time $i$ if its departure state is forbidden.
The terminal mask must still be applied at the final time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, inserts a fixed projection into a regular walk. The time-varying
departure convention used for the bridge is defined here. -/
def killed (K : ℕ → V → V → ℝ≥0) (A : ℕ → Finset V) (i : ℕ) (u v : V) : ℝ≥0 :=
  if u ∈ A i then K i u v else 0

/-- **Backward survival weight at a state.**
For a finite walk with nonnegative step weights $K$, masks $A$ and horizon $n$, start at state
$u$ and time $i≤n$. Sum the remaining path weights including the masks at both $i$ and $n$.
This is a survival probability for stochastic rows. The natural difference $n-i$ is clipped
outside the intended interval; before the horizon it counts the remaining steps exactly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, propagates fixed-mask mass forward. This statewise backward vector for
varying masks is defined here using finite path sums. -/
noncomputable def h (K : ℕ → V → V → ℝ≥0) (A : ℕ → Finset V) (n i : ℕ) : V → ℝ≥0 :=
  backwardVec (killed K A) (fun u ↦ if u ∈ A n then 1 else 0) (n - i) i

/-- **Normalizer of the surviving path law.**
For finite nonnegative starting weights $μ$, time-dependent transition weights $K$, allowed
sets $A$ and $n$ steps, take the $μ$-weighted sum of the backward survival weights at time
zero. For a probability start and stochastic transitions this is the probability of surviving
all $n+1$ masks, including those at the start and endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, counts surviving mass for a fixed mask and uniform start. The backward
normalizer for general starts and masks is defined here. -/
noncomputable def mass (μ : V → ℝ≥0) (K : ℕ → V → V → ℝ≥0) (A : ℕ → Finset V) (n : ℕ) :=
  ∑ u, μ u * h K A n 0 u

/-- **Transition and initial weights tilted by future survival.**
For finite states, nonnegative starting weights $μ$, transition weights $K$, masks $A$ and
horizon $n$, return an initial weight and a time-indexed transition function. The initial
weight at $u$ is $μ(u)h_0(u)/Z$. At $i<n$, the bridge from $u$ to $v$ has weight
$1_{A_i}(u)K_i(u,v)h_{i+1}(v)/h_i(u)$. A zero denominator gives weight zero, not a
probability distribution chosen arbitrarily on an impossible event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, gives the unconditioned survival count. The initial reweighting and
conditional transition kernel are defined here. -/
noncomputable def bridge (μ : V → ℝ≥0) (K : ℕ → V → V → ℝ≥0) (A : ℕ → Finset V) (n : ℕ) :
    (V → ℝ≥0) × (ℕ → V → V → ℝ≥0) :=
  (fun u ↦ μ u * h K A n 0 u / mass μ K A n,
   fun i u v ↦ killed K A i u v * h K A n (i + 1) v / h K A n i u)

variable (μ : V → ℝ≥0) (K : ℕ → V → V → ℝ≥0) (A : ℕ → Finset V) (n : ℕ)

private lemma next_h {i : ℕ} (hi : i < n) (u : V) :
    h K A n i u = ∑ v, killed K A i u v * h K A n (i + 1) v := by
  unfold h; rw [show n - i = (n - (i + 1)) + 1 by omega]; rfl

private lemma intertwine {i : ℕ} (hi : i < n) (u v : V) :
    h K A n i u * (bridge μ K A n).2 i u v = killed K A i u v * h K A n (i + 1) v := by
  by_cases hz : h K A n i u = 0
  · have hv := (single_le_sum (s := univ)
      (fun w _ ↦ (show 0 ≤ killed K A i u w * h K A n (i + 1) w from zero_le))
        (mem_univ v)).trans_eq ((next_h K A n hi u).symm.trans hz)
    rw [hz, zero_mul]; exact (le_antisymm hv zero_le).symm
  · dsimp only [bridge]; field_simp

omit [Fintype V] in
private lemma masked_path (w : Fin (n + 1) → V) :
    pathWeight μ (killed K A) n w * (if w (Fin.last n) ∈ A n then 1 else 0) =
      if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0 := by
  simp only [pathWeight, killed, prod_ite_zero, mem_univ, forall_const]
  by_cases last : w (Fin.last n) ∈ A n <;> by_cases pre : ∀ i : Fin n, w i.castSucc ∈ A i.val <;>
    simp [Fin.forall_fin_succ', last, pre]

private lemma total : mass μ K A n = ∑ w : Fin (n + 1) → V,
    if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0 := by
  unfold mass; simp only [h, Nat.sub_zero]
  rw [← sum_pathWeight_mul_eq_sum_mul_backwardVec]
  exact sum_congr rfl fun w _ ↦ masked_path μ K A n w

/-- **Normalization, including impossible rows and zero survival.**
For a finite horizon $n$, a probability start $μ$, stochastic nonnegative step weights $K$
and allowed sets $A_i$, the total survival weight $Z$ is at most one. The bridge start sums
to one when $Z>0$ and to zero otherwise. At $i<n$ each bridge row sums to one precisely on
states with positive backward survival and is zero elsewhere. If $Z=0$, every path satisfying
the masks has zero original probability, so no normalized conditional law is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, identifies total fixed-mask survival mass. These probability and
impossible-event conclusions for the bridge are proved here. -/
theorem normalization (hμ : ∑ u, μ u = 1) (hK : ∀ i u, ∑ v, K i u v = 1) :
    mass μ K A n ≤ 1 ∧ (∑ u, (bridge μ K A n).1 u) = (if mass μ K A n = 0 then 0 else 1) ∧
    (∀ i < n, ∀ u, (∑ v, (bridge μ K A n).2 i u v) = if h K A n i u = 0 then 0 else 1) ∧
    (mass μ K A n = 0 ↔ ∀ w : Fin (n + 1) → V, (∀ i, w i ∈ A i.val) → pathWeight μ K n w = 0) := by
  have hb (m t : ℕ) (u : V) :
      backwardVec (killed K A) (fun v ↦ if v ∈ A n then 1 else 0) m t u ≤ 1 := by
    induction m generalizing t u with
    | zero => change (if u ∈ A n then 1 else 0 : ℝ≥0) ≤ 1; split_ifs <;> simp
    | succ m ih =>
      rw [backwardVec]; refine (sum_le_sum fun v _ ↦ ?_).trans_eq (hK t u)
      apply le_trans (mul_le_of_le_one_right zero_le (ih _ _)); dsimp [killed]; split_ifs <;> simp
  refine ⟨(sum_le_sum fun u _ ↦ mul_le_of_le_one_right zero_le (hb _ _ _)).trans_eq hμ, ?_, ?_, ?_⟩
  · dsimp only [bridge]; rw [← sum_div]; split_ifs with hz
    · simp [hz]
    · exact div_self hz
  · intro i hi u; dsimp only [bridge]; rw [← sum_div, ← next_h K A n hi]; split_ifs <;> simp_all
  · rw [total, sum_eq_zero_iff]; simp

omit [Fintype V] [DecidableEq V] in
private lemma extend_weight (a : V → ℝ≥0) (T : ℕ → V → V → ℝ≥0) (k : ℕ) (w : Fin (k + 2) → V) :
    pathWeight a T (k + 1) w =
      pathWeight a T k (Fin.init w) * T k (w (Fin.last k).castSucc) (w (Fin.last (k + 1))) := by
  simp only [pathWeight, Fin.prod_univ_castSucc (n := k), Fin.val_castSucc, Fin.val_last, mul_assoc]
  rfl

private lemma bridge_prefix (t : ℕ) (ht : t ≤ n) (w : Fin (t + 1) → V) :
    pathWeight (bridge μ K A n).1 (bridge μ K A n).2 t w =
      pathWeight μ (killed K A) t w * h K A n t (w (Fin.last t)) / mass μ K A n := by
  induction t with
  | zero => simp [pathWeight, bridge]
  | succ t ih =>
    rw [extend_weight, ih (by omega) (Fin.init w), extend_weight μ]
    have hv := intertwine μ K A n (show t < n by omega)
      (w (Fin.last t).castSucc) (w (Fin.last (t + 1)))
    change _ * h K A n t (w (Fin.last t).castSucc) / _ * _ = _
    rw [div_mul_eq_mul_div, mul_assoc, hv, ← mul_assoc]

/-- **Product of bridge transitions is the conditioned path law.**
On a finite state set, for nonnegative initial weights $μ$, step weights $K$, masks $A_i$ and
$n$ steps, the product of the bridge start and its $n$ transitions equals the original path
weight divided by $Z$ if every mask is satisfied, and zero otherwise. Summed over all paths
this is one for $Z>0$ and zero for $Z=0$. For probability inputs it is exactly conditioning on
survival, not independent per-step resampling on the currently allowed neighbors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, concerns unnormalized survival of a fixed-mask regular walk. The
normalized pathwise product identity is derived here. -/
theorem bridge_paths :
    let B := bridge μ K A n
    (∀ w, pathWeight B.1 B.2 n w =
      (if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0) / mass μ K A n) ∧
      ∑ w, pathWeight B.1 B.2 n w = if mass μ K A n = 0 then 0 else 1 := by
  intro B
  have hx (w) := bridge_prefix μ K A n n le_rfl w
  simp only [h, Nat.sub_self, backwardVec, masked_path] at hx
  refine ⟨hx, ?_⟩
  simp_rw [show ∀ w, pathWeight B.1 B.2 n w = _ from hx]
  rw [← sum_div, ← total]; split_ifs <;> simp_all

/-- **Surviving-path PMF and its state marginals.**
For a finite state space, nonnegative initial and transition weights, masks through time $n$
and strictly positive surviving weight $Z$, there is a PMF whose atom at each path equals its
bridge product. At any $t≤n$, the probability of state $u$ is the forward weight that reaches
$u$ having passed earlier masks, times its backward probability of passing the current and
remaining masks, divided by $Z$. For general weights these factors are masses; when the input
laws are stochastic they have their usual probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, propagates prefix mass. The bridge PMF and its smoothing identity are
derived here using the finite forward–backward formula. -/
theorem exists_law (hz : mass μ K A n ≠ 0) :
    let B := bridge μ K A n
    ∃ L : PMF (Fin (n + 1) → V), (∀ w, L w = ((pathWeight B.1 B.2 n w : ℝ≥0) : ℝ≥0∞)) ∧
      ∀ t : Fin (n + 1), ∀ u, (L.map (fun w ↦ w t)) u =
        ↑(forwardVec μ (killed K A) t u * h K A n t u / mass μ K A n : ℝ≥0) := by
  intro B
  have hn := (bridge_paths μ K A n).2
  rw [ite_eq_right hz] at hn
  let L := PMF.ofFintype (fun w ↦ ((pathWeight B.1 B.2 n w : ℝ≥0) : ℝ≥0∞)) (by exact_mod_cast hn)
  refine ⟨L, fun _ ↦ rfl, fun t u ↦ ?_⟩
  rw [PMF.map_apply, tsum_fintype]
  have hh := sum_ite_pathWeight_mul μ (killed K A) (fun v ↦ if v ∈ A n then 1 else 0)
    (t := t.val) (n := n) (by omega) u
  simp_rw [masked_path] at hh
  have hf (w : Fin (n + 1) → V) :
      (if u = w t then L w else 0) = ↑((if w t = u then
        (if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0) else 0) / mass μ K A n : ℝ≥0) := by
    by_cases he : w t = u
    · simp only [he, ite_true, L, PMF.ofFintype_apply]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) ((bridge_paths μ K A n).1 w)
    · simp [he, Ne.symm he]
  calc _ = ∑ w : Fin (n + 1) → V, ↑((if w t = u then
        (if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0) else 0) / mass μ K A n : ℝ≥0) := by
          apply sum_congr rfl; intro w _
          exact (show (if u = w t then L w else 0) = _ from hf w) ▸ (by split_ifs <;> rfl)
       _ = _ := by norm_cast; rw [← sum_div, hh]; rfl

/-- **Filtering the original PMF gives the bridge product.**
For finite states, a normalized start $μ$, stochastic time-dependent kernels $K$, masks $A$
and horizon $n$, let $Z>0$ be the survival probability. The original path PMF assigns to
each sequence its Markov product. Its mass on the survival event is exactly $Z$, and its
conditional PMF on that event assigns each path the product of the bridge transitions and
bridge start. No independence of the vertex observations is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96, identifies the survival probability in the fixed-mask uniform-start
case. Identification of the filtered path PMF is proved here. -/
theorem filter_eq_bridge (hμ : ∑ u, μ u = 1) (hK : ∀ i u, ∑ v, K i u v = 1)
    (hz : mass μ K A n ≠ 0) :
    let S : Set (Fin (n + 1) → V) := {w | ∀ i, w i ∈ A i.val}
    let B := bridge μ K A n
    ∃ O : PMF (Fin (n + 1) → V), (∀ w, O w = ↑(pathWeight μ K n w)) ∧
      O.toOuterMeasure S = ↑(mass μ K A n) ∧ ∃ hS : ∃ w ∈ S, w ∈ O.support,
        ∀ w, (O.filter S hS) w = ↑(pathWeight B.1 B.2 n w) := by
  classical
  intro S B
  have back (r i : ℕ) (u : V) : backwardVec K (fun _ ↦ 1) r i u = 1 := by
    induction r generalizing i u with
    | zero => rfl
    | succ r ih => simp only [backwardVec, ih, mul_one, hK]
  have hn := sum_pathWeight_mul_eq_sum_mul_backwardVec μ K (fun _ ↦ 1) n
  simp only [mul_one, back, hμ] at hn
  let O := PMF.ofFintype (fun w ↦ (↑(pathWeight μ K n w) : ℝ≥0∞)) (by exact_mod_cast hn)
  let wt (w : Fin (n + 1) → V) := if ∀ i, w i ∈ A i.val then pathWeight μ K n w else 0
  have hind (w) : S.indicator (⇑O) w = ↑(wt w) := by
    by_cases hw : ∀ i, w i ∈ A i.val <;> simp [S, wt, hw, O]
  have hzsum : ∑' w, S.indicator (⇑O) w = ↑(mass μ K A n) := by
    rw [tsum_fintype]; simp_rw [hind]; rw [← ENNReal.ofNNReal_finsetSum]
    exact congrArg _ (total μ K A n).symm
  have hex : ¬∀ w : Fin (n + 1) → V, (∀ i, w i ∈ A i.val) → pathWeight μ K n w = 0 :=
    fun h ↦ hz ((normalization μ K A n hμ hK).2.2.2.mpr h)
  push Not at hex
  obtain ⟨w, hw, hp⟩ := hex
  have hs : w ∈ O.support := (PMF.mem_support_iff O w).mpr (by
    change (↑(pathWeight μ K n w) : ℝ≥0∞) ≠ 0; exact_mod_cast hp)
  refine ⟨O, fun _ ↦ rfl, (PMF.toOuterMeasure_apply O S).trans hzsum, ⟨w, hw, hs⟩, fun z ↦ ?_⟩
  rw [PMF.filter_apply, hind, hzsum, (bridge_paths μ K A n).1 z, ENNReal.coe_div hz, div_eq_mul_inv]

open Matrix in
/-- **Fixed-mask uniform-start survival in row-vector form.**
Let $M$ be a nonnegative matrix on a finite state space, $u$ the constant row vector with
entries $1/|V|$, and $P$ the diagonal indicator of a fixed allowed set. The backward normalizer
for $n$ transitions is the sum of the entries of $uP(MP)^n$. For a nonempty state space and a
stochastic matrix this is the probability that all $n+1$ visits lie in the set; the algebraic
identity itself holds for arbitrary nonnegative weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.20, p. 96: the source uses $t$ visited vertices of a regular walk and $t-1$
transitions. Here the backward normalizer recovers that row sum with $n=t-1$, without invoking
Claim 4.21's operator bound. -/
theorem uniform_fixed (M : Matrix V V ℝ≥0) (S : Finset V) (n : ℕ) :
    let u := fun _ : V ↦ (Fintype.card V : ℝ≥0)⁻¹
    let P := Matrix.diagonal (fun v ↦ if v ∈ S then (1 : ℝ≥0) else 0)
    mass u (fun _ ↦ M) (fun _ ↦ S) n = ∑ v, ((u ᵥ* P) ᵥ* (M * P) ^ n) v := by
  intro u P
  let g := fun v ↦ if v ∈ S then (1 : ℝ≥0) else 0
  let T := killed (fun _ ↦ M) (fun _ ↦ S)
  have he (k : ℕ) : (fun v ↦ forwardVec u T k v * g v) = (u ᵥ* P) ᵥ* (M * P) ^ k := by
    induction k with
    | zero => funext v; simp [forwardVec, P, g, vecMul_diagonal]
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ← ih, ← vecMul_vecMul]; funext v
      dsimp only [P]; rw [vecMul_diagonal]; apply congrArg (· * g v)
      simp only [forwardVec, vecMul, dotProduct, T, killed, g, ite_mul, mul_ite, mul_one,
        mul_zero, zero_mul]
  change (∑ v, u v * backwardVec T g n 0 v) = _
  rw [← sum_pathWeight_mul_eq_sum_mul_backwardVec, sum_pathWeight_mul, ← he]

end MathlibExt.Probability.SurvivingWalk
