/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# A uniform median hitting bound from mixing on a regular directed graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, Lemma 2.51 and Corollary 2.52, pp. 35–38; the book deduces a median
hitting bound from mixing; the rounded step count is proved here. -/

public section

namespace MathlibExt.Combinatorics.MixingBlockHitting

open Finset Matrix Real
open MathlibExt.Combinatorics.SpectralExpander (IsSpectralBound)

variable {V D J K : Type*}

private noncomputable def avg [Fintype J] (f : J → ℝ) := (∑ i, f i) / Fintype.card J
private theorem avg_equiv [Fintype J] [Fintype K] (e : J ≃ K) (f : K → ℝ) :
    avg f = avg (fun x ↦ f (e x)) := by rw [avg, avg, e.sum_comp, Fintype.card_congr e]
private theorem avg_pair [Fintype J] [Fintype K] (f : J × K → ℝ) :
    avg f = avg (fun j ↦ avg (fun k ↦ f (j,k))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]; ring
private theorem avg_mono [Fintype J] {f g : J → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)
private theorem avg_const [Fintype J] [Nonempty J] (x : ℝ) : avg (fun _ : J ↦ x) = x := by
  simp [avg, Fintype.card_ne_zero]
private theorem avg_group [Fintype J] [Fintype V] [DecidableEq V] (f : J → V) (h : V → ℝ) :
    avg (fun i ↦ h (f i)) = ∑ x, h x * avg (fun i ↦ if f i = x then 1 else 0) := by
  simp only [avg, ← mul_div_assoc, ← sum_div, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]; simp

variable [Fintype D] [Nonempty D] [Fintype V] [Nonempty V] [DecidableEq V]

/-- **Normalized directed transition matrix.** In a finite walk with a common nonempty label
set, entry $(y,x)$ is the fraction of outgoing labels at $x$ that lead to $y$. Columns sum
to one; the additional row-sum condition in the results below is in-degree regularity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36, the random-walk matrix; the book multiplies a probability row by the walk
matrix; here probability columns use destination-first entries counting uniform outgoing
labels. -/
noncomputable def transition (s : V → D → V) : Matrix V V ℝ := of fun y x ↦
  ((univ.filter fun d ↦ s x d = y).card : ℝ) / Fintype.card D

omit [Nonempty D] [Fintype V] [Nonempty V] in
private theorem trans_avg (s : V → D → V) (x y) :
    transition s y x = avg (fun d ↦ if s x d = y then 1 else 0) := by simp [transition, avg]
omit [Nonempty V] in
private theorem column (s : V → D → V) (x : V) : ∑ y, transition s y x = 1 := by
  simp only [transition, of_apply, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp [Fintype.card_ne_zero]

/-- **Endpoint mass from a specified start.**
For a walk on vertices $V$ with outgoing labels $D$, average over all length-$t$ label strings.
The event here is that the final vertex, not some earlier vertex, is the target. Every string is
followed starting from $x$. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Lemma 2.51 and Corollary 2.52, pp. 37–38; the proof uses the endpoint law from each
start; here it is an average over finite label strings. -/
noncomputable def endMass (s : V → D → V) (t : ℕ) (x j : V) : ℝ :=
  avg fun l : Fin t → D ↦ if (List.ofFn l).foldl s x = j then 1 else 0

omit [Nonempty D] in
private theorem avg_append (t l : ℕ) (f : List D → ℝ) :
    avg (fun v : Fin (t + l) → D ↦ f (List.ofFn v)) = avg (fun a : Fin t → D ↦
      avg (fun b : Fin l → D ↦ f (List.ofFn a ++ List.ofFn b))) := by
  rw [avg_equiv (Fin.appendEquiv t l), avg_pair]
  change avg (fun a : Fin t → D ↦ avg (fun b : Fin l → D ↦ f (List.ofFn (Fin.append a b)))) = _
  simp only [List.ofFn_fin_append]

omit [Nonempty D] [Nonempty V] in
private theorem endpoint_succ (s : V → D → V) (t : ℕ) (x : V) :
    endMass s (t+1) x = transition s *ᵥ endMass s t x := by
  funext y; unfold endMass
  rw [avg_append t 1 (fun l ↦ if l.foldl s x = y then 1 else 0)]
  have eq (v : Fin t → D) : avg (fun b : Fin 1 → D ↦
      if (List.ofFn v ++ List.ofFn b).foldl s x = y then 1 else 0) =
      transition s y ((List.ofFn v).foldl s x) := by
    rw [trans_avg, avg_equiv (Equiv.funUnique (Fin 1) D).symm]
    simp [List.foldl_append, List.ofFn_succ]
  simp_rw [eq]; exact avg_group _ _

omit [Nonempty V] in
private theorem preserve (s : V → D → V) (f : V → ℝ) : ∑ y, (transition s *ᵥ f) y = ∑ y, f y := by
  simp only [mulVec, dotProduct]; rw [sum_comm]; simp only [← sum_mul, column, one_mul]

/-- **Mixing from an arbitrary probability column.**
Suppose the labelled walk on $N>0$ vertices has row sums one in its normalized transition matrix
$M$ and has Euclidean contraction factor $\lambda\ge0$ on zero-sum vectors. For any starting
probability column $p$, the squared distance from uniform after $t$ transitions is at most
$\lambda^{2t}$ times its initial value, and that initial squared distance is at most one. This
does not require matrix symmetry. The hypothesis $\lambda\ge0$ is kept from the source; the proof
does not use it. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Lemma 2.51, p. 37; states ‖πMᵗ−u‖₂ ≤ λ(G)ᵗ‖π−u‖₂ ≤ λ(G)ᵗ for regular digraphs. Here the
squared column-vector bound uses a supplied contraction; λ ≥ 0 is unused in this proof. -/
theorem mixing (s : V → D → V) (reg : ∀ y, ∑ x, transition s y x = 1) {lam : ℝ}
    (_hl : 0 ≤ lam) (hs : IsSpectralBound (transition s) lam) (p : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) (t : ℕ) :
    let u : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
    let v := (transition s ^ t) *ᵥ p - u
    v ⬝ᵥ v ≤ (lam ^ t)^2 * ((p-u) ⬝ᵥ (p-u)) ∧ (p-u) ⬝ᵥ (p-u) ≤ 1 := by
  intro u v
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hu : ∑ i, u i = 1 := by simp [u, hn.ne']
  have hfix : transition s *ᵥ u = u := by ext i; simp [mulVec, dotProduct, u, ← sum_mul, reg]
  have hmass (k : ℕ) : ∑ i, ((transition s ^ k) *ᵥ p) i = 1 := by
    induction k with
    | zero => simpa using hm
    | succ k ih => rwa [pow_succ', ← mulVec_mulVec, preserve]
  constructor
  · dsimp only [v]; induction t with
    | zero => simp
    | succ t ih =>
      let w := (transition s ^ t) *ᵥ p - u
      have hw : ∑ i, w i = 0 := by simp [w, sum_sub_distrib, hmass, hu]
      have h1 := hs w hw
      rw [pow_succ', ← mulVec_mulVec, ← hfix, ← mulVec_sub]
      change (transition s *ᵥ w) ⬝ᵥ (transition s *ᵥ w) ≤ _
      exact h1.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg lam)).trans_eq (by
        rw [hfix, pow_succ']; ring))
  · have bound (i : V) : p i ≤ 1 := (single_le_sum (fun i _ ↦ hp i) (mem_univ i)).trans_eq hm
    have elem (i : V) : (p i - u i) * (p i - u i) =
        p i ^ 2 - (2 * p i) * (Fintype.card V : ℝ)⁻¹ + ((Fintype.card V : ℝ)⁻¹)^2 := by
      dsimp [u]; ring
    simp only [dotProduct, Pi.sub_apply, elem, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, hm, sum_const, card_univ, nsmul_eq_mul]
    have h2 : ∑ i, p i ^ 2 ≤ 1 := (sum_le_sum fun i _ ↦ show p i ^ 2 ≤ p i by
      nlinarith [mul_le_mul_of_nonneg_left (bound i) (hp i)]).trans_eq hm
    have hid : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹)^2 = (Fintype.card V : ℝ)⁻¹ := by
      field_simp
    rw [hid]; linarith [inv_pos.mpr hn]

/-- **Pointwise endpoint lower bound.**
On a finite regular directed walk with normalized zero-sum contraction factor $\lambda\ge0$, a
uniform string of $t$ labels from any fixed start ends at each specified vertex with probability
at least $1/N-\lambda^t$. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 38, the paragraph after Lemma 2.51: every entry of πMᵗ has mass at least
1/N − (1 − γ(G))ᵗ, stated there for t ≥ ln(N/ε)/γ(G); here for every t and any contraction
bound λ ≥ 0 in place of λ(G). -/
theorem endpoint_lower (s : V → D → V) (reg : ∀ y, ∑ x, transition s y x = 1) {lam : ℝ}
    (hl : 0 ≤ lam) (hs : IsSpectralBound (transition s) lam) (t : ℕ) (x j : V) :
    (Fintype.card V : ℝ)⁻¹ - lam ^ t ≤ endMass s t x j := by
  let p (i : V) : ℝ := if x = i then 1 else 0
  have hpow (k : ℕ) : (transition s ^ k) *ᵥ p = endMass s k x := by
    induction k with
    | zero => ext i; simp [endMass, avg, p]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, endpoint_succ]
  obtain ⟨h,h'⟩ := mixing s reg hl hs p
    (fun i ↦ by dsimp [p]; split_ifs <;> positivity) (by simp [p]) t
  rw [hpow] at h
  let w (i : V) := endMass s t x i - (Fintype.card V : ℝ)⁻¹
  have hle : w j * w j ≤ ∑ i, w i * w i :=
    single_le_sum (fun i _ ↦ mul_self_nonneg (w i)) (mem_univ j)
  have hh := hle.trans (h.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg (lam ^ t))))
  have ha : |w j| ≤ lam ^ t := (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hl t)).mp (by
    rw [sq_abs, sq (w j)]; simpa only [mul_one] using hh)
  have := (abs_le.mp ha).1; dsimp [w] at this; linarith

/-- **Visits along a realized label sequence.**
A walk visits the target if its start equals the target or some later state reached by following
a label equals it. The empty walk visits exactly its starting vertex. The vertex and label sets
are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35; uses a visit during a walk from i to j; here the path predicate
tests every position, including the start of an empty walk. -/
def visits (s : V → D → V) (j : V) : V → List D → Bool
  | x, [] => decide (x = j)
  | x, d :: l => decide (x = j) || visits s j (s x d) l

/-- **Probability of no visit by a given time.**
From a fixed initial vertex $x$, take a uniform length-$k$ label string and follow it without
restarting. Average the indicator that the target $j$ was missed throughout, including both time
zero and the final time $k$. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Corollary 2.52, pp. 35, 38; the book considers a visit by time t;
here the complementary event counts uninterrupted label strings. -/
noncomputable def missProb (s : V → D → V) (k : ℕ) (x j : V) : ℝ :=
  avg fun l : Fin k → D ↦ if visits s j x (List.ofFn l) then 0 else 1

omit [Fintype D] [Nonempty D] [Fintype V] [Nonempty V] in
private theorem visit_end (s : V → D → V) (j x : V) (l : List D) (h : l.foldl s x = j) :
    visits s j x l = true := by
  induction l generalizing x with
  | nil => simpa [visits] using h
  | cons d l ih => simp [visits, ih (s x d) h]

omit [Fintype D] [Nonempty D] [Fintype V] [Nonempty V] in
private theorem visits_append (s : V → D → V) (j x : V) (l k : List D) :
    visits s j x (l ++ k) = (visits s j x l || visits s j (l.foldl s x) k) := by
  induction l generalizing x with
  | nil => cases k <;> by_cases hx : x = j <;> simp [visits, hx]
  | cons d l ih => simp [visits, ih, Bool.or_assoc]

/-- **Missing consecutive blocks has a geometric tail.**
For the finite regular labelled walk, assume normalized contraction by $\lambda\ge0$ and
$\lambda^t\le1/(2N)$. From every start the probability of missing a fixed target across all $Lt$
steps is at most $(1-1/(2N))^L$. The blocks have independent labels; the initial vertex of a
later block is the preceding endpoint. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Corollary 2.52, p. 38; uses O(N) consecutive blocks; here λᵗ ≤ 1/(2N) gives miss
probability ≤(1−1/(2N))ᴸ for L blocks of one walk. -/
theorem block_miss_le (s : V → D → V) (reg : ∀ y, ∑ x, transition s y x = 1) {lam : ℝ}
    (hl : 0 ≤ lam) (hs : IsSpectralBound (transition s) lam) (t : ℕ)
    (ht : lam ^ t ≤ 1 / (2 * Fintype.card V)) (L : ℕ) (x j : V) :
    missProb s (L*t) x j ≤ (1 - 1 / (2 * (Fintype.card V : ℝ)))^L := by
  let a := 1 / (2 * (Fintype.card V : ℝ))
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have ha : 0 ≤ 1 - a := by dsimp [a]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have one (y : V) : missProb s t y j ≤ 1 - a := by
    have h1 := endpoint_lower s reg hl hs t y j
    have h2 : missProb s t y j ≤ 1 - endMass s t y j := by
      unfold endMass; rw [show 1 - avg (fun l : Fin t → D ↦
        if (List.ofFn l).foldl s y = j then 1 else 0) = avg (fun l : Fin t → D ↦
        1 - (if (List.ofFn l).foldl s y = j then 1 else 0)) by
          simp [avg, sum_sub_distrib, sub_div, Fintype.card_ne_zero]]
      apply avg_mono; intro l
      by_cases h : (List.ofFn l).foldl s y = j
      · simp [h, visit_end s j y _ h]
      · simp [h]; split <;> norm_num
    have hn' : (Fintype.card V : ℝ)⁻¹ = 2 * a := by dsimp [a]; ring
    change lam ^ t ≤ a at ht
    linarith only [h1, h2, ht, hn']
  induction L with
  | zero => simp [missProb, avg, visits]; split <;> norm_num
  | succ L ih =>
    rw [Nat.succ_mul, missProb, avg_append (L*t) t (fun l ↦ if visits s j x l then 0 else 1)]
    have eq (v : Fin (L*t) → D) : avg (fun l : Fin t → D ↦
        if visits s j x (List.ofFn v ++ List.ofFn l) then 0 else 1) =
        if visits s j x (List.ofFn v) then 0 else missProb s t ((List.ofFn v).foldl s x) j := by
      cases h : visits s j x (List.ofFn v) <;> simp [visits_append, h, missProb, avg_const]
    simp_rw [eq]; change _ ≤ (1-a)^(L+1); rw [pow_succ]
    apply le_trans (b := avg fun v : Fin (L*t) → D ↦
      (if visits s j x (List.ofFn v) then 0 else 1 : ℝ) * (1-a))
    · apply avg_mono; intro v; split <;> simp_all only [zero_mul, one_mul, le_refl]
    · change missProb s (L*t) x j ≤ (1-a)^L at ih
      simpa only [avg, missProb, ← sum_mul, div_mul_eq_mul_div] using
        mul_le_mul_of_nonneg_right ih ha

/-- **Explicit uniform median hitting bound.** For a finite regular directed walk with $N$
vertices and normalized Euclidean contraction $0\le\lambda<1$, set $\gamma=1-\lambda$.
After $2N\lceil\ln(2N)/\gamma\rceil$ steps the probability of having visited any specified
target from any specified start is at least one half. This bounds the median hitting time,
not the mean or the probability of simultaneous visits to every target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, and Corollary 2.52, p. 38; the book gives order O(N log N/γ);
here 2N⌈ln(2N)/γ⌉ steps suffice for each start–target pair. -/
theorem median_hit (s : V → D → V) (reg : ∀ y, ∑ x, transition s y x = 1) {lam : ℝ}
    (hl : 0 ≤ lam) (hlt : lam < 1) (hs : IsSpectralBound (transition s) lam) (x j : V) :
    let N := Fintype.card V
    let t := ⌈log (2 * (N : ℝ)) / (1-lam)⌉₊
    1 / 2 ≤ 1 - missProb s (2*N*t) x j := by
  intro N t
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos (α := V)
  have hn' : 0 < (2 * (N : ℝ)) := by positivity
  have ht : lam ^ t ≤ 1 / (2 * (N : ℝ)) := by
    have h := pow_le_pow_left₀ hl (show lam ≤ exp (lam-1) by linarith [add_one_le_exp (lam-1)]) t
    rw [← exp_nat_mul] at h
    have hc := (div_le_iff₀ (sub_pos.mpr hlt)).mp (Nat.le_ceil (log (2 * (N : ℝ)) / (1-lam)))
    rw [one_div, ← exp_log hn', ← exp_neg]; exact h.trans (exp_le_exp.mpr (by dsimp [t]; linarith))
  have h := block_miss_le s reg hl hs t ht (2*N) x j
  have hbase : 0 ≤ 1 - 1 / (2 * (N : ℝ)) := by rw [sub_nonneg, div_le_one hn']; linarith
  have hpow := pow_le_pow_left₀ hbase (show 1 - 1 / (2 * (N : ℝ)) ≤ exp (-1 / (2 * N)) by
    simpa only [neg_div, sub_eq_add_neg, add_comm] using add_one_le_exp (-(1 / (2 * (N : ℝ)))))
    (2*N)
  rw [← exp_nat_mul] at hpow
  have he : ((2*N : ℕ) : ℝ) * (-1 / (2 * N)) = -1 := by push_cast; field_simp
  rw [he, exp_neg] at hpow
  have hc : (exp 1)⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [add_one_le_exp 1]
  linarith [h.trans (hpow.trans hc)]

open scoped ENat

/-- **Worst-pair median hitting time.**
For a finite labelled digraph take, for each ordered pair of vertices, the least number of steps
for which the visit probability reaches one half, then maximize over pairs. Infinite time is
assigned if a pair never meets the threshold. The vertex and label sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35; defines the maximum over ordered pairs of the first time visit
probability reaches 1/2, not the mean first-visit time; here unattained thresholds give
infinity. -/
noncomputable def hittingTime (s : V → D → V) : ℕ∞ :=
  ⨆ (x : V) (j : V), ⨅ k : {k : ℕ // 1 / 2 ≤ 1 - missProb s k x j}, ((k : ℕ) : ℕ∞)

/-- **Hitting time from the incoming degree and spectral gap.** Let the $N$-vertex directed
multigraph have $|D|>0$ outgoing labels per vertex and exactly $|D|$ incoming arcs per vertex,
counting multiplicity. If its normalized operator contracts zero-sum vectors by a factor
$0\le\lambda<1$, its worst-pair median time is at most $2N\lceil\ln(2N)/(1-\lambda)\rceil$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Corollary 2.52, p. 38; states O(N log N/γ) for regular digraphs; the explicit bound
2N⌈ln(2N)/(1−λ)⌉ is proved here under equal incoming/outgoing degree and spectral contraction.
-/
theorem hittingTime_le (s : V → D → V)
    (hin : ∀ j, ∑ x, (univ.filter fun d ↦ s x d = j).card = Fintype.card D)
    {lam : ℝ} (hl : 0 ≤ lam) (hlt : lam < 1) (hs : IsSpectralBound (transition s) lam) :
    let N := Fintype.card V
    hittingTime s ≤ ((2 * N * ⌈log (2 * (N : ℝ)) / (1 - lam)⌉₊ : ℕ) : ℕ∞) := by
  have reg (j : V) : ∑ x, transition s j x = 1 := by
    simp only [transition, of_apply, ← sum_div, ← Nat.cast_sum, hin]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  dsimp only; unfold hittingTime
  refine iSup_le fun x ↦ iSup_le fun j ↦ ?_
  exact iInf_le (fun k : {k : ℕ // 1/2 ≤ 1 - missProb s k x j} ↦ ((k : ℕ) : ℕ∞))
    ⟨_, median_hit s reg hl hlt hs x j⟩

end MathlibExt.Combinatorics.MixingBlockHitting
