/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact-length reachability from absolute spectral contraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122. The exercise asks for an asymptotic diameter bound. The exact-length
route statements, centered two-set estimate, and finite cutoff are proved here for the supplied
regular rotation graph.
-/

public section

namespace MathlibExt.Combinatorics.SpectralReachability

open Finset Matrix RotationMap SpectralExpander EndpointMapMultigraph

variable {V K : Type*} (G : RotationMap V K)

/-- **A walk of exactly the prescribed length.**
From a vertex $u$ of an undirected rotation, zero steps reach only $u$. A positive length
selects an actual label at $u$ and continues from its endpoint. A loop costs one step, and
shorter walks do not qualify unless the rotation permits extending them to the required length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, concerns shortest distances. This exact-length relation is used
here to make the stronger walk guarantee explicit. -/
@[expose] def HasRoute : ℕ → V → V → Prop
  | 0, u, v => u = v
  | t + 1, u, v => ∃ k, HasRoute t (G.rot (u, k)).1 v

/-- **Simple support of the labeled walk.**
Distinct vertices are joined when some label connects them. Reverse labels ensure symmetry;
parallel edges are collapsed and loops omitted only in this simple graph for measuring distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122. This forgetful simple support is used for the diameter conclusion
rather than to calculate the spectral walk matrix. -/
@[expose] def support : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ k, (G.rot (u, k)).1 = v
  symm := ⟨fun u v ⟨hn, k, hk⟩ ↦ by
    refine ⟨hn.symm, (G.rot (u, k)).2, ?_⟩
    rw [← hk]; exact congrArg Prod.fst (G.rot_rot _)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma route_walk {t u v} (h : HasRoute G t u v) :
    ∃ p : (support G).Walk u v, p.length ≤ t := by
  induction t generalizing u with
  | zero => change u = v at h; subst u; exact ⟨.nil, le_rfl⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := h; obtain ⟨p, hp⟩ := ih hk
    by_cases eq : u = (G.rot (u, k)).1
    · revert p; rw [← eq]; exact fun p hp ↦ ⟨p, hp.trans (Nat.le_succ _)⟩
    · exact ⟨.cons ⟨eq, k, rfl⟩ p, Nat.succ_le_succ hp⟩

variable [Fintype V] [DecidableEq V] [Fintype K]

private lemma mass_nonneg (t : ℕ) (u : V) (T : Finset V) :
    0 ≤ (G.adjMatrix ^ t *ᵥ indicator T) u := by
  induction t generalizing u with
  | zero => simp [indicator]; split <;> norm_num
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, adjMatrix_mulVec_apply]; exact sum_nonneg fun _ _ ↦ ih _

private lemma mass_pos (t : ℕ) (u : V) (T : Finset V) :
    0 < (G.adjMatrix ^ t *ᵥ indicator T) u ↔ ∃ v ∈ T, HasRoute G t u v := by
  induction t generalizing u with
  | zero => by_cases hu : u ∈ T <;> simp [indicator, HasRoute, hu]
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, adjMatrix_mulVec_apply,
      sum_pos_iff_of_nonneg (fun k _ ↦ mass_nonneg G _ _ _)]
    simp only [mem_univ, true_and, ih, HasRoute]; aesop

/-- **Positive matrix entries characterize exact-length routes.**
For finite vertex and label types and decidable vertex equality, the $(u,v)$ entry of the
$t$th multiplicity adjacency power is positive if and only if a label walk of exactly $t$
steps joins $u$ to $v$. Neither positive degree nor a spectral assumption is required here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks about diameter. This support criterion is proved for the
labeled rotation, including periodic walks. -/
theorem entry_pos_iff_route (t : ℕ) (u v : V) : 0 < (G.adjMatrix ^ t) u v ↔ HasRoute G t u v := by
  have hi : indicator ({v} : Finset V) = Pi.single v 1 := by
    ext i; simp [indicator, Pi.single_apply]
  simpa [hi, mulVec_single_one] using mass_pos G t u {v}

private lemma power_bound {l : ℝ} (h : G.IsNDLambdaGraph l) (t : ℕ) :
    let d : ℝ := Fintype.card K
    let B := G.adjMatrix ^ t
    B *ᵥ (1 : V → ℝ) = d ^ t • (1 : V → ℝ) ∧ IsSpectralBound B ((d * l) ^ t) := by
  let A := G.adjMatrix
  let d : ℝ := Fintype.card K
  have col (x : V → ℝ) : ∑ i, (A *ᵥ x) i = d * ∑ i, x i := by
    rw [← one_dotProduct (A *ᵥ x)]
    rw [dotProduct_mulVec, ← mulVec_transpose, G.adjMatrix_transpose, G.adjMatrix_mulVec_one,
      smul_dotProduct, one_dotProduct, smul_eq_mul]
  induction t with
  | zero => simp [IsSpectralBound]
  | succ t ih =>
    obtain ⟨hr, hb⟩ := ih
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [pow_succ', ← mulVec_mulVec, hr, mulVec_smul, G.adjMatrix_mulVec_one, smul_smul, pow_succ]
    · rw [pow_succ, ← mulVec_mulVec]
      have e := hb (A *ᵥ x) (by rw [col, hx, mul_zero])
      have b := h.2 x hx
      convert e.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _)) using 1
      rw [pow_succ]; ring

private lemma arithmetic {s t n l : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : 0 < n)
    (hsn : s ≤ n) (htn : t ≤ n)
    (mix : s * t / n ≤ l * √(s * (1 - s / n)) * √(t * (1 - t / n))) :
    s * t ≤ l ^ 2 * (n - s) * (n - t) := by
  have ns : 0 ≤ n - s := sub_nonneg.mpr hsn
  have nt : 0 ≤ n - t := sub_nonneg.mpr htn
  rcases hs.eq_or_lt with e | hs
  · rw [← e]; simp only [zero_mul, sub_zero, ge_iff_le]; positivity
  rcases ht.eq_or_lt with e | ht
  · rw [← e]; simp only [mul_zero, sub_zero, ge_iff_le]; positivity
  have sqs : 0 ≤ s * (1 - s / n) := mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one hn).mpr hsn))
  have sqt : 0 ≤ t * (1 - t / n) := mul_nonneg ht.le (sub_nonneg.mpr ((div_le_one hn).mpr htn))
  have hq := pow_le_pow_left₀ (by positivity) mix 2
  rw [mul_pow, mul_pow, Real.sq_sqrt sqs, Real.sq_sqrt sqt] at hq
  field_simp at hq
  exact hq

/-- **An exact-length obstruction for a pair of sets.**
Suppose a finite undirected rotation with positive degree on $N>0$ vertices has normalized
mean-zero Euclidean contraction at most $λ\ge0$ and decidable vertex equality. If no labeled
walk of exactly $t$ steps goes from $S$ to $T$, then
$|S||T|\le λ^{2t}(N-|S|)(N-|T|)$. Sets may overlap; their complement sizes are real
subtractions of actual cardinalities. Strict violation guarantees a walk, not just a short path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks for an asymptotic diameter bound. This finite set-pair
obstruction applies the centered mixing estimate of §4.1, Lemma 4.15, to a matrix power; it is
not stated in the exercise. -/
theorem no_route [Nonempty V] [Nonempty K] {l : ℝ} (h : G.IsNDLambdaGraph l)
    (t : ℕ) (S T : Finset V) (miss : ∀ u ∈ S, ∀ v ∈ T, ¬HasRoute G t u v) :
    (S.card : ℝ) * T.card ≤ l ^ (2 * t) * ((Fintype.card V : ℝ) - S.card) *
      ((Fintype.card V : ℝ) - T.card) := by
  let n : ℝ := Fintype.card V
  let d : ℝ := Fintype.card K
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨hr, hb⟩ := power_bound G h t
  have hm := abs_indicator_dotProduct_mulVec_sub_le (by rw [transpose_pow, G.adjMatrix_transpose])
    (pow_nonneg (mul_nonneg hd.le h.1) t) hr hb S T
  have zero : indicator S ⬝ᵥ (G.adjMatrix ^ t *ᵥ indicator T) = 0 := by
    apply sum_eq_zero; intro i _
    by_cases hi : i ∈ S
    · have hz : (G.adjMatrix ^ t *ᵥ indicator T) i = 0 := by
        apply le_antisymm _ (mass_nonneg G _ _ _)
        apply le_of_not_gt; rw [mass_pos]; rintro ⟨v, hv, hr⟩; exact miss i hi v hv hr
      simp [hz]
    · simp [indicator, hi]
  rw [zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hm
  have m := hm
  change d ^ t * S.card * T.card / n ≤ (d * l) ^ t * _ * _ at m
  rw [mul_pow] at m
  have clean : (S.card : ℝ) * T.card / n ≤
      l ^ t * √(S.card * (1 - S.card / n)) * √(T.card * (1 - T.card / n)) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hd t)).mp; convert m using 1 <;> ring
  rw [show 2 * t = t * 2 by omega, pow_mul]
  exact arithmetic (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn (Nat.cast_le.mpr S.card_le_univ)
    (Nat.cast_le.mpr T.card_le_univ) clean

/-- **Enumerate the exact-time frontier.**
From a finite set of starting vertices, take the image of every current vertex-label pair
under the endpoint map at every step. The rotation needs finite labels and decidable vertex
equality, but not a finite ambient vertex type. Previously seen vertices are not carried over
unless the next step can reach them again.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks about shortest paths. Here the exact-time frontier is
explicitly enumerated, not a ball of radius at most $t$. -/
@[expose] def frontier : ℕ → Finset V → Finset V
  | 0, S => S
  | t + 1, S => frontier t ((S ×ˢ univ).image fun p ↦ (G.rot p).1)

omit [Fintype V] in
/-- **Membership is reachability, not just a positive mass bound.**
For finite labels and decidable vertex equality, a vertex lies in the frontier at step $t$
exactly when some starting vertex has a length-$t$ labeled walk to it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122. This finite support interpretation is verified here for rotation
maps with arbitrary loops, parallel labels and periods. -/
theorem mem_frontier (t : ℕ) (S : Finset V) (v : V) :
    v ∈ frontier G t S ↔ ∃ u ∈ S, HasRoute G t u v := by
  induction t generalizing S with
  | zero => simp [frontier, HasRoute]
  | succ t ih =>
    rw [frontier, ih]; simp only [mem_image, Prod.exists, mem_product, mem_univ, and_true, HasRoute]
    constructor
    · rintro ⟨_, ⟨u, k, hu, rfl⟩, hr⟩; exact ⟨u, hu, k, hr⟩
    · rintro ⟨u, hu, k, hr⟩; exact ⟨_, ⟨u, k, hu, rfl⟩, hr⟩

/-- **A strict size-product test forces the frontier to hit the target.**
On a nonempty finite rotation graph of positive degree with decidable vertex equality and
absolute normalized norm bound $λ$, finite $S,T$ meet across a $t$-step walk whenever
$λ^{2t}(N-|S|)(N-|T|)<|S||T|$. The endpoint can be taken from the intersection of $T$ with
the enumerated exact-time frontier, with no disjointness assumption on the two sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks about diameter. This set-to-set strict cutoff is derived here;
equality need not suffice. -/
theorem frontier_hits [Nonempty V] [Nonempty K] {l : ℝ} (h : G.IsNDLambdaGraph l)
    (t : ℕ) (S T : Finset V) (strict : l ^ (2 * t) * ((Fintype.card V : ℝ) - S.card) *
      ((Fintype.card V : ℝ) - T.card) < (S.card : ℝ) * T.card) :
    ((frontier G t S) ∩ T).Nonempty := by
  by_contra hempty
  apply strict.not_ge (no_route G h t S T ?_)
  intro u hu v hv hr
  exact hempty ⟨v, mem_inter.mpr ⟨(mem_frontier ..).mpr ⟨u, hu, hr⟩, hv⟩⟩

/-- **Uniformly centered transition probabilities at a specified time.**
For a nonempty finite undirected rotation of positive degree $d$, with decidable vertex
equality and absolute normalized mean-zero contraction bound $λ$, the probability of reaching
$v$ at step $t$ from $u$ differs from $1/N$ by at most $(1-1/N)λ^t$. This pointwise bound
includes coincident endpoints, periodic obstructions, and the zero-step matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15, pp. 89–90, gives one-step edge mixing; §4.5, Problem 4.2(3), p. 122, asks about
diameter. The exact finite singleton estimate at a prescribed time is derived here by retaining
both centered indicator norms. -/
theorem pointwise [Nonempty V] [Nonempty K] {l : ℝ} (h : G.IsNDLambdaGraph l) (t : ℕ) (u v : V) :
    let d : ℝ := Fintype.card K
    let n : ℝ := Fintype.card V
    |((d⁻¹ • G.adjMatrix) ^ t) u v - 1 / n| ≤ l ^ t * (1 - 1 / n) := by
  intro d n
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : 1 ≤ n := by
    dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V) : 1 ≤ Fintype.card V)
  have hf : 0 ≤ 1 - 1 / n := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn)
  obtain ⟨hr, hb⟩ := power_bound G h t
  have m := abs_indicator_dotProduct_mulVec_sub_le (by rw [transpose_pow, G.adjMatrix_transpose])
    (pow_nonneg (mul_nonneg hd.le h.1) t) hr hb {u} {v}
  have hi (i : V) : indicator ({i} : Finset V) = Pi.single i 1 := by
    ext j; simp [indicator, Pi.single_apply]
  simp only [hi, single_one_dotProduct, mulVec_single_one, col_apply, card_singleton,
    Nat.cast_one, mul_one, one_mul] at m
  change |(G.adjMatrix ^ t) u v - d ^ t / n| ≤ (d * l) ^ t * √(1 - 1 / n) * √(1 - 1 / n) at m
  rw [mul_assoc, Real.mul_self_sqrt hf, mul_pow] at m
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, inv_pow]
  have hz : (d ^ t)⁻¹ * (G.adjMatrix ^ t) u v - 1 / n =
      (d ^ t)⁻¹ * ((G.adjMatrix ^ t) u v - d ^ t / n) := by field_simp
  rw [hz, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hd t)), inv_mul_le_iff₀ (pow_pos hd t)]
  simpa [mul_assoc] using m

/-- **All pairs communicate at the same exact time.**
For a finite undirected rotation of positive degree on $N>0$ vertices with decidable vertex
equality and normalized mean-zero norm bound $λ$, if $(N-1)λ^t<1$ then every ordered vertex
pair admits a labeled walk of exactly $t$ steps, and the simple support has diameter at most
$t$. The strict inequality matters, for instance for a single edge alternating between two sides.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks about shortest paths. The uniform exact-time condition here
comes from applying the finite set bound to singleton sets. -/
theorem all_pairs [Nonempty V] [Nonempty K] {l : ℝ} (h : G.IsNDLambdaGraph l) (t : ℕ)
    (cut : ((Fintype.card V : ℝ) - 1) * l ^ t < 1) :
    (∀ u v, HasRoute G t u v) ∧ (support G).ediam ≤ t := by
  have nn : 0 ≤ (Fintype.card V : ℝ) - 1 := by
    apply sub_nonneg.mpr; exact_mod_cast (Fintype.card_pos (α := V) : 1 ≤ Fintype.card V)
  have all (u v : V) : HasRoute G t u v := by
    by_contra miss
    have hm := no_route G h t {u} {v} (by simpa using miss)
    simp only [card_singleton, Nat.cast_one, one_mul] at hm
    rw [Nat.mul_comm 2 t, pow_mul] at hm
    have small := (sq_lt_sq₀ (mul_nonneg nn (pow_nonneg h.1 t)) zero_le_one).mpr cut
    nlinarith only [hm, small]
  refine ⟨all, SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := route_walk G (all u v)
  exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

/-- **Logarithmic diameter with an explicit integer cutoff.**
Suppose $N\ge2$ vertices carry a regular undirected rotation of positive finite degree with
normalized real mean-zero contraction at most $0<λ<1$ and decidable vertex equality. Every
pair is joined by a labeled walk of exactly $t$ steps for
$t=1+\lfloor \log(N-1)/(-\log λ)\rfloor$, and the simple support's diameter is at most $t$.
The extra step enforces the strict inequality even when the logarithmic ratio is integral.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(3), p. 122, asks for diameter of order $\log_{1/λ}N$. This specific integer
cutoff and exact-time conclusion are proved here for $0<λ<1$; zero contraction is instead covered
by the undivided singleton criterion. -/
theorem logarithmic_diameter [Nonempty K] {l : ℝ} (h : G.IsNDLambdaGraph l) (h0 : 0 < l)
    (h1 : l < 1) (hn : 2 ≤ Fintype.card V) :
    let t := ⌊Real.log ((Fintype.card V : ℝ) - 1) / (-Real.log l)⌋₊ + 1
    (∀ u v, HasRoute G t u v) ∧ (support G).ediam ≤ t := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let z := (Fintype.card V : ℝ) - 1
  have hz : 0 < z := by
    dsimp [z]; have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  let t := ⌊Real.log z / (-Real.log l)⌋₊ + 1
  apply all_pairs G h t
  have hlog := Real.log_neg h0 h1
  have hh : Real.log z / (-Real.log l) < (t : ℝ) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (Real.log z / (-Real.log l))
  have hi := (div_lt_iff₀ (neg_pos.mpr hlog)).mp hh
  apply (Real.log_lt_log_iff (mul_pos hz (pow_pos h0 t)) zero_lt_one).mp
  rw [Real.log_mul hz.ne' (pow_pos h0 t).ne', Real.log_pow, Real.log_one]; linarith

end MathlibExt.Combinatorics.SpectralReachability
