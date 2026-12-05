/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Rochet's theorem for lotteries and the Rochet price

One agent has a type in an arbitrary set; `u v w` is the gross utility of true type `v` from
the outcome assigned to report `w`, and a price `p w` is charged for report `w`. A price
implements `u` when truthful reporting is optimal for every type, and `u` is cyclically
monotone when every finite closed walk of types has nonnegative total gain, each step `w → v`
gaining `u v v - u v w`.

The Rochet price anchored at a type `a` is the infimum of the costs of the finite paths from
`a` to `v`, each edge weighted by its gain (`SocialChoiceMonotonicity.pathCosts`). The direct
step makes the costs nonempty, and appending the return step `v → a` closes any path, so cyclic
monotonicity bounds every cost below by minus the gain of the return step. Neither finiteness of
the type set nor a shortest path is used. The price implements `u` (`isImplementedBy_price`),
vanishes at the anchor (`price_self`), lies between minus the return-step gain and the
direct-step gain, and is the greatest implementing price that is zero at the anchor
(`IsImplementedBy.sub_le_price`).

Rochet's theorem for an arbitrary type set and gross utility,
`exists_isImplementedBy_iff_isCyclicallyMonotone`, follows: the Rochet price gives sufficiency,
and summing incentive constraints along a closed walk gives necessity. The deterministic,
several-agent form with the other reports held fixed is
`SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic`.

For finitely many alternatives `A`, an arbitrary type set `D ⊆ ℝ^A` and a rule `f` assigning
each report a lottery in `Convexity.StdSimplex ℝ A`, the gross expected utility of type `v`
reporting `w`, before any payment, is the dot product `v ⬝ᵥ f(w)` (`lotteryUtility`).
`rochet_wrap` is Rochet's theorem with the published cycle condition (3),
`∑ᵢ (vᵢ - vᵢ₊₁) ⬝ᵥ f(vᵢ) ≥ 0` for every `k ≥ 2` and `v₁, …, v_k` with `v_{k+1} = v₁`.
`isCyclicallyMonotone_iff_wrap` and `walkGain_eq_sum_source` convert between the
destination-valued closed walks used here and the published wrap-around sums; no reversal is
involved. The proofs do not use that lottery weights are nonnegative or sum to one.

## References

* I. Ashlagi, M. Braverman, A. Hassidim, and D. Monderer, "Monotonicity and implementability",
  *Econometrica* 78(5) (2010), 1749–1772, §2: the model on pp. 1751–1752, equations (1)–(3)
  and Theorem 1 on p. 1752.
* J.-C. Rochet, "A necessary and sufficient condition for rationalizability in a quasi-linear
  context", *Journal of Mathematical Economics* 16 (1987), 191–200.
-/

namespace MathlibExt.GameTheory.MechanismDesign.RochetLottery

section Abstract

variable {T : Type*} (u : T → T → ℝ)

/-- The gain of the step `w → v`: what true type `v` gains, before prices, by reporting `v`
rather than `w`. A price `p` satisfies the incentive constraint of `v` against `w` exactly
when `p v - p w ≤ gain u w v`. -/
def gain (w v : T) : ℝ := u v v - u v w

/-- The price `p` implements `u` truthfully: no type gains by any report. -/
def IsImplementedBy (p : T → ℝ) : Prop := ∀ v w : T, u v w - p w ≤ u v v - p v

/-- The total gain of the finite walk `c 0 → c 1 → ⋯ → c n`. -/
def walkGain {n : ℕ} (c : Fin (n + 1) → T) : ℝ :=
  ∑ k : Fin n, gain u (c k.castSucc) (c k.succ)

/-- Cyclic monotonicity of a gross utility: every closed finite walk has nonnegative total gain.
The walk has `n` steps and lists its repeated endpoint; types may repeat. Each step is valued by
the type at its end; `isCyclicallyMonotone_iff_wrap` shows the equivalence with the published
form, Ashlagi et al. (2010), (3). For a deterministic rule with several agents and the other
reports held fixed, the analogous condition is
`SocialChoiceMonotonicity.IsCyclicallyMonotone`. -/
def IsCyclicallyMonotone : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → T), c (Fin.last n) = c 0 → 0 ≤ walkGain u c

private theorem snoc_zero {n : ℕ} (c : Fin (n + 1) → T) (x : T) :
    (Fin.snoc c x : Fin (n + 1 + 1) → T) 0 = c 0 := by
  simp

/-- Appending one step to a walk adds the gain of that step. -/
theorem walkGain_snoc {n : ℕ} (c : Fin (n + 1) → T) (x : T) :
    walkGain u (Fin.snoc c x : Fin (n + 1 + 1) → T) =
      walkGain u c + gain u (c (Fin.last n)) x := by
  unfold walkGain
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

variable {u} in
/-- A cyclically monotone utility is weakly monotone: `gain u w v + gain u v w ≥ 0`
(Ashlagi et al. 2010, (2)). -/
theorem IsCyclicallyMonotone.gain_add_gain_nonneg (hcm : IsCyclicallyMonotone u) (v w : T) :
    0 ≤ gain u w v + gain u v w := by
  simpa [walkGain, Fin.sum_univ_two] using hcm 2 ![w, v, w] rfl

/-- **Destination form equals source form on a closed walk.** On a closed walk, the total gain
`∑ₖ (u (c (k+1)) (c (k+1)) - u (c (k+1)) (c k))`, in which the type at the end of each step
compares its own outcome with the outcome of the report at the start, equals
`∑ₖ (u (c k) (c k) - u (c (k+1)) (c k))`, in which the outcome of the report at the start is
evaluated by both the start type and the end type. -/
theorem walkGain_eq_sum_source {n : ℕ} (c : Fin (n + 1) → T) (hc : c (Fin.last n) = c 0) :
    walkGain u c =
      ∑ k : Fin n, (u (c k.castSucc) (c k.castSucc) - u (c k.succ) (c k.castSucc)) := by
  unfold walkGain gain
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ (fun j ↦ u (c j) (c j))
  have hq := Fin.sum_univ_castSucc (fun j ↦ u (c j) (c j))
  have he : u (c (Fin.last n)) (c (Fin.last n)) = u (c 0) (c 0) := by rw [hc]
  linarith

/-- Cyclic monotonicity in the published wrap-around form (Ashlagi et al. 2010, (3)): for
every `k ≥ 2` and types `v 0, …, v (k - 1)`, with `v k = v 0`, the sum
`∑ᵢ (u (v i) (v i) - u (v (i + 1)) (v i))` is nonnegative. Here `finRotate k` sends `i` to
`i + 1` modulo `k`. For a lottery rule the summand is `(vᵢ - vᵢ₊₁) ⬝ᵥ f(vᵢ)`. -/
def IsCyclicallyMonotoneWrap : Prop :=
  ∀ k, 2 ≤ k → ∀ v : Fin k → T,
    0 ≤ ∑ i : Fin k, (u (v i) (v i) - u (v (finRotate k i)) (v i))

private theorem finRotate_castSucc {m : ℕ} (j : Fin m) :
    finRotate (m + 1) j.castSucc = j.succ :=
  Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]; simp)

private theorem snoc_succ_eq_finRotate {m : ℕ} (v : Fin (m + 1) → T) (i : Fin (m + 1)) :
    (Fin.snoc v (v 0) : Fin (m + 1 + 1) → T) i.succ = v (finRotate (m + 1) i) := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, finRotate_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, finRotate_last]

private theorem castSucc_finRotate_of_closed {m : ℕ} (c : Fin (m + 1 + 1) → T)
    (hc : c (Fin.last (m + 1)) = c 0) (i : Fin (m + 1)) :
    c (finRotate (m + 1) i).castSucc = c i.succ := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [finRotate_castSucc, Fin.succ_castSucc]
  · rw [finRotate_last, Fin.succ_last, hc, Fin.castSucc_zero]

/-- **The two cycle conventions agree.** Cyclic monotonicity over closed walks is equivalent to
the published wrap-around form over `k ≥ 2` types. The list `v 0, …, v (k - 1)` corresponds to
the closed walk `v 0, …, v (k - 1), v 0`, and both forms charge the step `v i → v (i + 1)` to
type `v (i + 1)` reporting `v i`. Closed walks of length `0` and `1` have total gain `0`. -/
theorem isCyclicallyMonotone_iff_wrap : IsCyclicallyMonotone u ↔ IsCyclicallyMonotoneWrap u := by
  constructor
  · intro hcm k hk v
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hclosed : (Fin.snoc v (v 0) : Fin (m + 1 + 1) → T) (Fin.last (m + 1)) =
        (Fin.snoc v (v 0) : Fin (m + 1 + 1) → T) 0 := by
      rw [Fin.snoc_last, snoc_zero]
    have h := hcm (m + 1) _ hclosed
    rw [walkGain_eq_sum_source u _ hclosed] at h
    simpa only [Fin.snoc_castSucc, snoc_succ_eq_finRotate] using h
  · intro hw n c hc
    rcases n with _ | _ | m
    · simp [walkGain]
    · have h1 : c 1 = c 0 := hc
      simp [walkGain, gain, h1]
    · rw [walkGain_eq_sum_source u c hc]
      have h := hw (m + 1 + 1) (by omega) fun i ↦ c i.castSucc
      simpa only [castSucc_finRotate_of_closed c hc] using h

end Abstract

section Price

variable {T : Type*} (u : T → T → ℝ)

open SocialChoiceMonotonicity (pathCosts pathCosts_snoc pathCosts_nonempty pathCosts_bddBelow
  neg_le_of_mem_pathCosts sInf_pathCosts_le_add)

/-- The Rochet price anchored at `a`: `sInf` of the costs of the finite paths from `a` to `v`,
each edge weighted by its gain. For a cyclically monotone `u` these costs are bounded below
(`SocialChoiceMonotonicity.pathCosts_bddBelow`), so this is their infimum (`isGLB_price`); no
path attaining it is required. Without cyclic monotonicity the costs can be unbounded below,
and `sInf` is then only a default value. -/
noncomputable def price (a v : T) : ℝ := sInf (pathCosts (gain u) a v)

/-- A path cost for the gain weights is the total gain of a walk. -/
theorem mem_pathCosts_gain {a v : T} {d : ℝ} :
    d ∈ pathCosts (gain u) a v ↔
      ∃ (n : ℕ) (c : Fin (n + 1) → T), c 0 = a ∧ c (Fin.last n) = v ∧ d = walkGain u c :=
  Iff.rfl

/-- The walk with no steps from `a` to itself has total gain `0`. -/
theorem zero_mem_pathCosts_gain (a : T) : (0 : ℝ) ∈ pathCosts (gain u) a a :=
  ⟨0, fun _ ↦ a, rfl, rfl, by simp⟩

/-- The direct step from `a` to `v` is a walk with total gain `gain u a v`. -/
theorem gain_mem_pathCosts (a v : T) : gain u a v ∈ pathCosts (gain u) a v := by
  simpa using pathCosts_snoc (c := v) (zero_mem_pathCosts_gain u a)

variable {u} in
/-- The anchored price is the greatest lower bound of the path costs. -/
theorem isGLB_price (hcm : IsCyclicallyMonotone u) (a v : T) :
    IsGLB (pathCosts (gain u) a v) (price u a v) :=
  isGLB_csInf (pathCosts_nonempty _ a v) (pathCosts_bddBelow hcm a v)

variable {u} in
/-- The return step bounds the price below: `-gain u v a ≤ price u a v`. -/
theorem neg_gain_le_price (hcm : IsCyclicallyMonotone u) (a v : T) :
    -gain u v a ≤ price u a v :=
  le_csInf (pathCosts_nonempty _ a v) fun _ hd ↦ neg_le_of_mem_pathCosts hcm hd

variable {u} in
/-- The direct step bounds the price above: `price u a v ≤ gain u a v`. -/
theorem price_le_gain (hcm : IsCyclicallyMonotone u) (a v : T) : price u a v ≤ gain u a v :=
  csInf_le (pathCosts_bddBelow hcm a v) (gain_mem_pathCosts u a v)

variable {u} in
/-- The anchor has price zero. -/
theorem price_self (hcm : IsCyclicallyMonotone u) (a : T) : price u a a = 0 := by
  apply le_antisymm
  · exact csInf_le (pathCosts_bddBelow hcm a a) (zero_mem_pathCosts_gain u a)
  · refine le_csInf (pathCosts_nonempty _ a a) ?_
    rintro _ ⟨n, c, h0, hn, rfl⟩
    exact hcm n c (hn.trans h0.symm)

variable {u} in
/-- The price satisfies every incentive constraint. -/
theorem price_le_price_add_gain (hcm : IsCyclicallyMonotone u) (a w v : T) :
    price u a v ≤ price u a w + gain u w v :=
  sInf_pathCosts_le_add hcm a w v

variable {u} in
/-- For a cyclically monotone `u`, the price anchored at any type implements `u`. -/
theorem isImplementedBy_price (hcm : IsCyclicallyMonotone u) (a : T) :
    IsImplementedBy u (price u a) := fun v w ↦ by
  have := price_le_price_add_gain hcm a w v
  unfold gain at this
  linarith

variable {u} in
/-- Along any walk, an implementing price rises by at most the walk's total gain:
`p (c n) - p (c 0) ≤ walkGain u c`. -/
theorem IsImplementedBy.sub_le_walkGain {p : T → ℝ} (hp : IsImplementedBy u p) {n : ℕ}
    (c : Fin (n + 1) → T) : p (c (Fin.last n)) - p (c 0) ≤ walkGain u c := by
  have hle : ∑ k : Fin n, (p (c k.succ) - p (c k.castSucc)) ≤ walkGain u c :=
    Finset.sum_le_sum fun k _ ↦ by
      have := hp (c k.succ) (c k.castSucc)
      unfold gain
      linarith
  rw [Finset.sum_sub_distrib] at hle
  have hs := Fin.sum_univ_succ (fun j ↦ p (c j))
  have hq := Fin.sum_univ_castSucc (fun j ↦ p (c j))
  linarith

variable {u} in
/-- **Rochet's theorem, necessity.** A utility with an implementing price is cyclically
monotone. -/
theorem IsImplementedBy.isCyclicallyMonotone {p : T → ℝ} (hp : IsImplementedBy u p) :
    IsCyclicallyMonotone u := fun n c hc ↦ by
  simpa [hc] using hp.sub_le_walkGain c

variable {u} in
/-- **Maximality among normalized implementing prices.** Any implementing price, normalized to
zero at the anchor `a`, is at most the Rochet price anchored at `a`, which itself implements
`u` (`isImplementedBy_price`) and is zero at `a` (`price_self`). -/
theorem IsImplementedBy.sub_le_price {p : T → ℝ} (hp : IsImplementedBy u p) (a v : T) :
    p v - p a ≤ price u a v := by
  refine le_csInf (pathCosts_nonempty _ a v) ?_
  rintro _ ⟨n, c, rfl, rfl, rfl⟩
  exact hp.sub_le_walkGain c

/-- **Rochet's theorem** (Rochet 1987; Ashlagi et al. 2010, Theorem 1) for an arbitrary type set
and gross utility: `u` has an implementing price exactly when it is cyclically monotone. If `u`
is cyclically monotone, the Rochet price anchored at any type implements `u`
(`isImplementedBy_price`). -/
theorem exists_isImplementedBy_iff_isCyclicallyMonotone :
    (∃ p : T → ℝ, IsImplementedBy u p) ↔ IsCyclicallyMonotone u := by
  refine ⟨fun ⟨_, hp⟩ ↦ hp.isCyclicallyMonotone, fun hcm ↦ ?_⟩
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a⟩⟩
  · exact ⟨fun _ ↦ 0, fun v ↦ isEmptyElim v⟩
  · exact ⟨price u a, isImplementedBy_price hcm a⟩

end Price

section Lottery

variable {A : Type*} [Fintype A] {D : Set (A → ℝ)}

/-- The expected gross utility `v ⬝ᵥ f(w)` of true type `v` from the lottery that `f` assigns
to the report `w`. -/
def lotteryUtility (f : D → Convexity.StdSimplex ℝ A) (v w : D) : ℝ :=
  (v : A → ℝ) ⬝ᵥ (f w).weights

/-- The lottery utility as a sum over alternatives: `∑ a, v a * f(w) a`. -/
theorem lotteryUtility_eq_sum (f : D → Convexity.StdSimplex ℝ A) (v w : D) :
    lotteryUtility f v w = ∑ a, (v : A → ℝ) a * (f w).weights a :=
  rfl

/-- The gain of the step `w → v` is `v ⬝ᵥ (f(v) - f(w))`. -/
theorem gain_lotteryUtility (f : D → Convexity.StdSimplex ℝ A) (w v : D) :
    gain (lotteryUtility f) w v = (v : A → ℝ) ⬝ᵥ (⇑(f v).weights - ⇑(f w).weights) := by
  rw [dotProduct_sub]
  rfl

/-- The source-valued step: `u y y - u x y = (y - x) ⬝ᵥ f(y)` for the lottery utility. -/
theorem lotteryUtility_sub (f : D → Convexity.StdSimplex ℝ A) (x y : D) :
    lotteryUtility f y y - lotteryUtility f x y = ((y : A → ℝ) - (x : A → ℝ)) ⬝ᵥ (f y).weights := by
  rw [sub_dotProduct]
  rfl

/-- On the same closed sequence `c 0, …, c n = c 0`, the destination-valued sum of
`IsCyclicallyMonotone (lotteryUtility f)` equals the sum of the published form (3),
`∑ₖ (c k - c (k+1)) ⬝ᵥ f(c k)`. -/
theorem lottery_destination_sum_eq_source_sum
    (f : D → Convexity.StdSimplex ℝ A) {n : ℕ} (c : Fin (n + 1) → D)
    (hc : c (Fin.last n) = c 0) :
    ∑ k : Fin n, (c k.succ : A → ℝ) ⬝ᵥ (⇑(f (c k.succ)).weights - ⇑(f (c k.castSucc)).weights) =
      ∑ k : Fin n, ((c k.castSucc : A → ℝ) - (c k.succ : A → ℝ)) ⬝ᵥ (f (c k.castSucc)).weights := by
  have h := walkGain_eq_sum_source (lotteryUtility f) c hc
  simpa only [walkGain, gain_lotteryUtility, lotteryUtility_sub] using h

/-- Weak monotonicity of a cyclically monotone lottery rule (Ashlagi et al. 2010, (2)):
`(v - w) ⬝ᵥ (f(v) - f(w)) ≥ 0`. -/
theorem lottery_weaklyMonotone {f : D → Convexity.StdSimplex ℝ A}
    (hcm : IsCyclicallyMonotone (lotteryUtility f)) (v w : D) :
    0 ≤ ((v : A → ℝ) - (w : A → ℝ)) ⬝ᵥ (⇑(f v).weights - ⇑(f w).weights) := by
  have h := hcm.gain_add_gain_nonneg v w
  rw [gain_lotteryUtility, gain_lotteryUtility] at h
  rw [sub_dotProduct]
  simp only [dotProduct_sub] at h ⊢
  linarith

/-- **Rochet's theorem for lotteries** (Ashlagi et al. 2010, §2, (1) and Theorem 1): a lottery
rule on an arbitrary type set `D ⊆ ℝ^A` has an implementing price exactly when its expected
utility is cyclically monotone; `isImplementedBy_price` gives the Rochet price. -/
theorem exists_price_iff_isCyclicallyMonotone (f : D → Convexity.StdSimplex ℝ A) :
    (∃ p : D → ℝ, IsImplementedBy (lotteryUtility f) p) ↔
      IsCyclicallyMonotone (lotteryUtility f) :=
  exists_isImplementedBy_iff_isCyclicallyMonotone _

/-- **Rochet's theorem for lotteries, published form** (Ashlagi et al. 2010, §2, (1), (3) and
Theorem 1). A price implementing the lottery rule `f : D → Δ(A)` exists exactly when, for every
`k ≥ 2` and `v 0, …, v (k - 1) ∈ D` with `v k = v 0`, `∑ᵢ (vᵢ - vᵢ₊₁) ⬝ᵥ f(vᵢ) ≥ 0`. -/
theorem rochet_wrap (f : D → Convexity.StdSimplex ℝ A) :
    (∃ p : D → ℝ, ∀ v w : D,
        (v : A → ℝ) ⬝ᵥ (f w).weights - p w ≤ (v : A → ℝ) ⬝ᵥ (f v).weights - p v) ↔
      ∀ k, 2 ≤ k → ∀ v : Fin k → D,
        0 ≤ ∑ i : Fin k, ((v i : A → ℝ) - (v (finRotate k i) : A → ℝ)) ⬝ᵥ (f (v i)).weights := by
  have h := (exists_price_iff_isCyclicallyMonotone f).trans
    (isCyclicallyMonotone_iff_wrap (lotteryUtility f))
  simp only [IsCyclicallyMonotoneWrap, lotteryUtility_sub] at h
  exact h

end Lottery

end MathlibExt.GameTheory.MechanismDesign.RochetLottery
