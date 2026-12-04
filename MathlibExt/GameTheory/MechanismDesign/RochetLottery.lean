/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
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

For finitely many alternatives `A`, an arbitrary type set `D ⊆ ℝ^A` and a rule `f` assigning
each report a lottery in `Convexity.StdSimplex ℝ A`, `rochet_wrap` is Rochet's theorem with the
published cycle condition (3), `∑ᵢ (vᵢ - vᵢ₊₁) · f(vᵢ) ≥ 0` for every `k ≥ 2` and
`v₁, …, v_k` with `v_{k+1} = v₁`. Its proof encodes each valuation as its expected-value
function on lotteries and applies the characterization
`SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic` to the resulting single-agent
rule. `isCyclicallyMonotone_iff_wrap` and `walkGain_eq_sum_source` convert between the
destination-valued closed walks used here and the published wrap-around sums; no reversal is
involved. The cycle algebra does not use that lottery weights are nonnegative or sum to one;
the encoding uses point-mass lotteries to recover each valuation from its expected values.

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

/-- Cyclic monotonicity: every closed finite walk has nonnegative total gain. The walk has
`n` steps and lists its repeated endpoint; types may repeat. Each step is valued by the type at
its end; `isCyclicallyMonotone_iff_wrap` shows the equivalence with the published form,
Ashlagi et al. (2010), (3). -/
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
/-- The closed walk `w → v → w` gives the two-type inequality, i.e. weak monotonicity
(Ashlagi et al. 2010, (2)). -/
theorem IsCyclicallyMonotone.gain_add_gain_nonneg (hcm : IsCyclicallyMonotone u) (v w : T) :
    0 ≤ gain u w v + gain u v w := by
  simpa [walkGain, Fin.sum_univ_two] using hcm 2 ![w, v, w] rfl

/-- **Destination form equals source form on a closed walk.** For a closed walk, the total
gain `∑ₖ (u (c (k+1)) (c (k+1)) - u (c (k+1)) (c k))` equals
`∑ₖ (u (c k) (c k) - u (c (k+1)) (c k))`: the two sums of self-utility terms run over the same
types once the repeated endpoint is identified. -/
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
`i + 1` modulo `k`. For a lottery rule the summand is `(vᵢ - vᵢ₊₁) · f(vᵢ)`. -/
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

/-- **The two cycle conventions agree.** The published list `v 0, …, v (k - 1)` is the closed
walk `v 0, …, v (k - 1), v 0`, and conversely a closed walk with `n` steps drops its repeated
endpoint. Both forms charge the step `v i → v (i + 1)` to type `v (i + 1)` reporting `v i`, so
no reversal is needed. Closed walks of length `0` and `1` have total gain `0`, so restricting
to `k ≥ 2` loses nothing. -/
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

theorem zero_mem_pathCosts_gain (a : T) : (0 : ℝ) ∈ pathCosts (gain u) a a :=
  ⟨0, fun _ ↦ a, rfl, rfl, by simp⟩

/-- The direct step is a path. -/
theorem gain_mem_pathCosts (a v : T) : gain u a v ∈ pathCosts (gain u) a v := by
  simpa using pathCosts_snoc (c := v) (zero_mem_pathCosts_gain u a)

variable {u} in
/-- The anchored price is the greatest lower bound of the path costs. -/
theorem isGLB_price (hcm : IsCyclicallyMonotone u) (a v : T) :
    IsGLB (pathCosts (gain u) a v) (price u a v) :=
  isGLB_csInf (pathCosts_nonempty _ a v) (pathCosts_bddBelow hcm a v)

variable {u} in
/-- The return step bounds the price below. -/
theorem neg_gain_le_price (hcm : IsCyclicallyMonotone u) (a v : T) :
    -gain u v a ≤ price u a v :=
  le_csInf (pathCosts_nonempty _ a v) fun _ hd ↦ neg_le_of_mem_pathCosts hcm hd

variable {u} in
/-- The direct step bounds the price above. -/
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
/-- Summing the incentive constraints of `p` along a walk: the price differences telescope to
`p (c n) - p (c 0)`, which is at most the total gain of the walk. -/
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
/-- **Maximality among normalized implementing prices.** Any implementing price, normalized to
zero at the anchor `a`, is at most the Rochet price anchored at `a`, which itself implements
`u` (`isImplementedBy_price`) and is zero at `a` (`price_self`). -/
theorem IsImplementedBy.sub_le_price {p : T → ℝ} (hp : IsImplementedBy u p) (a v : T) :
    p v - p a ≤ price u a v := by
  refine le_csInf (pathCosts_nonempty _ a v) ?_
  rintro _ ⟨n, c, rfl, rfl, rfl⟩
  exact hp.sub_le_walkGain c

end Price

section Lottery

variable {A : Type*} [Fintype A] {D : Set (A → ℝ)}

/-- The finite dot product `v · q`; for lottery weights `q` it is the expected value of the
lottery for the valuation `v`. -/
def expectedValue (v q : A → ℝ) : ℝ := ∑ a, v a * q a

/-- The gross expected utility of true type `v` from the lottery that `f` assigns to the
report `w`. -/
def lotteryUtility (f : D → Convexity.StdSimplex ℝ A) (v w : D) : ℝ :=
  expectedValue (v : A → ℝ) (f w).weights

theorem gain_lotteryUtility (f : D → Convexity.StdSimplex ℝ A) (w v : D) :
    gain (lotteryUtility f) w v =
      ∑ a, (v : A → ℝ) a * ((f v).weights a - (f w).weights a) := by
  simp [gain, lotteryUtility, expectedValue, mul_sub, Finset.sum_sub_distrib]

/-- The source-valued step: `u y y - u x y = (y - x) · f(y)` for the lottery utility. -/
theorem lotteryUtility_sub (f : D → Convexity.StdSimplex ℝ A) (x y : D) :
    lotteryUtility f y y - lotteryUtility f x y =
      ∑ a, ((y : A → ℝ) a - (x : A → ℝ) a) * (f y).weights a := by
  simp [lotteryUtility, expectedValue, sub_mul, Finset.sum_sub_distrib]

/-- On the same closed sequence `c 0, …, c n = c 0`, the destination-valued sum of
`IsCyclicallyMonotone (lotteryUtility f)` equals the sum of the published form (3),
`∑ₖ (c k - c (k+1)) · f(c k)`. -/
theorem lottery_destination_sum_eq_source_sum
    (f : D → Convexity.StdSimplex ℝ A) {n : ℕ} (c : Fin (n + 1) → D)
    (hc : c (Fin.last n) = c 0) :
    ∑ k : Fin n, ∑ a, (c k.succ : A → ℝ) a *
        ((f (c k.succ)).weights a - (f (c k.castSucc)).weights a) =
      ∑ k : Fin n, ∑ a, ((c k.castSucc : A → ℝ) a - (c k.succ : A → ℝ) a) *
        (f (c k.castSucc)).weights a := by
  have h := walkGain_eq_sum_source (lotteryUtility f) c hc
  simpa only [walkGain, gain_lotteryUtility, lotteryUtility_sub] using h

/-- Weak monotonicity of a cyclically monotone lottery rule (Ashlagi et al. 2010, (2)):
`(v - w) · (f(v) - f(w)) ≥ 0`. -/
theorem lottery_weaklyMonotone {f : D → Convexity.StdSimplex ℝ A}
    (hcm : IsCyclicallyMonotone (lotteryUtility f)) (v w : D) :
    0 ≤ ∑ a, ((v : A → ℝ) a - (w : A → ℝ) a) * ((f v).weights a - (f w).weights a) := by
  have h := hcm.gain_add_gain_nonneg v w
  rw [gain_lotteryUtility, gain_lotteryUtility, ← Finset.sum_add_distrib] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  ring

/-- A valuation as a function on lotteries: its expected value. -/
private def toLotteryValuation (v : A → ℝ) (z : Convexity.StdSimplex ℝ A) : ℝ :=
  expectedValue v z.weights

private theorem toLotteryValuation_injective :
    Function.Injective (toLotteryValuation (A := A)) := by
  classical
  intro x y h
  funext a
  let z : Convexity.StdSimplex ℝ A := Convexity.StdSimplex.single a
  simpa [toLotteryValuation, expectedValue, z, Convexity.StdSimplex.single, Finsupp.single_apply,
    mul_ite] using congrFun h z

/-- The types of `D` as valuations on lotteries. -/
private def encodedSet (D : Set (A → ℝ)) : Set (Convexity.StdSimplex ℝ A → ℝ) :=
  Set.range fun v : D ↦ toLotteryValuation v.val

private noncomputable def encodeEquiv (D : Set (A → ℝ)) : D ≃ encodedSet D :=
  Equiv.ofInjective _ (toLotteryValuation_injective.comp Subtype.val_injective)

private theorem encodeEquiv_val (v : D) :
    (encodeEquiv D v).val = toLotteryValuation v.val :=
  rfl

private theorem val_eq_encodeEquiv_symm (x : encodedSet D) :
    x.val = toLotteryValuation ((encodeEquiv D).symm x).val := by
  rw [← encodeEquiv_val, Equiv.apply_symm_apply]

/-- The lottery rule as a single-agent social choice rule on valuations of lotteries. -/
private noncomputable def encodedRule (f : D → Convexity.StdSimplex ℝ A)
    (b : Unit → encodedSet D) : Convexity.StdSimplex ℝ A :=
  f ((encodeEquiv D).symm (b ()))

private theorem unit_update {T : Type*} (b : Unit → T) (r : T) :
    Function.update b () r = fun _ ↦ r := by
  funext i
  cases i
  exact Function.update_self ..

private theorem isCyclicallyMonotone_encodedRule_iff (f : D → Convexity.StdSimplex ℝ A) :
    SocialChoiceMonotonicity.IsCyclicallyMonotone (V := fun _ : Unit ↦ encodedSet D)
        (encodedRule f) ↔ IsCyclicallyMonotone (lotteryUtility f) := by
  constructor
  · intro h n c hc
    have h' := h () (fun _ ↦ encodeEquiv D (c 0)) n (fun j ↦ encodeEquiv D (c j))
      (congrArg (encodeEquiv D) hc)
    simpa only [unit_update, encodedRule, Equiv.symm_apply_apply, encodeEquiv_val,
      toLotteryValuation, walkGain, gain, lotteryUtility] using h'
  · intro h i b n c hc
    cases i
    have h' := h n (fun j ↦ (encodeEquiv D).symm (c j)) (congrArg (encodeEquiv D).symm hc)
    simp only [walkGain, gain, lotteryUtility] at h'
    simpa only [unit_update, encodedRule, val_eq_encodeEquiv_symm, toLotteryValuation] using h'

private theorem exists_dsic_encodedRule_iff (f : D → Convexity.StdSimplex ℝ A) :
    (∃ P : (Unit → encodedSet D) → Unit → ℝ,
        IsDominantStrategyIncentiveCompatible
          (Taxation.quasilinearUtility (fun _ (r : encodedSet D) ↦ r.val))
          (fun b ↦ (encodedRule f b, P b))) ↔
      ∃ p : D → ℝ, IsImplementedBy (lotteryUtility f) p := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun v ↦ P (fun _ ↦ encodeEquiv D v) (), fun v w ↦ ?_⟩
    have h := hP () (fun _ ↦ encodeEquiv D v) (encodeEquiv D w)
    simpa only [Taxation.quasilinearUtility, unit_update, encodedRule, Equiv.symm_apply_apply,
      encodeEquiv_val, toLotteryValuation, lotteryUtility] using h
  · rintro ⟨p, hp⟩
    refine ⟨fun b _ ↦ p ((encodeEquiv D).symm (b ())), fun i b r ↦ ?_⟩
    cases i
    have h := hp ((encodeEquiv D).symm (b ())) ((encodeEquiv D).symm r)
    simp only [lotteryUtility] at h
    simpa only [Taxation.quasilinearUtility, encodedRule, Function.update_self,
      val_eq_encodeEquiv_symm (b ()), toLotteryValuation] using h

/-- **Rochet's theorem for lotteries** (Ashlagi et al. 2010, §2, (1) and Theorem 1), from the
existing characterization `SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic`: a
lottery rule on an arbitrary type set `D ⊆ ℝ^A` has an implementing price exactly when its
expected utility is cyclically monotone; `isImplementedBy_price` gives the Rochet price. -/
theorem exists_price_iff_isCyclicallyMonotone (f : D → Convexity.StdSimplex ℝ A) :
    (∃ p : D → ℝ, IsImplementedBy (lotteryUtility f) p) ↔
      IsCyclicallyMonotone (lotteryUtility f) :=
  (exists_dsic_encodedRule_iff f).symm.trans
    (SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic.symm.trans
      (isCyclicallyMonotone_encodedRule_iff f))

/-- **Rochet's theorem for lotteries, published form** (Ashlagi et al. 2010, §2, (1), (3) and
Theorem 1). A price implementing the lottery rule `f : D → Δ(A)` exists exactly when, for every
`k ≥ 2` and `v 0, …, v (k - 1) ∈ D` with `v k = v 0`, `∑ᵢ (vᵢ - vᵢ₊₁) · f(vᵢ) ≥ 0`. -/
theorem rochet_wrap (f : D → Convexity.StdSimplex ℝ A) :
    (∃ p : D → ℝ, ∀ v w : D,
        ∑ a, (v : A → ℝ) a * (f w).weights a - p w ≤
          ∑ a, (v : A → ℝ) a * (f v).weights a - p v) ↔
      ∀ k, 2 ≤ k → ∀ v : Fin k → D,
        0 ≤ ∑ i : Fin k, ∑ a, ((v i : A → ℝ) a - (v (finRotate k i) : A → ℝ) a) *
          (f (v i)).weights a := by
  have h := (exists_price_iff_isCyclicallyMonotone f).trans
    (isCyclicallyMonotone_iff_wrap (lotteryUtility f))
  simp only [IsCyclicallyMonotoneWrap, lotteryUtility_sub] at h
  simp only [IsImplementedBy, lotteryUtility, expectedValue] at h
  exact h

end Lottery

end MathlibExt.GameTheory.MechanismDesign.RochetLottery
