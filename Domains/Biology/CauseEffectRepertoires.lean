/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators

public section

/-!
# Cause and effect repertoires under causal marginalization

Finite node kernels define uniformly marginalized effect repertoires, normalized Bayes cause
repertoires, and their base-two information. For nonempty node state spaces, nonnegative
normalized kernels with parent dependence and interventional factorization, and a positive
observed transition, `causeEffectRepertoires` proves their formulas, normalization, empty-set
identities, and information comparisons. The proof decomposes the past state into an occurrence
and its complement and uses the observed transition to obtain positive normalization.

Source: L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative
Account of Actual Causation Using Dynamical Causal Networks", Entropy 21 (2019), 459,
Sections 2.1–2.4, Eqs. 1–6, 11–12, https://doi.org/10.3390/e21050459.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.CauseEffectRepertoiresWanted

open scoped BigOperators

/-- A sub-state on a set of finite-state variables. -/
abbrev State {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n)) :=
  (i : X) → Fin (q i)

/-- A state of an entire time slice. -/
abbrev FullState {n : ℕ} (q : Fin n → ℕ) := (i : Fin n) → Fin (q i)

/-- The occurrence obtained by restricting a realised state to its variables. -/
def occurrence {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n))
    (v : FullState q) : State q X := fun i => v i

/-- The full intervention combining an occurrence with a state of its complement. -/
def intervention {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n))
    (x : State q X) (w : State q Xᶜ) : FullState q :=
  fun i => if h : i ∈ X then x ⟨i, h⟩ else w ⟨i, by simpa using h⟩

/-- A real-valued node kernel: for each node `i` of the next slice and each full state `z` of the
past slice, a number `K i z a` for each value `a` of node `i`. It stands for the interventional
probabilities `p_u(a | do(z))` of Albantakis et al. 2019, Eq. (1); the type does not require these
numbers to be nonnegative or to sum to one. -/
abbrev NodeKernel {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ) :=
  (i : Fin n) → FullState q → Fin (r i) → ℝ

/-- The effect repertoire of the occurrence `x` on one node `i` of the next slice (Albantakis et
al. 2019, Eq. (2)): the kernel's value `K i z a` at the value `a` of node `i`, averaged uniformly
over the states `w` of the past variables outside `X`, where `z` is the full past state equal to
`x` on `X` and to `w` outside `X`. -/
def effectNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (x : State q X)
    (i : Fin n) (a : Fin (r i)) : ℝ :=
  (Fintype.card (State q Xᶜ) : ℝ)⁻¹ * ∑ w, K i (intervention q X x w) a

/-- The effect repertoire of the occurrence `x` on the next-slice nodes `Y` (Albantakis et al. 2019,
Eq. (3)): its value at the state `y` of `Y` is the product, over the nodes `i` in `Y`, of the
single-node effect repertoires `effectNode q r K X x i (y i)` of `x` on node `i`, each taken at the
value `y i`. -/
def effect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  ∏ i : Y, effectNode q r K X x i (y i)

/-- Bayes' rule for one observed node, with a uniform prior on the past slice (the single-node
cause repertoire of Albantakis et al. 2019, Section 2.3). -/
def causeNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (i : Fin n)
    (a : Fin (r i)) (x : State q X) : ℝ :=
  (∑ w, K i (intervention q X x w) a) / (∑ z : FullState q, K i z a)

/-- The unnormalized product of single-node cause repertoires (the numerator of Albantakis et al.
2019, Eq. (4)). -/
def causeWeight {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  ∏ i : Y, causeNode q r K X i (y i) x

/-- The cause repertoire of the state `y` of the next-slice nodes `Y` over the past variables `X`
(Albantakis et al. 2019, Eq. (4)): its value at the past state `x` of `X` is
`causeWeight q r K X Y y x` (the product, over the nodes `i` in `Y`, of the single-node cause
repertoires `causeNode q r K X i (y i) x`) divided by the sum of `causeWeight q r K X Y y z` over
all states `z` of `X`; when that sum is 0, the value is 0. -/
def cause {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  causeWeight q r K X Y y x / ∑ z : State q X, causeWeight q r K X Y y z

/-- The unconstrained cause repertoire (Albantakis et al. 2019, Eq. (5)): the uniform probability
`1 / (q i₁ ⋯ q iₖ)` of each state of the past variables `X = {i₁, …, iₖ}`, the reciprocal of their
number of joint states. -/
def unconstrainedCause {m : ℕ} (q : Fin m → ℕ) (X : Finset (Fin m)) : ℝ :=
  (Fintype.card (State q X) : ℝ)⁻¹

/-- The unconstrained effect repertoire, with all past inputs uniformly marginalized (Albantakis
et al. 2019, Eq. (6)). -/
def unconstrainedEffect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (Y : Finset (Fin n)) (y : State r Y) : ℝ :=
  ∏ i : Y, (Fintype.card (FullState q) : ℝ)⁻¹ * ∑ z : FullState q, K i z (y i)

/-- The effect information of the occurrence `x` about `y`, in bits (Albantakis et al. 2019,
Eq. (11)): `log₂` of the effect repertoire of `y` given `x` divided by the unconstrained effect
repertoire of `y`. -/
def effectInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (effect q r K X Y x y / unconstrainedEffect q r K Y y)

/-- The cause information of the occurrence `y` about `x`, in bits (Albantakis et al. 2019,
Eq. (12)): `log₂` of the cause repertoire of `x` given `y` divided by the unconstrained cause
repertoire of `x`. -/
def causeInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (cause q r K X Y y x / unconstrainedCause q X)

private def stateEquiv {m : ℕ} (q : Fin m → ℕ) (X : Finset (Fin m)) :
    FullState q ≃ State q X × State q Xᶜ :=
  (Equiv.piEquivPiSubtypeProd (· ∈ X) (fun i => Fin (q i))).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.piCongr (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm))
        (fun _ => Equiv.refl _)))

private theorem intervention_occurrence {m : ℕ} (q : Fin m → ℕ)
    (X : Finset (Fin m)) (v : FullState q) :
    intervention q X (occurrence q X v) (occurrence q Xᶜ v) = v := by
  funext i
  simp [intervention, occurrence]

private theorem stateEquiv_apply {m : ℕ} (q : Fin m → ℕ)
    (X : Finset (Fin m)) (v : FullState q) :
    stateEquiv q X v = (occurrence q X v, occurrence q Xᶜ v) := by
  rfl

private theorem stateEquiv_symm {m : ℕ} (q : Fin m → ℕ)
    (X : Finset (Fin m)) (s : State q X × State q Xᶜ) :
    (stateEquiv q X).symm s = intervention q X s.1 s.2 := by
  apply (stateEquiv q X).injective
  rw [Equiv.apply_symm_apply, stateEquiv_apply]
  apply Prod.ext
  · funext i
    simp [occurrence, intervention, i.property]
  · funext i
    simp [occurrence, intervention, Finset.mem_compl.mp i.property]

private theorem sum_intervention {m : ℕ} (q : Fin m → ℕ)
    (X : Finset (Fin m)) (f : FullState q → ℝ) :
    (∑ x : State q X, ∑ w : State q Xᶜ, f (intervention q X x w)) = ∑ z, f z := by
  calc
    _ = ∑ s : State q X × State q Xᶜ, f (intervention q X s.1 s.2) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := by simpa only [stateEquiv_symm] using (stateEquiv q X).symm.sum_comp f

private theorem state_card_pos {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ i, 0 < q i) (X : Finset (Fin m)) :
    0 < (Fintype.card (State q X) : ℝ) := by
  have : Nonempty (State q X) := ⟨fun i => ⟨0, hq i⟩⟩
  exact_mod_cast Fintype.card_pos

private theorem effectNode_sum {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (hq : ∀ i, 0 < q i) (K : NodeKernel q r)
    (hNormalized : ∀ i z, ∑ a, K i z a = 1)
    (X : Finset (Fin m)) (x : State q X) (i : Fin n) :
    (∑ a, effectNode q r K X x i a) = 1 := by
  simp only [effectNode, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hNormalized, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (ne_of_gt (state_card_pos q hq Xᶜ))

private theorem effect_empty {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (v : FullState q) (Y : Finset (Fin n)) (y : State r Y) :
    effect q r K ∅ Y (occurrence q ∅ v) y = unconstrainedEffect q r K Y y := by
  have hs (f : FullState q → ℝ) :
      (∑ w, f (intervention q ∅ (occurrence q ∅ v) w)) = ∑ z, f z := by
    simpa only [Fintype.sum_subsingleton _ (occurrence q ∅ v)] using
      sum_intervention q ∅ f
  have hc : Fintype.card (State q (∅ : Finset (Fin m))ᶜ) =
      Fintype.card (FullState q) := by
    simpa only [Fintype.card_prod, Fintype.card_unique, one_mul] using
      (Fintype.card_congr (stateEquiv q ∅)).symm
  unfold effect effectNode unconstrainedEffect
  apply Finset.prod_congr rfl
  intro i _
  rw [hc, hs (fun z => K i z (y i))]

/-- **Cause and effect repertoires under causal marginalization.** The finite node state
spaces are nonempty (`hq`, `hr`). All parents belong to the past slice, and `hParents` says
that a node's interventional law depends only on those parents. At fixed background `U = u`,
the causal Markov condition and causal sufficiency are represented by the interventional
factorization `hFactorization`. `hTransition` restricts the observed states to a realization
of positive probability; occurrences are their restrictions to `X` and `Y`. The kernel is
nonnegative (`hNonneg`) and sums to one over each node's values (`hNormalized`).

The effect repertoire uniformly averages over the complement of `X` separately for every
future node, then multiplies. The cause repertoire uses a uniform-prior Bayes distribution
for each observed node, then normalizes their product. Its normalization is positive for
every observed occurrence. Empty conditioning gives the unconstrained repertoires, and the
empty target has probability one. Both information quantities are the stated base-two log
ratios and vanish under empty conditioning; for the observed occurrences they are positive
exactly when the constrained probability exceeds its unconstrained value.

Source: L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative
Account of Actual Causation Using Dynamical Causal Networks", Entropy 21 (2019), 459,
Sections 2.1–2.4, Eqs. 1–6, 11–12, https://doi.org/10.3390/e21050459. -/
public theorem causeEffectRepertoires
    (m n : ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (parents : Fin n → Finset (Fin m)) (K : NodeKernel q r)
    (hParents : ∀ i z z', (∀ j ∈ parents i, z j = z' j) → K i z = K i z')
    (hNonneg : ∀ i z a, 0 ≤ K i z a)
    (hNormalized : ∀ i z, ∑ a, K i z a = 1)
    (p : FullState q → FullState r → ℝ)
    (hFactorization : ∀ z v, p z v = ∏ i, K i z (v i))
    (vPast : FullState q) (vFuture : FullState r)
    (hTransition : 0 < p vPast vFuture) :
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      let y := occurrence r Y vFuture
      effect q r K X Y x y =
        ∏ i : Y, (Fintype.card (State q Xᶜ) : ℝ)⁻¹ *
          ∑ w, K i (intervention q X x w) (y i)) ∧
    (∀ (X : Finset (Fin m)) (x : State q X) (i : Fin n),
      effect q r K X {i} x (occurrence r {i} vFuture) =
        effectNode q r K X x i (vFuture i) ∧
      cause q r K X {i} (occurrence r {i} vFuture) x =
        (∑ w, K i (intervention q X x w) (vFuture i)) /
          (∑ z : FullState q, K i z (vFuture i))) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      let y := occurrence r Y vFuture
      0 < ∑ x : State q X, causeWeight q r K X Y y x) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      let y := occurrence r Y vFuture
      cause q r K X Y y x =
        (∏ i : Y, causeNode q r K X i (y i) x) /
          (∑ z : State q X, ∏ i : Y, causeNode q r K X i (y i) z) ∧
      0 ≤ effect q r K X Y x y ∧ 0 ≤ cause q r K X Y y x) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      (∑ y : State r Y, effect q r K X Y x y) = 1 ∧
      (∑ z : State q X, cause q r K X Y (occurrence r Y vFuture) z) = 1) ∧
    (∀ (X : Finset (Fin m)) (x : State q X),
      cause q r K X ∅ (occurrence r ∅ vFuture) x = unconstrainedCause q X ∧
      effect q r K X ∅ x (occurrence r ∅ vFuture) = 1 ∧
      causeInformation q r K X ∅ x (occurrence r ∅ vFuture) = 0) ∧
    (∀ (Y : Finset (Fin n)),
      let y := occurrence r Y vFuture
      effect q r K ∅ Y (occurrence q ∅ vPast) y = unconstrainedEffect q r K Y y ∧
      cause q r K ∅ Y y (occurrence q ∅ vPast) = 1 ∧
      effectInformation q r K ∅ Y (occurrence q ∅ vPast) y = 0) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      let x := occurrence q X vPast
      let y := occurrence r Y vFuture
      (0 < effectInformation q r K X Y x y ↔
        unconstrainedEffect q r K Y y < effect q r K X Y x y) ∧
      (0 < causeInformation q r K X Y x y ↔
        unconstrainedCause q X < cause q r K X Y y x))
    := by
  classical
  have _ := hr
  have _ := hParents
  have hCard (X : Finset (Fin m)) := state_card_pos q hq X
  have hFullCard : 0 < (Fintype.card (FullState q) : ℝ) := by
    have : Nonempty (FullState q) := ⟨vPast⟩
    exact_mod_cast Fintype.card_pos
  have hObserved (i : Fin n) : 0 < K i vPast (vFuture i) := by
    have hp : 0 < ∏ j, K j vPast (vFuture j) := by
      simpa only [hFactorization] using hTransition
    exact lt_of_le_of_ne (hNonneg i vPast (vFuture i))
      ((Finset.prod_ne_zero_iff.mp (ne_of_gt hp) i (Finset.mem_univ i)).symm)
  have hDen (i : Fin n) : 0 < ∑ z : FullState q, K i z (vFuture i) := by
    exact (hObserved i).trans_le
      (Finset.single_le_sum (fun z _ => hNonneg i z (vFuture i)) (Finset.mem_univ vPast))
  have hNum (X : Finset (Fin m)) (i : Fin n) :
      0 < ∑ w, K i (intervention q X (occurrence q X vPast) w) (vFuture i) := by
    have hp : 0 < K i
        (intervention q X (occurrence q X vPast) (occurrence q Xᶜ vPast)) (vFuture i) := by
      simpa only [intervention_occurrence] using hObserved i
    exact hp.trans_le (Finset.single_le_sum
      (fun w _ => hNonneg i _ (vFuture i)) (Finset.mem_univ (occurrence q Xᶜ vPast)))
  have hCauseNode (X : Finset (Fin m)) (x : State q X) (i : Fin n) (a : Fin (r i)) :
      0 ≤ causeNode q r K X i a x :=
    div_nonneg (Finset.sum_nonneg (fun w _ => hNonneg i _ a))
      (Finset.sum_nonneg (fun z _ => hNonneg i z a))
  have hEffectNode (X : Finset (Fin m)) (x : State q X) (i : Fin n) (a : Fin (r i)) :
      0 ≤ effectNode q r K X x i a :=
    mul_nonneg (inv_nonneg.mpr (hCard Xᶜ).le)
      (Finset.sum_nonneg (fun w _ => hNonneg i _ a))
  have hWeight (X : Finset (Fin m)) (Y : Finset (Fin n)) (y : State r Y)
      (x : State q X) : 0 ≤ causeWeight q r K X Y y x :=
    Finset.prod_nonneg (fun i _ => hCauseNode X x i (y i))
  have hWeightPos (X : Finset (Fin m)) (Y : Finset (Fin n)) :
      0 < causeWeight q r K X Y (occurrence r Y vFuture) (occurrence q X vPast) :=
    Finset.prod_pos (fun i _ => div_pos (hNum X i) (hDen i))
  have hNorm (X : Finset (Fin m)) (Y : Finset (Fin n)) :
      0 < ∑ x : State q X, causeWeight q r K X Y (occurrence r Y vFuture) x :=
    (hWeightPos X Y).trans_le (Finset.single_le_sum
      (fun x _ => hWeight X Y _ x) (Finset.mem_univ (occurrence q X vPast)))
  have hNodeNorm (X : Finset (Fin m)) (i : Fin n) :
      (∑ x : State q X, causeNode q r K X i (vFuture i) x) = 1 := by
    simp only [causeNode, div_eq_mul_inv, ← Finset.sum_mul]
    rw [sum_intervention q X (fun z => K i z (vFuture i))]
    exact mul_inv_cancel₀ (ne_of_gt (hDen i))
  have hEffectPos (X : Finset (Fin m)) (Y : Finset (Fin n)) :
      0 < effect q r K X Y (occurrence q X vPast) (occurrence r Y vFuture) :=
    Finset.prod_pos (fun i _ => mul_pos (inv_pos.mpr (hCard Xᶜ)) (hNum X i))
  have hUnconstrainedPos (Y : Finset (Fin n)) :
      0 < unconstrainedEffect q r K Y (occurrence r Y vFuture) :=
    Finset.prod_pos (fun i _ => mul_pos (inv_pos.mpr hFullCard) (hDen i))
  refine ⟨?_, ?_, hNorm, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y x
    rfl
  · intro X x i
    have hw (z : State q X) :
        causeWeight q r K X {i} (occurrence r {i} vFuture) z =
          causeNode q r K X i (vFuture i) z := by
      simp [causeWeight, occurrence]
    constructor
    · simp [effect, occurrence]
    · simp only [cause, hw, hNodeNorm, div_one]
      rfl
  · intro X Y x
    refine ⟨rfl, Finset.prod_nonneg (fun i _ => hEffectNode X x i _), ?_⟩
    exact div_nonneg (hWeight X Y _ x) (hNorm X Y).le
  · intro X Y x
    constructor
    · simp only [effect, ← Fintype.prod_sum, effectNode_sum q r hq K hNormalized,
        Finset.prod_const_one]
    · simp only [cause, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt (hNorm X Y))
  · intro X x
    have hc : cause q r K X ∅ (occurrence r ∅ vFuture) x = unconstrainedCause q X := by
      simp [cause, causeWeight, unconstrainedCause]
    refine ⟨hc, ?_, ?_⟩
    · simp [effect]
    · rw [causeInformation, hc, unconstrainedCause,
        div_self (ne_of_gt (inv_pos.mpr (hCard X))), Real.logb_one]
  · intro Y
    have he := effect_empty q r K vPast Y (occurrence r Y vFuture)
    refine ⟨he, ?_, ?_⟩
    · rw [cause, Fintype.sum_subsingleton _ (occurrence q ∅ vPast)]
      exact div_self (ne_of_gt (hWeightPos ∅ Y))
    · rw [effectInformation, he, div_self (ne_of_gt (hUnconstrainedPos Y)), Real.logb_one]
  · intro X Y
    constructor
    · exact (Real.logb_pos_iff one_lt_two (div_pos (hEffectPos X Y)
        (hUnconstrainedPos Y))).trans (one_lt_div (hUnconstrainedPos Y))
    · exact (Real.logb_pos_iff one_lt_two (div_pos
        (div_pos (hWeightPos X Y) (hNorm X Y)) (inv_pos.mpr (hCard X)))).trans
        (one_lt_div (inv_pos.mpr (hCard X)))

end WantedExt.Biology.CauseEffectRepertoiresWanted
