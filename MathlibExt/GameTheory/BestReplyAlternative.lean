/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedStrategyDominance
public import MathlibExt.GameTheory.ZeroSumMinimax
import Mathlib.Tactic

/-!
# Never a best reply iff strictly dominated by a mixture

A finite decision problem is a real payoff table `A : X → Y → ℝ`: the decision maker picks a row
`x : X`, an unknown state `y : Y` occurs, and the payoff is `A x y`. A belief is a probability
vector `μ : StdSimplex ℝ Y`, and a mixed action is a probability vector `q : StdSimplex ℝ X`.
The theorem of the alternative
`BestReplyAlternative.exists_isBestReply_iff_not_exists_isStrictlyDominated` says that a row `a`
maximizes expected payoff against some belief exactly when no mixed action
earns strictly more than `a` in every state.

The game-independent core is `BestReplyAlternative.strictlyDominatingMix_or_nonpositiveBelief`:
for any finite real matrix, some row mixture makes every column total positive or some column
mixture makes every row total nonpositive. It follows from von Neumann's minimax theorem
(`matrixGame_exists_isSaddlePointOn`), reindexed along `Fintype.equivFin`, and is applied to the
difference table `A x y - A a y`. If the value of that game is nonpositive, the column player's
saddle strategy is a belief against which `a` is a best reply; if the value is positive, the row
player's saddle strategy strictly dominates `a` in every state. The two alternatives exclude each
other by averaging. With no states there is no belief, and every mixture dominates vacuously.

For a finite strategic game,
`StrategicGame.exists_isBestReplyToBelief_iff_not_exists_isStrictlyDominatedByMixed`
specializes the table to player `i`: rows are the surviving own actions `T`, and states are the
opponent profiles (functions on the other players) lying in the restriction `R`. Beliefs are joint
probability vectors over these opponent profiles, not products of independent mixtures. The
dominating mixture must be supported on `T`, the action compared must lie in `T`, and domination
is `StrategicGame.IsStrictlyDominatedByMixed` with restriction `R`. Taking `T` and every `R j` to
be everything gives the unrestricted statement
`StrategicGame.exists_isBestReplyToBelief_iff_not_isStrictlyDominatedByMixed`.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 4.2,
  Lemma 60.1.
* J. von Neumann, "Zur Theorie der Gesellschaftsspiele", Math. Annalen 100 (1928), 295--320.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity Matrix
open scoped BigOperators

namespace BestReplyAlternative

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expected payoff of the row `x` of the table `A` against the belief `μ` over states. -/
noncomputable def expectedPayoff (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (x : X) : ℝ :=
  ∑ y, μ.weights y * A x y

/-- Payoff of the mixed action `q` over rows in the state `y`. -/
noncomputable def mixedPayoff (A : X → Y → ℝ) (q : StdSimplex ℝ X) (y : Y) : ℝ :=
  ∑ x, q.weights x * A x y

omit [Fintype X] in
/-- Against a point-mass belief, the expected payoff is the table entry at that state. -/
@[simp]
theorem expectedPayoff_single (A : X → Y → ℝ) (y : Y) (x : X) :
    expectedPayoff A (StdSimplex.single y) x = A x y := by
  classical
  simp [expectedPayoff, StdSimplex.weights_single, Finsupp.single_apply]

omit [Fintype Y] in
/-- A pure action, as a point mass, earns its own payoff. -/
@[simp]
theorem mixedPayoff_single (A : X → Y → ℝ) (x : X) (y : Y) :
    mixedPayoff A (StdSimplex.single x) y = A x y := by
  classical
  simp [mixedPayoff, StdSimplex.weights_single, Finsupp.single_apply]

/-- The row `a` is a best reply to the belief `μ`: no row has a larger expected payoff. -/
def IsBestReply (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (a : X) : Prop :=
  ∀ x, expectedPayoff A μ x ≤ expectedPayoff A μ a

/-- The row `a` is strictly dominated by the mixed action `q`: in every state, `q` earns
strictly more than `a`. -/
def IsStrictlyDominated (A : X → Y → ℝ) (a : X) (q : StdSimplex ℝ X) : Prop :=
  ∀ y, A a y < mixedPayoff A q y

/-- Averaging the mixed payoff of `q` over a belief `μ` equals averaging the expected payoffs of
the rows over `q`. -/
theorem sum_mul_mixedPayoff (A : X → Y → ℝ) (μ : StdSimplex ℝ Y) (q : StdSimplex ℝ X) :
    ∑ y, μ.weights y * mixedPayoff A q y = ∑ x, q.weights x * expectedPayoff A μ x := by
  simp only [mixedPayoff, expectedPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A best reply to some belief is not strictly dominated by any mixed action. -/
theorem IsBestReply.not_isStrictlyDominated {A : X → Y → ℝ} {μ : StdSimplex ℝ Y} {a : X}
    (h : IsBestReply A μ a) (q : StdSimplex ℝ X) : ¬ IsStrictlyDominated A a q := by
  intro hq
  obtain ⟨y₀, hy₀⟩ : ∃ y, μ.weights y ≠ 0 := by
    by_contra! hzero
    exact μ.weights_ne_zero (Finsupp.ext hzero)
  have hpos : 0 < μ.weights y₀ := lt_of_le_of_ne (μ.weights_nonneg y₀) (Ne.symm hy₀)
  have hlt : expectedPayoff A μ a < ∑ y, μ.weights y * mixedPayoff A q y :=
    Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hq y).le (μ.weights_nonneg y))
      ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hq y₀) hpos⟩
  have hle : ∑ x, q.weights x * expectedPayoff A μ x ≤ expectedPayoff A μ a := by
    calc ∑ x, q.weights x * expectedPayoff A μ x
        ≤ ∑ x, q.weights x * expectedPayoff A μ a :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.weights_nonneg x)
      _ = expectedPayoff A μ a := by rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
  rw [sum_mul_mixedPayoff] at hlt
  linarith

/-- A probability vector on `Y` supported on the range of an injective map `f : X → Y` pulls back
to a probability vector on `X` with the same weights. -/
theorem _root_.Convexity.StdSimplex.exists_weights_eq_comp {X' Y' : Type*} [Finite X']
    [Finite Y'] {f : X' → Y'} (hf : Function.Injective f) (μ : StdSimplex ℝ Y')
    (hμ : ∀ y, μ.weights y ≠ 0 → y ∈ Set.range f) :
    ∃ ν : StdSimplex ℝ X', ∀ x, ν.weights x = μ.weights (f x) := by
  have := Fintype.ofFinite X'
  have := Fintype.ofFinite Y'
  have hmem : (fun x => μ.weights (f x)) ∈
      (⋂ (x : X'), { s : X' → ℝ | 0 ≤ s x }) ∩ { s | ∑ x, s x = 1 } := by
    refine ⟨Set.mem_iInter.2 fun x => μ.weights_nonneg (f x), ?_⟩
    change ∑ x, μ.weights (f x) = 1
    rw [← μ.total_of_fintype]
    exact Fintype.sum_of_injective f hf _ _
      (fun y hy => by_contra fun hne => hy (hμ y hne)) (fun _ => rfl)
  rw [← StdSimplex.range_toFun_comp_weights] at hmem
  obtain ⟨ν, hν⟩ := hmem
  exact ⟨ν, fun x => congrFun hν x⟩

/-- Sum against the pushforward of a probability vector along an injective map. -/
theorem _root_.Convexity.StdSimplex.sum_map_weights_mul {f : X → Y} (hf : Function.Injective f)
    (ν : StdSimplex ℝ X) (g : Y → ℝ) :
    ∑ y, (ν.map f).weights y * g y = ∑ x, ν.weights x * g (f x) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun y hy => ?_) (fun x => ?_)).symm
  · rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hy, zero_mul]
  · rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hf]

/-- The pushforward of a probability vector along a map has weights only on its range. -/
theorem _root_.Convexity.StdSimplex.mem_range_of_map_weights_ne_zero {X' Y' : Type*}
    {f : X' → Y'} (ν : StdSimplex ℝ X') {y : Y'} (hy : (ν.map f).weights y ≠ 0) :
    y ∈ Set.range f := by
  by_contra h
  exact hy (by rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ h])

/-- **Sign alternative for a finite matrix**, from von Neumann's minimax theorem. For a real
matrix `M` with finitely many, and at least one, rows and columns, either some mixture `q` of the
rows makes every column total `∑ x, q.weights x * M x y` strictly positive, or some mixture `p` of
the columns makes every row total `∑ y, p.weights y * M x y` nonpositive. The proof reindexes
along `Fintype.equivFin` and takes the row (respectively column) strategy of a saddle point when
the value is positive (respectively nonpositive). -/
theorem strictlyDominatingMix_or_nonpositiveBelief {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (M : m → n → ℝ) :
    (∃ q : Convexity.StdSimplex ℝ m, ∀ y, 0 < ∑ x, q.weights x * M x y) ∨
      (∃ p : Convexity.StdSimplex ℝ n, ∀ x, ∑ y, p.weights y * M x y ≤ 0) := by
  set eX := Fintype.equivFin m
  set eY := Fintype.equivFin n
  let N : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    fun i j => M (eX.symm i) (eY.symm j)
  obtain ⟨p, ν, hp, hν⟩ :=
    matrixGame_exists_isSaddlePointOn Fintype.card_pos Fintype.card_pos N
  have hrow (i) : (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (N *ᵥ ν.weights) =
      ∑ j, N i j * ν.weights j := by
    simp [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec, dotProduct,
      Pi.single_apply]
  have hcol (j) : p.weights ⬝ᵥ (N *ᵥ (StdSimplex.single (R := ℝ) j).weights) =
      ∑ i, p.weights i * N i j := by
    simp [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec_single, dotProduct]
  rcases le_or_gt (p.weights ⬝ᵥ (N *ᵥ ν.weights)) 0 with hv | hv
  · right
    obtain ⟨μ, hμ⟩ := StdSimplex.exists_weights_eq_comp eY.injective ν
      (fun y _ => ⟨eY.symm y, eY.apply_symm_apply y⟩)
    refine ⟨μ, fun x => ?_⟩
    have hx := (hp (StdSimplex.single (eX x))).trans hv
    rw [hrow] at hx
    have hsum : ∑ j, N (eX x) j * ν.weights j = ∑ y, μ.weights y * M x y := by
      rw [← Equiv.sum_comp eY.symm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [N, hμ, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      ring
    linarith
  · left
    obtain ⟨q, hq⟩ := StdSimplex.exists_weights_eq_comp eX.injective p
      (fun x _ => ⟨eX.symm x, eX.apply_symm_apply x⟩)
    refine ⟨q, fun y => ?_⟩
    have hy := hv.trans_le (hν (StdSimplex.single (eY y)))
    rw [hcol] at hy
    have hsum : ∑ i, p.weights i * N i (eY y) = ∑ x, q.weights x * M x y := by
      rw [← Equiv.sum_comp eX.symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [N, hq, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    linarith

/-- **Dichotomy.** For a finite table and any row `a`, some belief makes `a` a best reply or some
mixed action strictly dominates `a`. With no states, the second alternative holds vacuously. -/
theorem exists_isBestReply_or_exists_isStrictlyDominated (A : X → Y → ℝ) (a : X) :
    (∃ μ, IsBestReply A μ a) ∨ ∃ q, IsStrictlyDominated A a q := by
  cases isEmpty_or_nonempty Y with
  | inl hY => exact Or.inr ⟨StdSimplex.single a, fun y => isEmptyElim y⟩
  | inr hY =>
    have : Nonempty X := ⟨a⟩
    rcases strictlyDominatingMix_or_nonpositiveBelief (fun x y => A x y - A a y) with
      ⟨q, hq⟩ | ⟨μ, hμ⟩
    · refine Or.inr ⟨q, fun y => ?_⟩
      have h := hq y
      have hq1 : ∑ x, q.weights x * A a y = A a y := by
        rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, hq1] at h
      rw [mixedPayoff]
      linarith
    · refine Or.inl ⟨μ, fun x => ?_⟩
      have h := hμ x
      simp only [mul_sub, Finset.sum_sub_distrib] at h
      rw [expectedPayoff, expectedPayoff]
      linarith

/-- **Theorem of the alternative for a finite decision table** (Osborne–Rubinstein, Lemma 60.1).
A row `a` is a best reply to some belief over the finitely many states exactly when no mixed
action over the finitely many rows earns strictly more than `a` in every state. -/
theorem exists_isBestReply_iff_not_exists_isStrictlyDominated (A : X → Y → ℝ) (a : X) :
    (∃ μ, IsBestReply A μ a) ↔ ¬ ∃ q, IsStrictlyDominated A a q := by
  constructor
  · rintro ⟨μ, hμ⟩ ⟨q, hq⟩
    exact hμ.not_isStrictlyDominated q hq
  · intro h
    exact (exists_isBestReply_or_exists_isStrictlyDominated A a).resolve_right h

end BestReplyAlternative

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι]

/-- A profile of the players other than `i`: a joint pure choice of every opponent. -/
abbrev OpponentProfile (S : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, S j

/-- The full profile in which `i` plays `b` and every opponent plays as in `τ`. -/
def withAction {i : ι} (τ : OpponentProfile S i) (b : S i) : ∀ j, S j :=
  fun j => if h : j = i then cast (congrArg S h.symm) b else τ ⟨j, h⟩

@[simp]
theorem withAction_self {i : ι} (τ : OpponentProfile S i) (b : S i) : withAction τ b i = b := by
  simp [withAction]

@[simp]
theorem withAction_of_ne {i : ι} (τ : OpponentProfile S i) (b : S i) {j : ι} (h : j ≠ i) :
    withAction τ b j = τ ⟨j, h⟩ := by
  simp [withAction, h]

/-- The opponents' part of a full profile. -/
def opponents (σ : ∀ j, S j) (i : ι) : OpponentProfile S i := fun j => σ j.1

/-- A unilateral change of player `i` is determined by the opponents' part of the profile. -/
theorem update_eq_withAction (σ : ∀ j, S j) (i : ι) (b : S i) :
    Function.update σ i b = withAction (opponents σ i) b := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, opponents]

/-- Changing player `i`'s action in `withAction τ c` replaces `c`. -/
theorem update_withAction {i : ι} (τ : OpponentProfile S i) (c b : S i) :
    Function.update (withAction τ c) i b = withAction τ b := by
  rw [update_eq_withAction]
  congr 1
  funext j
  simp [opponents, withAction_of_ne τ c j.2]

variable [Fintype ι] [∀ j, Fintype (S j)]

/-- Expected payoff to player `i` of the pure action `b` against a joint belief `μ` over opponent
profiles. -/
noncomputable def beliefPayoff (G : StrategicGame ι S) (i : ι)
    (μ : StdSimplex ℝ (OpponentProfile S i)) (b : S i) : ℝ :=
  ∑ τ, μ.weights τ * G.payoff i (withAction τ b)

/-- The joint belief `μ` puts weight only on opponent profiles in the restriction `R`: every
opponent `j` plays in `R j`. The set `R i` is not used. -/
def IsBeliefWithin {i : ι} (μ : StdSimplex ℝ (OpponentProfile S i)) (R : ∀ j, Set (S j)) : Prop :=
  ∀ τ, μ.weights τ ≠ 0 → ∀ j, τ j ∈ R j.1

/-- Against a point-mass belief, the expected payoff is the payoff at that opponent profile. -/
@[simp]
theorem beliefPayoff_single (G : StrategicGame ι S) (i : ι) (τ : OpponentProfile S i) (b : S i) :
    G.beliefPayoff i (StdSimplex.single τ) b = G.payoff i (withAction τ b) := by
  classical
  simp [beliefPayoff, StdSimplex.weights_single, Finsupp.single_apply]

/-- `a` is a best reply of player `i` to the joint belief `μ` among the actions in `T`: no action
of `T` has a larger expected payoff against `μ`. -/
def IsBestReplyToBelief (G : StrategicGame ι S) (i : ι) (μ : StdSimplex ℝ (OpponentProfile S i))
    (T : Set (S i)) (a : S i) : Prop :=
  ∀ b ∈ T, G.beliefPayoff i μ b ≤ G.beliefPayoff i μ a

/-- **Never a best reply iff strictly dominated, within surviving actions** (Osborne–Rubinstein,
Lemma 60.1). In a finite strategic game, let `T` be a set of player `i`'s actions containing `a`,
and let `R` restrict the opponents. Then `a` is a best reply among `T` to some joint belief over
opponent profiles in `R` exactly when no mixed action supported on `T` strictly dominates `a`
against every opponent profile in `R`. -/
theorem exists_isBestReplyToBelief_iff_not_exists_isStrictlyDominatedByMixed
    (G : StrategicGame ι S) (i : ι) (T : Set (S i)) (R : ∀ j, Set (S j)) {a : S i} (ha : a ∈ T) :
    (∃ μ : StdSimplex ℝ (OpponentProfile S i),
        IsBeliefWithin μ R ∧ G.IsBestReplyToBelief i μ T a) ↔
      ¬ ∃ q : StdSimplex ℝ (S i), (∀ b, q.weights b ≠ 0 → b ∈ T) ∧
        G.IsStrictlyDominatedByMixed i a q R := by
  classical
  let Y := {τ : OpponentProfile S i // ∀ j, τ j ∈ R j.1}
  let A : T → Y → ℝ := fun x y => G.payoff i (withAction y.1 x.1)
  have hvalY : Function.Injective (Subtype.val : Y → OpponentProfile S i) :=
    Subtype.val_injective
  have hvalT : Function.Injective (Subtype.val : T → S i) := Subtype.val_injective
  -- domination in the game, on full profiles, versus domination in the table
  have hdom_game (q : StdSimplex ℝ T) :
      BestReplyAlternative.IsStrictlyDominated A ⟨a, ha⟩ q ↔
        G.IsStrictlyDominatedByMixed i a (q.map Subtype.val) R := by
    have hsum (τ : OpponentProfile S i) :
        (∑ b, (q.map Subtype.val).weights b * (-G.payoff i (withAction τ b))) =
          -∑ x : T, q.weights x * G.payoff i (withAction τ x.1) := by
      rw [StdSimplex.sum_map_weights_mul hvalT, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    constructor
    · intro h σ hσ
      simp only [update_eq_withAction σ i, hsum, neg_lt_neg_iff]
      exact h ⟨opponents σ i, fun j => hσ j.1 (Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)⟩
    · intro h y
      obtain ⟨τ, hτ⟩ := y
      have := h (withAction τ a) fun j hj => by
        rw [withAction_of_ne τ a (Finset.ne_of_mem_erase hj)]
        exact hτ ⟨j, _⟩
      simp only [update_withAction, hsum, neg_lt_neg_iff] at this
      exact this
  have hpay (ν : StdSimplex ℝ Y) (b : S i) (hb : b ∈ T) :
      G.beliefPayoff i (ν.map Subtype.val) b = BestReplyAlternative.expectedPayoff A ν ⟨b, hb⟩ := by
    rw [beliefPayoff, StdSimplex.sum_map_weights_mul hvalY]
    rfl
  constructor
  · rintro ⟨μ, hμR, hμ⟩ ⟨q, hqT, hq⟩
    obtain ⟨ν, hν⟩ := StdSimplex.exists_weights_eq_comp hvalY μ
      (fun τ hτ => ⟨⟨τ, hμR τ hτ⟩, rfl⟩)
    have hνμ : ν.map Subtype.val = μ := by
      ext τ
      by_cases hτ : ∀ j, τ j ∈ R j.1
      · rw [StdSimplex.weights_map, show τ = (⟨τ, hτ⟩ : Y).1 from rfl,
          Finsupp.mapDomain_apply_of_injective hvalY, hν]
      · rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
        · by_contra hne
          exact hτ (hμR τ (Ne.symm hne))
        · rintro ⟨y, rfl⟩
          exact hτ y.2
    obtain ⟨q', hq'⟩ := StdSimplex.exists_weights_eq_comp hvalT q
      (fun b hb => ⟨⟨b, hqT b hb⟩, rfl⟩)
    have hqq : q'.map Subtype.val = q := by
      ext b
      by_cases hb : b ∈ T
      · rw [StdSimplex.weights_map, show b = (⟨b, hb⟩ : T).1 from rfl,
          Finsupp.mapDomain_apply_of_injective hvalT, hq']
      · rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
        · by_contra hne
          exact hb (hqT b (Ne.symm hne))
        · rintro ⟨x, rfl⟩
          exact hb x.2
    have hbest : BestReplyAlternative.IsBestReply A ν ⟨a, ha⟩ := by
      intro x
      rw [← hpay ν x.1 x.2, ← hpay ν a ha, hνμ]
      exact hμ x.1 x.2
    exact hbest.not_isStrictlyDominated q' ((hdom_game q').2 (hqq ▸ hq))
  · intro h
    have hnot : ¬ ∃ q, BestReplyAlternative.IsStrictlyDominated A ⟨a, ha⟩ q := by
      rintro ⟨q, hq⟩
      exact h ⟨q.map Subtype.val,
        fun b hb => by
          obtain ⟨x, rfl⟩ := StdSimplex.mem_range_of_map_weights_ne_zero q hb
          exact x.2,
        (hdom_game q).1 hq⟩
    obtain ⟨ν, hν⟩ :=
      (BestReplyAlternative.exists_isBestReply_iff_not_exists_isStrictlyDominated A ⟨a, ha⟩).2 hnot
    refine ⟨ν.map Subtype.val, fun τ hτ => ?_, fun b hb => ?_⟩
    · obtain ⟨y, rfl⟩ := StdSimplex.mem_range_of_map_weights_ne_zero ν hτ
      exact y.2
    · rw [hpay ν b hb, hpay ν a ha]
      exact hν ⟨b, hb⟩

/-- **Never a best reply iff strictly dominated by a mixture** (Osborne–Rubinstein, Lemma 60.1),
unrestricted form. In a finite strategic game, the action `a` of player `i` is a best reply to
some joint belief over opponent profiles exactly when no mixed action of `i` strictly dominates
it. -/
theorem exists_isBestReplyToBelief_iff_not_isStrictlyDominatedByMixed
    (G : StrategicGame ι S) (i : ι) (a : S i) :
    (∃ μ : StdSimplex ℝ (OpponentProfile S i), G.IsBestReplyToBelief i μ Set.univ a) ↔
      ¬ ∃ q : StdSimplex ℝ (S i), G.IsStrictlyDominatedByMixed i a q := by
  have h := G.exists_isBestReplyToBelief_iff_not_exists_isStrictlyDominatedByMixed i Set.univ
    (fun _ => Set.univ) (Set.mem_univ a)
  simp only [IsBeliefWithin, Set.mem_univ, implies_true, true_and] at h
  exact h

end StrategicGame

end MathlibExt.GameTheory
