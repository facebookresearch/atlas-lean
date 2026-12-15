/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.HoneycombBridge

/-!
# Self-avoiding walks on the honeycomb lattice as vertex lists

An `n`-step self-avoiding walk from the origin is a list of `n + 1` distinct vertices,
consecutive ones adjacent. The counts are submultiplicative, so their `n`-th roots converge
(Fekete's lemma) to the connective constant. Convergence or divergence of the generating
function at a point bounds the connective constant.

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge Filter Topology

/-- A list of vertices is a self-avoiding walk when its vertices are distinct and consecutive
vertices are adjacent. -/
def IsSAWList (l : List HoneycombVertex) : Prop := l.Nodup ∧ l.IsChain Adjacent

/-- The $n$-step self-avoiding walks from the origin, as lists of $n + 1$ vertices. -/
def SAW (n : ℕ) : Type :=
  {l : List HoneycombVertex // l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l}

/-! ### Direction labels of a vertex list -/

open Classical in
/-- The direction label of the step from `v` to `w`, or `0` when they are not adjacent. -/
noncomputable def stepDirection (v w : HoneycombVertex) : Fin 3 :=
  if h : Adjacent v w then h.choose else 0

theorem step_stepDirection {v w : HoneycombVertex} (h : Adjacent v w) :
    step v (stepDirection v w) = w := by
  unfold stepDirection
  split <;> rename_i h'
  · exact h'.choose_spec
  · exact absurd h h'

theorem stepDirection_step (v : HoneycombVertex) (d : Fin 3) :
    stepDirection v (step v d) = d :=
  step_injective v (step_stepDirection ⟨d, rfl⟩)

/-- The direction labels of the consecutive steps of a vertex list. -/
noncomputable def stepDirections : List HoneycombVertex → List (Fin 3)
  | [] => []
  | [_] => []
  | v :: w :: l => stepDirection v w :: stepDirections (w :: l)

theorem length_stepDirections :
    ∀ l : List HoneycombVertex, (stepDirections l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | v :: w :: l => by
    rw [stepDirections, List.length_cons, length_stepDirections (w :: l)]
    simp

/-- A walk is recovered from its first vertex and its direction labels. -/
theorem scanl_step_stepDirections : ∀ (v : HoneycombVertex) (l : List HoneycombVertex),
    (v :: l).IsChain Adjacent → List.scanl step v (stepDirections (v :: l)) = v :: l
  | v, [], _ => by simp [stepDirections]
  | v, w :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [stepDirections, List.scanl_cons, step_stepDirection h.1,
      scanl_step_stepDirections w l h.2]

theorem scanl_step_stepDirections_of_head {l : List HoneycombVertex}
    (hhead : l.head? = some origin) (hchain : l.IsChain Adjacent) :
    List.scanl step origin (stepDirections l) = l := by
  cases l with
  | nil => simp at hhead
  | cons v l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact scanl_step_stepDirections _ l hchain

/-- The direction labels of the walk taking the steps `ds` are `ds`. -/
theorem stepDirections_scanl_step : ∀ (v : HoneycombVertex) (ds : List (Fin 3)),
    stepDirections (List.scanl step v ds) = ds
  | v, [] => by simp [stepDirections]
  | v, d :: ds => by
    have ih := stepDirections_scanl_step (step v d) ds
    cases ds with
    | nil => simp [stepDirections, stepDirection_step]
    | cons e ds =>
      rw [List.scanl_cons] at ih
      rw [List.scanl_cons, List.scanl_cons, stepDirections, ih, stepDirection_step]

/-- Taking any sequence of steps gives a walk. -/
theorem isChain_scanl_step : ∀ (v : HoneycombVertex) (ds : List (Fin 3)),
    (List.scanl step v ds).IsChain Adjacent
  | v, [] => by simp
  | v, d :: ds => by
    have ih := isChain_scanl_step (step v d) ds
    rw [List.scanl_cons]
    cases ds with
    | nil =>
      rw [List.scanl_nil]
      exact List.isChain_cons_cons.2 ⟨⟨d, rfl⟩, List.isChain_singleton _⟩
    | cons e ds =>
      rw [List.scanl_cons] at ih ⊢
      exact List.isChain_cons_cons.2 ⟨⟨d, rfl⟩, ih⟩

private theorem ofFn_getD_eq {n : ℕ} {L : List (Fin 3)} (hL : L.length = n) :
    List.ofFn (fun i : Fin n ↦ L.getD i 0) = L := by
  apply List.ext_getElem (by simp [hL])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- The direction word of an `n`-step self-avoiding walk. -/
noncomputable def SAW.word {n : ℕ} (s : SAW n) : Fin n → Fin 3 :=
  fun i ↦ (stepDirections s.1).getD i 0

theorem SAW.ofFn_word {n : ℕ} (s : SAW n) : List.ofFn s.word = stepDirections s.1 :=
  ofFn_getD_eq (by rw [length_stepDirections, s.2.1, Nat.add_sub_cancel])

theorem SAW.word_injective {n : ℕ} : Function.Injective (SAW.word (n := n)) := by
  intro s t h
  have h' : stepDirections s.1 = stepDirections t.1 := by
    rw [← s.ofFn_word, ← t.ofFn_word, h]
  apply Subtype.ext
  rw [← scanl_step_stepDirections_of_head s.2.2.1 s.2.2.2.2,
    ← scanl_step_stepDirections_of_head t.2.2.1 t.2.2.2.2, h']

theorem finite_SAW (n : ℕ) : Finite (SAW n) :=
  Finite.of_injective _ SAW.word_injective

instance (n : ℕ) : Finite (SAW n) := finite_SAW n

/-- The number of $n$-step self-avoiding walks from the origin. -/
noncomputable def sawCount (n : ℕ) : ℕ := Nat.card (SAW n)

/-! ### A walk of every length -/

/-- The zigzag walk along the horizontal axis: its vertices alternate between the two sides. -/
def zigzag (k : ℕ) : HoneycombVertex := ⟨((k / 2 : ℕ) : ℤ), 0, decide (k % 2 = 1)⟩

private def zigzagRank (v : HoneycombVertex) : ℤ := 2 * v.x + if v.side then 1 else 0

private theorem zigzagRank_zigzag (k : ℕ) : zigzagRank (zigzag k) = k := by
  simp only [zigzagRank, zigzag, decide_eq_true_eq]
  split_ifs <;> omega

theorem zigzag_injective : Function.Injective zigzag := by
  intro a b h
  have := congrArg zigzagRank h
  rw [zigzagRank_zigzag, zigzagRank_zigzag] at this
  exact_mod_cast this

theorem adjacent_zigzag (k : ℕ) : Adjacent (zigzag k) (zigzag (k + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · refine ⟨0, ?_⟩
    have h1 : (k + 1) / 2 = k / 2 := by omega
    have h2 : (k + 1) % 2 = 1 := by omega
    simp [zigzag, step, h, h1, h2]
  · refine ⟨1, ?_⟩
    have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
    have h2 : (k + 1) % 2 = 0 := by omega
    simp [zigzag, step, h, h1, h2]

theorem sawCount_pos (n : ℕ) : 0 < sawCount n := by
  have : Nonempty (SAW n) := ⟨⟨(List.range (n + 1)).map zigzag, by simp,
    by rw [List.range_succ_eq_map]; simp [zigzag, origin],
    ⟨List.nodup_range.map zigzag_injective,
      (List.isChain_map zigzag).2 ((List.isChain_range_succ _ n).2 fun m _ ↦ adjacent_zigzag m)⟩⟩⟩
  exact Nat.card_pos

/-! ### Splitting a walk -/

/-- The lattice symmetry taking `v` to the origin: a translation when `v` is on the `false`
side, and a point reflection exchanging the two sides otherwise. -/
def recenter (v w : HoneycombVertex) : HoneycombVertex :=
  if v.side then ⟨v.x - w.x, v.y - w.y, !w.side⟩ else ⟨w.x - v.x, w.y - v.y, w.side⟩

theorem recenter_self (v : HoneycombVertex) : recenter v v = origin := by
  rcases v with ⟨x, y, s⟩
  cases s <;> simp [recenter, origin]

theorem recenter_injective (v : HoneycombVertex) : Function.Injective (recenter v) := by
  rcases v with ⟨a, b, s⟩
  intro w₁ w₂ h
  rcases w₁ with ⟨x₁, y₁, s₁⟩
  rcases w₂ with ⟨x₂, y₂, s₂⟩
  cases s <;> cases s₁ <;> cases s₂ <;> simp [recenter] at h ⊢ <;> omega

theorem recenter_step (v w : HoneycombVertex) (d : Fin 3) :
    recenter v (step w d) = step (recenter v w) d := by
  rcases v with ⟨a, b, s⟩
  rcases w with ⟨x, y, t⟩
  cases s <;> cases t <;> fin_cases d <;> simp [recenter, step] <;> omega

theorem adjacent_recenter (v : HoneycombVertex) {u w : HoneycombVertex} (h : Adjacent u w) :
    Adjacent (recenter v u) (recenter v w) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d, (recenter_step v u d).symm⟩

/-- Moves a vertex list by the lattice symmetry taking its first vertex to the origin. -/
def rebase (l : List HoneycombVertex) : List HoneycombVertex :=
  l.map (recenter (l.head?.getD origin))

theorem length_rebase (l : List HoneycombVertex) : (rebase l).length = l.length := by
  simp [rebase]

theorem head?_rebase {l : List HoneycombVertex} (hl : l ≠ []) :
    (rebase l).head? = some origin := by
  cases l with
  | nil => exact absurd rfl hl
  | cons v l => simp [rebase, recenter_self]

theorem isSAWList_rebase {l : List HoneycombVertex} (hl : IsSAWList l) :
    IsSAWList (rebase l) :=
  ⟨hl.1.map (recenter_injective _),
    (List.isChain_map _).2 (hl.2.imp fun _ _ h ↦ adjacent_recenter _ h)⟩

/-- Splits an $(m + n)$-step walk after its first $m$ steps; the second piece is moved back to
the origin. -/
def splitWalk (m n : ℕ) (s : SAW (m + n)) : SAW m × SAW n :=
  (⟨s.1.take (m + 1), by rw [List.length_take, s.2.1]; omega,
      by simp [List.head?_take, s.2.2.1],
      ⟨s.2.2.2.1.sublist (List.take_sublist ..), s.2.2.2.2.take (m + 1)⟩⟩,
    ⟨rebase (s.1.drop m), by rw [length_rebase, List.length_drop, s.2.1]; omega,
      head?_rebase (List.ne_nil_of_length_pos (by rw [List.length_drop, s.2.1]; omega)),
      isSAWList_rebase ⟨s.2.2.2.1.sublist (List.drop_sublist ..), s.2.2.2.2.drop m⟩⟩)

theorem splitWalk_injective (m n : ℕ) : Function.Injective (splitWalk m n) := by
  intro s t h
  have h1 : s.1.take (m + 1) = t.1.take (m + 1) := congrArg (fun p ↦ Subtype.val p.1) h
  have h2 : rebase (s.1.drop m) = rebase (t.1.drop m) := congrArg (fun p ↦ Subtype.val p.2) h
  have hv : (s.1.drop m).head? = (t.1.drop m).head? := by
    rw [List.head?_drop, List.head?_drop]
    have := congrArg (fun l ↦ l[m]?) h1
    simpa [List.getElem?_take] using this
  have hd : s.1.drop m = t.1.drop m := by
    unfold rebase at h2
    rw [hv] at h2
    exact List.map_injective_iff.2 (recenter_injective _) h2
  apply Subtype.ext
  rw [← List.take_append_drop m s.1, ← List.take_append_drop m t.1, hd]
  congr 1
  have := congrArg (List.take m) h1
  rw [List.take_take, List.take_take, min_eq_left (Nat.le_add_right m 1)] at this
  exact this

theorem sawCount_add_le (m n : ℕ) : sawCount (m + n) ≤ sawCount m * sawCount n := by
  unfold sawCount
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (splitWalk_injective m n)

/-! ### Fekete's lemma -/

private theorem sawCount_pos_real (n : ℕ) : (0 : ℝ) < sawCount n := by
  exact_mod_cast sawCount_pos n

theorem subadditive_log_sawCount : Subadditive fun n ↦ Real.log (sawCount n) := by
  intro m n
  dsimp only
  rw [← Real.log_mul (sawCount_pos_real m).ne' (sawCount_pos_real n).ne']
  exact Real.log_le_log (sawCount_pos_real _) (by exact_mod_cast sawCount_add_le m n)

theorem bddBelow_log_sawCount_div :
    BddBelow (Set.range fun n : ℕ ↦ Real.log (sawCount n) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (sawCount_pos n))) n.cast_nonneg

theorem sawCount_rpow_eq_exp (n : ℕ) :
    (sawCount n : ℝ) ^ (1 / n : ℝ) = Real.exp (Real.log (sawCount n) / n) := by
  rw [Real.rpow_def_of_pos (sawCount_pos_real n), mul_one_div]

theorem tendsto_sawCount_rpow_exp_lim :
    Tendsto (fun n ↦ (sawCount n : ℝ) ^ (1 / n : ℝ)) atTop
      (𝓝 (Real.exp subadditive_log_sawCount.lim)) :=
  ((Real.continuous_exp.tendsto _).comp
    (subadditive_log_sawCount.tendsto_lim bddBelow_log_sawCount_div)).congr
    fun n ↦ (sawCount_rpow_eq_exp n).symm

/-- The connective constant: the infimum over $n \ge 1$ of $c_n^{1/n}$, where $c_n$ is
`sawCount n`. By `tendsto_sawCount_rpow` it is also the limit of these roots (Fekete's lemma). -/
noncomputable def connectiveConstant : ℝ :=
  ⨅ n : ℕ, (sawCount (n + 1) : ℝ) ^ (1 / (n + 1 : ℝ))

theorem connectiveConstant_eq_exp_lim :
    connectiveConstant = Real.exp subadditive_log_sawCount.lim := by
  unfold connectiveConstant
  have hle : ∀ n : ℕ, Real.exp subadditive_log_sawCount.lim ≤
      (sawCount (n + 1) : ℝ) ^ (1 / (n + 1 : ℝ)) := by
    intro n
    rw [← Nat.cast_add_one, sawCount_rpow_eq_exp]
    exact Real.exp_le_exp.2
      (subadditive_log_sawCount.lim_le_div bddBelow_log_sawCount_div (Nat.succ_ne_zero n))
  have hT : Tendsto (fun n : ℕ ↦ (sawCount (n + 1) : ℝ) ^ (1 / (n + 1 : ℝ))) atTop
      (𝓝 (Real.exp subadditive_log_sawCount.lim)) :=
    ((tendsto_add_atTop_iff_nat 1).2 tendsto_sawCount_rpow_exp_lim).congr fun n ↦ by simp
  refine le_antisymm (ge_of_tendsto' hT fun n ↦ ciInf_le ?_ n) (le_ciInf hle)
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem connectiveConstant_nonneg : 0 ≤ connectiveConstant := by
  rw [connectiveConstant_eq_exp_lim]
  exact (Real.exp_pos _).le

theorem tendsto_sawCount_rpow :
    Tendsto (fun n ↦ (sawCount n : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 connectiveConstant) := by
  rw [connectiveConstant_eq_exp_lim]
  exact tendsto_sawCount_rpow_exp_lim

theorem le_connectiveConstant_of_not_summable {x : ℝ} (hx : 0 < x)
    (h : ¬ Summable fun n ↦ (sawCount n : ℝ) * x ^ n) : x⁻¹ ≤ connectiveConstant := by
  by_contra hlt
  obtain ⟨r, hμr, hrx⟩ := exists_between (not_le.1 hlt)
  have hr : 0 ≤ r := connectiveConstant_nonneg.trans hμr.le
  have hrx1 : r * x < 1 :=
    calc r * x < x⁻¹ * x := mul_lt_mul_of_pos_right hrx hx
      _ = 1 := inv_mul_cancel₀ hx.ne'
  apply h
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (mul_nonneg hr hx.le) hrx1) ?_
  filter_upwards [tendsto_sawCount_rpow.eventually (gt_mem_nhds hμr), eventually_ne_atTop 0]
    with n hn hn0
  have hc : (sawCount n : ℝ) ≤ r ^ n := by
    rw [← Real.rpow_inv_natCast_pow (Nat.cast_nonneg (sawCount n)) hn0]
    refine pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_ n
    rw [← one_div]
    exact hn.le
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le n)), mul_pow]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hx.le n)

theorem connectiveConstant_le_of_summable {x : ℝ} (hx : 0 < x)
    (h : Summable fun n ↦ (sawCount n : ℝ) * x ^ n) : connectiveConstant ≤ x⁻¹ := by
  refine le_of_tendsto tendsto_sawCount_rpow ?_
  filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one),
    eventually_ne_atTop 0] with n hn hn0
  have hc : (sawCount n : ℝ) ≤ x⁻¹ ^ n := by
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (pow_pos hx n)).2 hn.le
  calc (sawCount n : ℝ) ^ (1 / n : ℝ) ≤ (x⁻¹ ^ n) ^ (1 / n : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by positivity)
    _ = x⁻¹ := by rw [one_div, Real.pow_rpow_inv_natCast (inv_nonneg.2 hx.le) hn0]

end Combinatorics.HoneycombSAW
