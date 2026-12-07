/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.CommaDangerFinal
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Iterate

/-!
# Comma termination and cycles in the reduced digraph

For bases `b ≥ 2`, terminating comma sequences have bounded reachable values, while reduced
digraph cycles lift to unbounded comma paths. For `1 ≤ d < b` and a final offset
`u ∈ commaDangerFinalSet b d`, the residue cycles of the interior step (whose length is
`b / Nat.gcd b d` and whose total gain is `commaCycleSum b d u`) lift an interval transition
at a sufficiently large exponent, past the modular pre-period cutoff, to every later exponent
with the same phase modulo `graphPeriod b`. An infinite comma sequence therefore induces
an infinite path in a finite set of reduced-graph vertices, which contains a cycle.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
  Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
  Proposition 11 (`jis-2025-25.5.5-prop-11`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem terminating_acc {b v : ℕ} (h : IsCommaTerminating b v) :
    Acc (fun y x => IsCommaSucc b x y) v := by
  classical
  by_contra hn
  obtain ⟨f, hf, hs⟩ := not_acc_iff_exists_descending_chain.mp hn
  apply h.2.2
  refine ⟨fun n => f (n - 1), h.1, h.2.1, ?_, ?_⟩
  · simpa using hf
  · intro n hn
    simpa only [Nat.add_sub_cancel, Nat.sub_add_cancel hn] using hs (n - 1)

private theorem acc_reachable_bounded {b v : ℕ}
    (h : Acc (fun y x => IsCommaSucc b x y) v) :
    ∃ B, ∀ w, Relation.ReflTransGen (IsCommaSucc b) v w → w ≤ B := by
  classical
  induction h with
  | intro v _ ih =>
    by_cases hs : ∃ y, IsCommaSucc b v y
    · obtain ⟨y, hy⟩ := hs
      obtain ⟨B, hB⟩ := ih y hy
      refine ⟨max v B, ?_⟩
      intro w hw
      rcases hw.cases_head with rfl | ⟨z, hz, hzw⟩
      · exact le_max_left _ _
      · have he : z = y := by
          obtain ⟨a, ha, rfl⟩ := isCommaSucc_iff_isLeast.mp hz
          obtain ⟨c, hc, rfl⟩ := isCommaSucc_iff_isLeast.mp hy
          rw [ha.unique hc]
        subst z
        exact (hB w hzw).trans (le_max_right _ _)
    · refine ⟨v, ?_⟩
      intro w hw
      rcases hw.cases_head with rfl | ⟨z, hz, _⟩
      · exact le_rfl
      · exact (hs ⟨z, hz⟩).elim

private noncomputable def graphPeriod (b : ℕ) : ℕ :=
  ((Finset.Ico 1 b).sigma fun d => insert 0 (commaDangerFinalSet b d)).lcm fun q =>
    sInf {p | 0 < p ∧ ∃ k₀, ∀ k ≥ k₀,
      b ^ k % commaCycleSum b q.1 q.2 = b ^ (k + p) % commaCycleSum b q.1 q.2}

private theorem edge_lift {b : ℕ} {v w : ℕ × ℕ × ℕ}
    (h : commaReducedGraphEdge b v w) :
    ∃ K, ∀ k ≥ K, k % graphPeriod b = v.2.2 →
      ∃ k', k ≤ k' ∧ (k < k' ∨ k = k' ∧ v.1 < w.1) ∧
        k' % graphPeriod b = w.2.2 ∧
        Relation.ReflTransGen (IsCommaSucc b)
          (v.1 * b ^ k - v.2.1) (w.1 * b ^ k' - w.2.1) := by
  obtain ⟨K, hK⟩ := h.2.2.2.2
  refine ⟨K, ?_⟩
  intro k hk hp
  have hs := hK k hk hp
  by_cases hd : v.1 < b - 1
  · refine ⟨k, le_rfl, Or.inr ⟨rfl, ?_⟩, ?_, ?_⟩
    · have hw := h.2.2.1
      simp only [hd, ite_true] at hw
      omega
    · have hw := h.2.2.2.1
      simp only [hd, ite_true] at hw
      exact hp.trans hw.symm
    · have hw := h.2.2.1
      simp only [hd, ite_true] at hw
      simpa only [commaIntervalStep, hd, ite_true, hw] using hs.2.2.1
  · refine ⟨k + 1, by omega, Or.inl (by omega), ?_, ?_⟩
    · have hw := h.2.2.2.1
      simp only [hd, ite_false] at hw
      change w.2.2 = (v.2.2 + 1) % graphPeriod b at hw
      rw [hw, Nat.add_mod, hp, Nat.add_mod_mod]
    · have hw := h.2.2.1
      simp only [hd, ite_false] at hw
      simpa only [commaIntervalStep, hd, ite_false, hw, Nat.one_mul] using hs.2.2.1

private theorem path_lift {b : ℕ} {v w : ℕ × ℕ × ℕ}
    (h : Relation.TransGen (commaReducedGraphEdge b) v w) :
    ∃ K, ∀ k ≥ K, k % graphPeriod b = v.2.2 →
      ∃ k', k ≤ k' ∧ (k < k' ∨ k = k' ∧ v.1 < w.1) ∧
        k' % graphPeriod b = w.2.2 ∧
        Relation.ReflTransGen (IsCommaSucc b)
          (v.1 * b ^ k - v.2.1) (w.1 * b ^ k' - w.2.1) := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h => exact edge_lift h
  | @trans v w z _ _ ih₁ ih₂ =>
    obtain ⟨K₁, h₁⟩ := ih₁
    obtain ⟨K₂, h₂⟩ := ih₂
    refine ⟨max K₁ K₂, ?_⟩
    intro k hk hp
    obtain ⟨k', hkk', hprogress, hp', hpath⟩ := h₁ k ((le_max_left _ _).trans hk) hp
    obtain ⟨k'', hk'k'', hprogress', hp'', hpath'⟩ :=
      h₂ k' (((le_max_right _ _).trans hk).trans hkk') hp'
    refine ⟨k'', hkk'.trans hk'k'', ?_, hp'', hpath.trans hpath'⟩
    rcases hprogress with hlt | ⟨he, hd⟩
    · exact Or.inl (hlt.trans_le hk'k'')
    · rcases hprogress' with hlt | ⟨he', hd'⟩
      · exact Or.inl (he ▸ hlt)
      · exact Or.inr ⟨he.trans he', hd.trans hd'⟩

private theorem terminating_no_cycle (b : ℕ) (hb : 2 ≤ b)
    (hterm : ∀ v, 0 < v → IsCommaTerminating b v) :
    ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x := by
  rintro ⟨x, hx⟩
  have hvalid : 1 ≤ x.1 ∧ x.1 < b ∧ x.2.1 ∈ commaDangerFinalSet b x.1 ∧
      x.2.2 < graphPeriod b := by
    exact hx.head_induction_on
      (motive := fun a _ => 1 ≤ a.1 ∧ a.1 < b ∧ a.2.1 ∈ commaDangerFinalSet b a.1 ∧
        a.2.2 < graphPeriod b) (fun h => h.1) (fun h _ _ => h.1)
  have hL : 0 < graphPeriod b := by omega
  have hU := (commaDanger_final_iff_mem b x.1 3 x.2.1 hb hvalid.1 hvalid.2.1
    (by decide)).2 hvalid.2.2.1
  obtain ⟨K, hK⟩ := path_lift hx
  let k₀ := graphPeriod b * (K + b ^ 2 + 1) + x.2.2
  have hk₀ : K + b ^ 2 + 1 ≤ k₀ := by
    have := Nat.le_mul_of_pos_left (K + b ^ 2 + 1) hL
    dsimp only [k₀]
    omega
  have hp₀ : k₀ % graphPeriod b = x.2.2 := by
    simp only [k₀, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt hvalid.2.2.2]
  have hv₀ : 0 < x.1 * b ^ k₀ - x.2.1 := by
    have := Nat.lt_pow_self (n := k₀) (by omega : 1 < b)
    have := Nat.le_mul_of_pos_left (b ^ k₀) (by omega : 0 < x.1)
    omega
  obtain ⟨B, hB⟩ := acc_reachable_bounded (terminating_acc (hterm _ hv₀))
  have hreach (n : ℕ) : ∃ k, n ≤ k ∧ K ≤ k ∧ k % graphPeriod b = x.2.2 ∧
      Relation.ReflTransGen (IsCommaSucc b)
        (x.1 * b ^ k₀ - x.2.1) (x.1 * b ^ k - x.2.1) := by
    induction n with
    | zero => exact ⟨k₀, Nat.zero_le _, by omega, hp₀, .refl⟩
    | succ n ih =>
      obtain ⟨k, hnk, hk, hp, hpath⟩ := ih
      obtain ⟨k', hkk', hprogress, hp', hpath'⟩ := hK k hk hp
      have hlt : k < k' := by rcases hprogress with h | ⟨_, h⟩ <;> omega
      exact ⟨k', by omega, hk.trans hkk', hp', hpath.trans hpath'⟩
  obtain ⟨k, hnk, _, _, hpath⟩ := hreach (B + b ^ 2 + 1)
  have hbound := hB _ hpath
  have := Nat.lt_pow_self (n := k) (by omega : 1 < b)
  have := Nat.le_mul_of_pos_left (b ^ k) (by omega : 0 < x.1)
  omega

private theorem comma_succ_strict {b n m : ℕ} (hb : 2 ≤ b) (h : IsCommaSucc b n m) :
    n < m := by
  obtain ⟨y, hy, hm, _⟩ := h
  have hd : 0 < y.val := by
    rw [← hy.2]
    exact Nat.div_pos (Nat.pow_log_le_self b hy.1.ne') (Nat.pow_pos (by omega))
  omega

private theorem infinite_path {b v : ℕ} {a : ℕ → ℕ} (h : IsInfiniteCommaSeq b v a)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    Relation.ReflTransGen (IsCommaSucc b) (a i) (a j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl (a := a i) (r := IsCommaSucc b)
  | succ n ih =>
    simpa only [Nat.add_assoc] using ih.tail (h.2.2.2 (i + n) (by omega))

private theorem infinite_lower_bound {b v : ℕ} {a : ℕ → ℕ}
    (h : IsInfiniteCommaSeq b v a) (n : ℕ) : n + a 1 ≤ a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := comma_succ_strict h.1 (h.2.2.2 (n + 1) (by omega))
    omega

private theorem infinite_last_below {b v : ℕ} {a : ℕ → ℕ}
    (h : IsInfiniteCommaSeq b v a) (T : ℕ) (hT : a 1 < T) :
    ∃ i u, 1 ≤ i ∧ 0 < u ∧ u ≤ b ^ 2 ∧ a i = T - u ∧ a i < T ∧
      ∀ m, IsCommaSucc b (a i) m → T ≤ m := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ T ≤ a j := by
    have := infinite_lower_bound h T
    exact ⟨T + 1, by omega, by omega⟩
  let j := Nat.find hex
  have hj : 1 ≤ j ∧ T ≤ a j := Nat.find_spec hex
  have hj₂ : 2 ≤ j := by
    by_contra! hj'
    have he : j = 1 := by omega
    rw [he] at hj
    omega
  have hi : 1 ≤ j - 1 := by omega
  have hmin : ¬ (1 ≤ j - 1 ∧ T ≤ a (j - 1)) := Nat.find_min hex (by omega)
  have hlo : a (j - 1) < T := by omega
  have hs : IsCommaSucc b (a (j - 1)) (a j) := by
    simpa only [Nat.sub_add_cancel hj.1] using h.2.2.2 (j - 1) hi
  obtain ⟨y, hy, hm⟩ := isCommaSucc_iff_isLeast.mp hs
  have hdiff : b * (a (j - 1) % b) + y.val < b ^ 2 := calc
    _ < b * (a (j - 1) % b) + b := Nat.add_lt_add_left y.isLt _
    _ = b * (a (j - 1) % b + 1) := (Nat.mul_succ ..).symm
    _ ≤ b ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left b (Nat.mod_lt _ (by omega : 0 < b))
  refine ⟨j - 1, T - a (j - 1), hi, by omega, by omega, by omega, hlo, ?_⟩
  intro m hs'
  obtain ⟨z, hz, hm'⟩ := isCommaSucc_iff_isLeast.mp hs'
  have he : m = a j := by rw [hm', hm, hz.unique hy]
  simpa only [he] using hj.2

private def boundaryState (b K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, K)
  | n + 1 =>
    let s := boundaryState b K n
    if s.1 < b - 1 then (s.1 + 1, s.2) else (1, s.2 + 1)

private theorem boundary_valid (b K n : ℕ) (hb : 2 ≤ b) :
    1 ≤ (boundaryState b K n).1 ∧ (boundaryState b K n).1 < b ∧
      K ≤ (boundaryState b K n).2 := by
  induction n with
  | zero => simp only [boundaryState]; omega
  | succ n ih =>
    simp only [boundaryState]
    split <;> omega

private theorem boundary_top (b K n : ℕ) :
    (boundaryState b K (n + 1)).1 * b ^ (boundaryState b K (n + 1)).2 =
      if (boundaryState b K n).1 < b - 1 then
        ((boundaryState b K n).1 + 1) * b ^ (boundaryState b K n).2
      else b ^ ((boundaryState b K n).2 + 1) := by
  simp only [boundaryState]
  split <;> simp

private theorem boundary_gap (b K n : ℕ) (hb : 2 ≤ b) :
    (boundaryState b K (n + 1)).1 * b ^ (boundaryState b K (n + 1)).2 =
      (boundaryState b K n).1 * b ^ (boundaryState b K n).2 +
        b ^ (boundaryState b K n).2 := by
  rw [boundary_top]
  have hv := boundary_valid b K n hb
  split
  · rw [Nat.add_mul, Nat.one_mul]
  · have he : (boundaryState b K n).1 + 1 = b := by omega
    rw [Nat.pow_succ']
    calc
      b * b ^ (boundaryState b K n).2 =
          ((boundaryState b K n).1 + 1) * b ^ (boundaryState b K n).2 :=
        congrArg (fun d => d * b ^ (boundaryState b K n).2) he.symm
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]

private theorem cycle_of_bounded_path (b L : ℕ) (f : ℕ → ℕ × ℕ × ℕ)
    (hbound : ∀ n, (f n).1 < b ∧ (f n).2.1 < b ^ 2 + 1 ∧ (f n).2.2 < L)
    (hedge : ∀ n, commaReducedGraphEdge b (f n) (f (n + 1))) :
    ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x := by
  classical
  let g (n : ℕ) : Fin b × Fin (b ^ 2 + 1) × Fin L :=
    (⟨(f n).1, (hbound n).1⟩, ⟨(f n).2.1, (hbound n).2.1⟩,
      ⟨(f n).2.2, (hbound n).2.2⟩)
  have hni := not_injective_infinite_finite g
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, he, hne⟩ := hni
  have hef : f i = f j := by
    have hh := congrArg (fun q : Fin b × Fin (b ^ 2 + 1) × Fin L =>
      (q.1.val, q.2.1.val, q.2.2.val)) he
    simpa only [g] using hh
  have hpath (i t : ℕ) :
      Relation.TransGen (commaReducedGraphEdge b) (f i) (f (i + t + 1)) := by
    induction t with
    | zero => simpa using Relation.TransGen.single (hedge i)
    | succ t ih => simpa only [Nat.add_assoc] using ih.tail (hedge (i + t + 1))
  have hcycle (i j : ℕ) (hij : i < j) (he : f i = f j) :
      ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x := by
    have hh := hpath i (j - i - 1)
    have hindex : i + (j - i - 1) + 1 = j := by omega
    rw [hindex, ← he] at hh
    exact ⟨f i, hh⟩
  by_cases hij : i < j
  · exact hcycle i j hij hef
  · exact hcycle j i (by omega) hef.symm

private theorem no_cycle_terminating_of_periodic (b : ℕ) (hb : 2 ≤ b)
    (hcycle : ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x)
    (hperiod : 0 < graphPeriod b ∧ ∃ K, ∀ d u u' k k₂, 1 ≤ d → d < b →
      u ∈ commaDangerFinalSet b d → K ≤ k → k ≤ k₂ →
      k % graphPeriod b = k₂ % graphPeriod b →
      commaIntervalStep b d u k u' → commaIntervalStep b d u k₂ u') :
    ∀ v, 0 < v → IsCommaTerminating b v := by
  classical
  intro v hv
  refine ⟨hb, hv, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨hL, K, hK⟩ := hperiod
  let K₀ := max (K + 3) (a 1 + b ^ 2 + 1)
  let T (n : ℕ) := (boundaryState b K₀ n).1 * b ^ (boundaryState b K₀ n).2
  have hlarge (n : ℕ) : a 1 + b ^ 2 < b ^ (boundaryState b K₀ n).2 := by
    have hs := boundary_valid b K₀ n hb
    have hk : a 1 + b ^ 2 + 1 ≤ (boundaryState b K₀ n).2 :=
      (le_max_right _ _).trans hs.2.2
    have := Nat.lt_pow_self (n := (boundaryState b K₀ n).2) (by omega : 1 < b)
    omega
  have hT (n : ℕ) : a 1 < T n := by
    have hs := boundary_valid b K₀ n hb
    have := Nat.le_mul_of_pos_left (b ^ (boundaryState b K₀ n).2) (by omega :
      0 < (boundaryState b K₀ n).1)
    have := hlarge n
    dsimp only [T]
    omega
  have hlast (n : ℕ) := infinite_last_below ha (T n) (hT n)
  choose i u hi hu huB hau hlo hfin using hlast
  have hmem (n : ℕ) : u n ∈ commaDangerFinalSet b (boundaryState b K₀ n).1 := by
    have hs := boundary_valid b K₀ n hb
    have hk : 2 < (boundaryState b K₀ n).2 := by
      have := (le_max_left (K + 3) (a 1 + b ^ 2 + 1)).trans hs.2.2
      omega
    apply (commaDanger_final_iff_mem b _ _ _ hb hs.1 hs.2.1 hk).1
    refine ⟨hu n, huB n, Or.inr ?_⟩
    intro m hm
    exact hfin n m (by simpa only [hau n, T] using hm)
  have hstep (n : ℕ) : commaIntervalStep b (boundaryState b K₀ n).1 (u n)
      (boundaryState b K₀ n).2 (u (n + 1)) := by
    have hgap := boundary_gap b K₀ n hb
    change T (n + 1) = T n + b ^ (boundaryState b K₀ n).2 at hgap
    have hnum : a (i n) < a (i (n + 1)) := by
      have := hlarge n
      have := hau n
      have := hau (n + 1)
      have := huB (n + 1)
      omega
    have hii : i n ≤ i (n + 1) := by
      by_contra! hh
      have hp := infinite_path ha (i (n + 1)) (i n) (hi (n + 1)) hh.le
      have := le_of_comma_path hp
      omega
    unfold commaIntervalStep
    rw [← boundary_top b K₀ n]
    refine ⟨hu (n + 1), huB (n + 1), ?_, Or.inr ?_⟩
    · simpa only [hau n, hau (n + 1), T] using infinite_path ha (i n) (i (n + 1)) (hi n) hii
    · intro m hm
      exact hfin (n + 1) m (by simpa only [hau (n + 1), T] using hm)
  let f (n : ℕ) : ℕ × ℕ × ℕ :=
    ((boundaryState b K₀ n).1, u n, (boundaryState b K₀ n).2 % graphPeriod b)
  have hbound (n : ℕ) : (f n).1 < b ∧ (f n).2.1 < b ^ 2 + 1 ∧
      (f n).2.2 < graphPeriod b :=
    ⟨(boundary_valid b K₀ n hb).2.1, by dsimp only [f]; have := huB n; omega,
      Nat.mod_lt _ hL⟩
  have hedge (n : ℕ) : commaReducedGraphEdge b (f n) (f (n + 1)) := by
    have hs := boundary_valid b K₀ n hb
    have hs' := boundary_valid b K₀ (n + 1) hb
    refine ⟨⟨hs.1, hs.2.1, hmem n, Nat.mod_lt _ hL⟩,
      ⟨hs'.1, hs'.2.1, hmem (n + 1), Nat.mod_lt _ hL⟩, ?_, ?_,
      (boundaryState b K₀ n).2, ?_⟩
    · change (boundaryState b K₀ (n + 1)).1 =
        if (boundaryState b K₀ n).1 < b - 1 then (boundaryState b K₀ n).1 + 1 else 1
      simp only [boundaryState]
      split <;> rfl
    · change (boundaryState b K₀ (n + 1)).2 % graphPeriod b =
        if (boundaryState b K₀ n).1 < b - 1 then (boundaryState b K₀ n).2 % graphPeriod b
        else ((boundaryState b K₀ n).2 % graphPeriod b + 1) % graphPeriod b
      simp only [boundaryState]
      split
      · rfl
      · exact (Nat.mod_add_mod _ _ _).symm
    · intro k hk hp
      have hsK : K ≤ (boundaryState b K₀ n).2 := by
        have := (le_max_left (K + 3) (a 1 + b ^ 2 + 1)).trans hs.2.2
        omega
      exact hK _ _ _ _ _ hs.1 hs.2.1 (hmem n) hsK hk hp.symm (hstep n)
  exact hcycle (cycle_of_bounded_path b (graphPeriod b) f hbound hedge)

private def interior (b d x : ℕ) : ℕ := x + b * (x % b) + d

private theorem interior_mod (b d x : ℕ) : interior b d x % b = (x + d) % b := by
  simp only [interior, Nat.add_mod, Nat.mul_mod_right,
    Nat.add_zero, Nat.mod_mod]

private theorem interior_iterate_mod (b d x n : ℕ) :
    (interior b d)^[n] x % b = (x + n * d) % b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', interior_mod, Nat.add_mod, ih, Nat.mod_add_mod]
    rw [Nat.add_mod_mod, Nat.succ_mul, Nat.add_assoc]

private theorem interior_iterate_sum (b d x n : ℕ) :
    (interior b d)^[n] x = x + ∑ i ∈ Finset.range n, (b * ((x + i * d) % b) + d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (interior b d)^[n] x + b * ((interior b d)^[n] x % b) + d = _
    rw [interior_iterate_mod, ih, Finset.sum_range_succ]
    omega

private theorem interior_translate (b d x c : ℕ) (hc : b ∣ c) :
    interior b d (x + c) = interior b d x + c := by
  have hm : (x + c) % b = x % b := by simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hc,
    Nat.add_zero, Nat.mod_mod]
  simp only [interior, hm]
  omega

private theorem interior_iterate_translate (b d x c n : ℕ) (hc : b ∣ c) :
    (interior b d)^[n] (x + c) = (interior b d)^[n] x + c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, interior_translate _ _ _ _ hc,
      Function.iterate_succ_apply']

private theorem cycle_sum_dvd (b d u : ℕ) : b ∣ commaCycleSum b d u := by
  have hqd : b ∣ b / Nat.gcd b d * d := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right b d
    have hmul : b / Nat.gcd b d * d = b * t := by
      calc
        _ = b / Nat.gcd b d * (Nat.gcd b d * t) := congrArg (fun c => b / Nat.gcd b d * c) ht
        _ = _ := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left b d)]
    rw [hmul]
    exact dvd_mul_right b t
  rw [commaCycleSum_eq_sum_residues_mul_add]
  exact Nat.dvd_add (dvd_mul_left b _) hqd

private theorem interior_cycle (b d k u : ℕ)
    (hu : u ≤ d * b ^ k) (hk : 1 ≤ k) :
    (interior b d)^[b / Nat.gcd b d] (d * b ^ k - u) =
      d * b ^ k - u + commaCycleSum b d u := by
  have hdvd : b ∣ d * b ^ k := dvd_mul_of_dvd_right
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow b hk) d
  have hdvd' : (b : ℤ) ∣ (d * b ^ k : ℕ) := by exact_mod_cast hdvd
  have hres (i : ℕ) : (d * b ^ k - u + i * d) % b =
      ((((i * d : ℕ) : ℤ) - u) % b).toNat := by
    calc
      _ = (((d * b ^ k - u + i * d : ℕ) : ℤ) % b).toNat := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      _ = _ := by
        have he : ((d * b ^ k - u + i * d : ℕ) : ℤ) =
            ((i * d : ℕ) : ℤ) - u + (d * b ^ k : ℕ) := by
          rw [Nat.cast_add, Nat.cast_sub hu]
          omega
        rw [he, Int.add_emod, Int.emod_eq_zero_of_dvd hdvd', Int.add_zero, Int.emod_emod]
  rw [interior_iterate_sum]
  congr 1
  unfold commaCycleSum
  apply Finset.sum_congr rfl
  intro i _
  rw [hres, Nat.mul_comm]

private theorem interior_cycles (b d k u t : ℕ)
    (hu : u ≤ d * b ^ k) (hk : 1 ≤ k) :
    (interior b d)^[b / Nat.gcd b d * t] (d * b ^ k - u) =
      d * b ^ k - u + t * commaCycleSum b d u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, interior_cycle b d k u hu hk,
      interior_iterate_translate _ _ _ _ _ (cycle_sum_dvd b d u), ih, Nat.succ_mul]
    omega

private theorem digit_window {b d k m : ℕ} (hd : 1 ≤ d) (hdb : d < b)
    (hlo : d * b ^ k ≤ m) (hhi : m < (d + 1) * b ^ k) : commaMsd b m = d := by
  apply commaMsd_eq_of_pow_bounds _ _ hlo hhi
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans hlo
  · rw [Nat.pow_succ']
    exact hhi.trans_le (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ b))

private theorem successor_digit {b d k n m : ℕ} (hd : 1 ≤ d) (hdb : d < b)
    (hlo : d * b ^ k ≤ m) (hhi : m < (d + 1) * b ^ k) (h : IsCommaSucc b n m) :
    m = interior b d n := by
  obtain ⟨y, hy, hm, _⟩ := h
  have hval : y.val = d := by
    have he := digit_window hd hdb hlo hhi
    rw [hm] at he
    exact hy.2.symm.trans he
  rw [hm, hval]
  rfl

private theorem interior_successor {b d k n : ℕ} (hd : 1 ≤ d) (hdb : d < b)
    (hlo : d * b ^ k ≤ n) (hhi : interior b d n < (d + 1) * b ^ k) :
    IsCommaSucc b n (interior b d n) := by
  have hlom : d * b ^ k ≤ interior b d n := by dsimp only [interior]; omega
  refine ⟨⟨d, hdb⟩, ⟨?_, digit_window hd hdb hlom hhi⟩, rfl, ?_⟩
  · have := Nat.pow_pos (n := k) (by omega : 0 < b)
    dsimp only [interior] at hlom ⊢
    have := Nat.mul_pos (by omega : 0 < d) this
    omega
  · intro y hy hc
    have hlo' : d * b ^ k ≤ n + b * (n % b) + y.val := by omega
    have hhi' : n + b * (n % b) + y.val < (d + 1) * b ^ k := by
      dsimp only [interior] at hhi
      change y.val < d at hy
      omega
    have he := digit_window hd hdb hlo' hhi'
    have hval := hc.2
    rw [he] at hval
    change y.val < d at hy
    omega

private theorem candidate_has_successor {b n : ℕ} (hc : ∃ y, IsCommaCandidate b n y) :
    ∃ m, IsCommaSucc b n m := by
  classical
  have hex : ∃ j, ∃ y : Fin b, y.val = j ∧ IsCommaCandidate b n y := by
    obtain ⟨y, hy⟩ := hc
    exact ⟨y.val, y, rfl, hy⟩
  obtain ⟨y, hyj, hy⟩ := Nat.find_spec hex
  refine ⟨n + b * (n % b) + y.val, y, hy, rfl, ?_⟩
  intro z hz hc'
  exact Nat.find_min hex (by omega) ⟨z, rfl, hc'⟩

private theorem final_successor {b d k u : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 3 ≤ k) (hu : u ∈ commaDangerFinalSet b d)
    (hc : d * b ^ k ≤ interior b d (d * b ^ k - u)) :
    IsCommaSucc b (d * b ^ k - u) (interior b d (d * b ^ k - u)) := by
  have hU := (commaDanger_final_iff_mem b d k u hb hd hdb (by omega)).2 hu
  have hP : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega : 1 < b) (by omega : 2 < k)
  have hdiff : b * ((d * b ^ k - u) % b) + d < b ^ 2 := calc
    _ < b * ((d * b ^ k - u) % b) + b := Nat.add_lt_add_left hdb _
    _ = b * ((d * b ^ k - u) % b + 1) := (Nat.mul_succ ..).symm
    _ ≤ b ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left b (Nat.mod_lt _ (by omega : 0 < b))
  have hhi : interior b d (d * b ^ k - u) < (d + 1) * b ^ k := by
    dsimp only [interior]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hcand : IsCommaCandidate b (d * b ^ k - u) ⟨d, hdb⟩ := by
    refine ⟨?_, digit_window hd hdb hc hhi⟩
    have := Nat.pow_pos (n := k) (by omega : 0 < b)
    have := Nat.mul_pos (by omega : 0 < d) this
    change 0 < interior b d (d * b ^ k - u)
    omega
  obtain ⟨m, hm⟩ := candidate_has_successor ⟨_, hcand⟩
  have hmlo : d * b ^ k ≤ m := by
    rcases hU.2.2 with ht | ht
    · exact (hm.not_isCommaTerminal ht).elim
    · exact ht m hm
  have hmhi : m < (d + 1) * b ^ k := by
    obtain ⟨y, hy, he⟩ := isCommaSucc_iff_isLeast.mp hm
    have hy_le := hy.2 hcand
    change y.val ≤ d at hy_le
    dsimp only [interior] at hhi
    omega
  have he := successor_digit hd hdb hmlo hmhi hm
  simpa only [he] using hm

private theorem interior_path_iterate {b d k x y : ℕ} (hd : 1 ≤ d) (hdb : d < b)
    (hlo : d * b ^ k ≤ x) (hpath : Relation.ReflTransGen (IsCommaSucc b) x y)
    (hhi : y < (d + 1) * b ^ k) : ∃ N, (interior b d)^[N] x = y := by
  revert hhi
  induction hpath with
  | refl => intro _; exact ⟨0, rfl⟩
  | @tail z w hp hs ih =>
    intro hhi
    have hzw := le_of_comma_path (Relation.ReflTransGen.single hs)
    obtain ⟨N, hN⟩ := ih (hzw.trans_lt hhi)
    have hwlo := hlo.trans (le_of_comma_path (hp.tail hs))
    have he := successor_digit hd hdb hwlo hhi hs
    exact ⟨N + 1, by rw [Function.iterate_succ_apply', hN, ← he]⟩

private theorem final_path_iterate {b d k u y : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 3 ≤ k) (hu : u ∈ commaDangerFinalSet b d)
    (hpath : Relation.ReflTransGen (IsCommaSucc b) (d * b ^ k - u) y)
    (hhi : y < (d + 1) * b ^ k) : ∃ N, (interior b d)^[N] (d * b ^ k - u) = y := by
  rcases hpath.cases_head with rfl | ⟨m, hm, hrest⟩
  · exact ⟨0, rfl⟩
  · have hU := (commaDanger_final_iff_mem b d k u hb hd hdb (by omega)).2 hu
    have hmlo : d * b ^ k ≤ m := by
      rcases hU.2.2 with ht | ht
      · exact (hm.not_isCommaTerminal ht).elim
      · exact ht m hm
    have hmhi := (le_of_comma_path hrest).trans_lt hhi
    have he := successor_digit hd hdb hmlo hmhi hm
    obtain ⟨N, hN⟩ := interior_path_iterate hd hdb hmlo hrest hhi
    exact ⟨N + 1, by rw [Function.iterate_succ_apply, ← he]; exact hN⟩

private theorem interior_iterate_le (b d x i j : ℕ) (hij : i ≤ j) :
    (interior b d)^[i] x ≤ (interior b d)^[j] x := by
  exact Function.monotone_iterate_of_id_le
    (f := interior b d) (by intro n; dsimp only [interior, id]; omega) hij x

private theorem iterate_comma_path {b d k x : ℕ} (hd : 1 ≤ d) (hdb : d < b)
    (hlo : d * b ^ k ≤ x) (N : ℕ) (hhi : (interior b d)^[N] x < (d + 1) * b ^ k) :
    Relation.ReflTransGen (IsCommaSucc b) x ((interior b d)^[N] x) := by
  revert hhi
  induction N with
  | zero => intro _; exact .refl
  | succ N ih =>
    intro hhi
    have hlow : d * b ^ k ≤ (interior b d)^[N] x :=
      hlo.trans (interior_iterate_le b d x 0 N (Nat.zero_le _))
    have hhigh := (interior_iterate_le b d x N (N + 1) (by omega)).trans_lt hhi
    have hs := interior_successor hd hdb hlow
      (by simpa only [Function.iterate_succ_apply'] using hhi)
    simpa only [Function.iterate_succ_apply'] using (ih hhigh).tail hs

private theorem iterate_from_final {b d k u : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 3 ≤ k) (hu : u ∈ commaDangerFinalSet b d)
    (hc : d * b ^ k ≤ interior b d (d * b ^ k - u)) (N : ℕ) (hN : 0 < N)
    (hhi : (interior b d)^[N] (d * b ^ k - u) < (d + 1) * b ^ k) :
    Relation.ReflTransGen (IsCommaSucc b) (d * b ^ k - u)
      ((interior b d)^[N] (d * b ^ k - u)) := by
  have he : N = (N - 1) + 1 := by omega
  rw [he, Function.iterate_succ_apply] at hhi ⊢
  exact (iterate_comma_path hd hdb hc (N - 1) hhi).head
    (final_successor hb hd hdb hk hu hc)

private theorem interval_top {b d k : ℕ} (hdb : d < b) :
    (if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)) = (d + 1) * b ^ k := by
  split
  · rfl
  · have he : d + 1 = b := by omega
    rw [he, Nat.pow_succ']

private theorem interval_crosses {b d k u u' : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hdb : d < b) (hk : 3 ≤ k) (hu : u ∈ commaDangerFinalSet b d)
    (hstep : commaIntervalStep b d u k u') :
    d * b ^ k ≤ interior b d (d * b ^ k - u) := by
  have hU := (commaDanger_final_iff_mem b d k u hb hd hdb (by omega)).2 hu
  have hp := hstep.2.2.1
  rw [interval_top hdb] at hp
  have hP : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega : 1 < b) (by omega : 2 < k)
  have hbP : b ^ k ≤ d * b ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have hneq : d * b ^ k - u ≠ (d + 1) * b ^ k - u' := by
    have := hstep.2.1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rcases hp.cases_head with he | ⟨m, hm, hrest⟩
  · exact (hneq he).elim
  · have hmlo : d * b ^ k ≤ m := by
      rcases hU.2.2 with ht | ht
      · exact (hm.not_isCommaTerminal ht).elim
      · exact ht m hm
    have hmhi : m < (d + 1) * b ^ k := by
      have := le_of_comma_path hrest
      have := hstep.1
      omega
    rw [successor_digit hd hdb hmlo hmhi hm] at hmlo
    exact hmlo

private theorem interval_final_offset {b d k u u' : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hdb : d < b) (hk : 3 ≤ k) (hstep : commaIntervalStep b d u k u') :
    u' ∈ commaDangerFinalSet b (if d < b - 1 then d + 1 else 1) := by
  by_cases h : d < b - 1
  · simp only [h, ite_true]
    apply (commaDanger_final_iff_mem b (d + 1) k u' hb (by omega) (by omega) (by omega)).1
    have hf := hstep.2.2.2
    simp only [h, ite_true] at hf
    exact ⟨hstep.1, hstep.2.1, hf⟩
  · simp only [h, ite_false]
    apply (commaDanger_final_iff_mem b 1 (k + 1) u' hb (by omega) (by omega) (by omega)).1
    have hf := hstep.2.2.2
    simp only [h, ite_false] at hf
    simpa only [Nat.one_mul] using ⟨hstep.1, hstep.2.1, hf⟩

private theorem interval_lift_mod {b d k k₂ u u' : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hdb : d < b) (hk : 3 ≤ k) (hkk₂ : k ≤ k₂) (hu : u ∈ commaDangerFinalSet b d)
    (hmod : b ^ k % commaCycleSum b d u = b ^ k₂ % commaCycleSum b d u)
    (hstep : commaIntervalStep b d u k u') : commaIntervalStep b d u k₂ u' := by
  have hU := (commaDanger_final_iff_mem b d k u hb hd hdb (by omega)).2 hu
  have hP : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega : 1 < b) (by omega : 2 < k)
  have hpowle : b ^ k ≤ b ^ k₂ := Nat.pow_le_pow_right (by omega) hkk₂
  have hbP : b ^ k ≤ d * b ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have hu₁ : u ≤ d * b ^ k := by omega
  have hu₂ : u ≤ d * b ^ k₂ := hu₁.trans (Nat.mul_le_mul_left d hpowle)
  have hp := hstep.2.2.1
  rw [interval_top hdb] at hp
  have hend₁ : (d + 1) * b ^ k - u' < (d + 1) * b ^ k := by
    have := hstep.1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hu' : u' ≤ (d + 1) * b ^ k := by
    have := hstep.2.1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨N, hN⟩ := final_path_iterate hb hd hdb hk hu hp hend₁
  have hNpos : 0 < N := by
    by_contra! hh
    have he : N = 0 := by omega
    rw [he, Function.iterate_zero_apply] at hN
    have := hstep.2.1
    rw [Nat.add_mul, Nat.one_mul] at hN
    omega
  let S := commaCycleSum b d u
  obtain ⟨t, ht⟩ := Nat.ModEq.dvd' hmod
  have hpower : b ^ k₂ = b ^ k + t * S := by
    have hs := Nat.sub_add_cancel hpowle
    rw [ht, Nat.mul_comm (commaCycleSum b d u) t] at hs
    dsimp only [S]
    omega
  have hstart : d * b ^ k₂ - u = d * b ^ k - u + d * (t * S) := by
    rw [hpower, Nat.mul_add]
    omega
  have hstart' : d * b ^ k - u + (d + 1) * (t * S) = d * b ^ k₂ - u + t * S := by
    rw [hstart, Nat.add_mul, Nat.one_mul]
    omega
  have hend : (d + 1) * b ^ k₂ - u' =
      (d + 1) * b ^ k - u' + (d + 1) * (t * S) := by
    rw [hpower, Nat.mul_add]
    omega
  have hdiv : b ∣ t * S := dvd_mul_of_dvd_right (cycle_sum_dvd b d u) t
  have hshift : (interior b d)^[N] (d * b ^ k₂ - u + t * S) =
      (d + 1) * b ^ k₂ - u' := by
    rw [← hstart', interior_iterate_translate _ _ _ _ _ (dvd_mul_of_dvd_right hdiv (d + 1)),
      hN, ← hend]
  have htotal : (interior b d)^[N + b / Nat.gcd b d * t] (d * b ^ k₂ - u) =
      (d + 1) * b ^ k₂ - u' := by
    rw [Function.iterate_add_apply, interior_cycles b d k₂ u t hu₂ (by omega)]
    exact hshift
  have hcross := interval_crosses hb hd hdb hk hu hstep
  have hcross' : d * b ^ k₂ ≤ interior b d (d * b ^ k₂ - u) := by
    rw [hstart, interior_translate _ _ _ _ (dvd_mul_of_dvd_right hdiv d),
      hpower, Nat.mul_add]
    omega
  have hend₂ : (d + 1) * b ^ k₂ - u' < (d + 1) * b ^ k₂ := by
    have := hstep.1
    have htop := Nat.mul_le_mul_left (d + 1) hpowle
    omega
  have hpath := iterate_from_final hb hd hdb (by omega) hu hcross'
    (N + b / Nat.gcd b d * t) (by omega) (htotal ▸ hend₂)
  rw [htotal] at hpath
  have hmem := interval_final_offset hb hd hdb hk hstep
  have hfinal : IsCommaTerminal b ((d + 1) * b ^ k₂ - u') ∨
      ∀ m, IsCommaSucc b ((d + 1) * b ^ k₂ - u') m → (d + 1) * b ^ k₂ ≤ m := by
    by_cases h : d < b - 1
    · simp only [h, ite_true] at hmem
      exact ((commaDanger_final_iff_mem b (d + 1) k₂ u' hb (by omega) (by omega)
        (by omega)).2 hmem).2.2
    · simp only [h, ite_false] at hmem
      have he : b ^ (k₂ + 1) = (d + 1) * b ^ k₂ := by
        simpa only [h, ite_false] using (interval_top (k := k₂) hdb)
      simpa only [Nat.one_mul, he] using
        ((commaDanger_final_iff_mem b 1 (k₂ + 1) u' hb (by omega) (by omega)
          (by omega)).2 hmem).2.2
  rw [commaIntervalStep, interval_top hdb]
  exact ⟨hstep.1, hstep.2.1, hpath, hfinal⟩

private theorem cycle_sum_pos {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (u : ℕ) :
    0 < commaCycleSum b d u := by
  have hq : 0 < b / Nat.gcd b d := Nat.div_gcd_pos_of_pos_left d (by omega)
  have hu : u ≤ d * b ^ (u + 1) := by
    have := Nat.lt_pow_self (n := u + 1) (by omega : 1 < b)
    have := Nat.le_mul_of_pos_left (b ^ (u + 1)) (by omega : 0 < d)
    omega
  have hmono := interior_iterate_le b d (d * b ^ (u + 1) - u) 1
    (b / Nat.gcd b d) (by omega)
  rw [interior_cycle b d (u + 1) u hu (by omega), Function.iterate_one] at hmono
  dsimp only [interior] at hmono
  omega

private theorem pow_period_exists (b S : ℕ) (hS : 0 < S) :
    ∃ p, 0 < p ∧ ∃ K, ∀ k ≥ K, b ^ k % S = b ^ (k + p) % S := by
  classical
  let f (n : ℕ) : Fin S := ⟨b ^ n % S, Nat.mod_lt _ hS⟩
  have hni := not_injective_infinite_finite f
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, he, hne⟩ := hni
  have he' : b ^ i % S = b ^ j % S := congrArg Fin.val he
  have hperiod (i j : ℕ) (hij : i < j) (he : b ^ i % S = b ^ j % S) :
      ∃ p, 0 < p ∧ ∃ K, ∀ k ≥ K, b ^ k % S = b ^ (k + p) % S := by
    refine ⟨j - i, by omega, i, ?_⟩
    intro k hk
    have hidx : k = i + (k - i) := by omega
    have hidx' : k + (j - i) = j + (k - i) := by omega
    rw [hidx', hidx, Nat.pow_add, Nat.pow_add, Nat.mul_mod, he, ← Nat.mul_mod]
    simp only [Nat.add_sub_cancel_left]
  by_cases hij : i < j
  · exact hperiod i j hij he'
  · exact hperiod j i (by omega) he'.symm

private noncomputable def powerPeriod (b S : ℕ) : ℕ :=
  sInf {p | 0 < p ∧ ∃ K, ∀ k ≥ K, b ^ k % S = b ^ (k + p) % S}

private theorem power_period_spec (b S : ℕ) (hS : 0 < S) :
    0 < powerPeriod b S ∧ ∃ K, ∀ k ≥ K,
      b ^ k % S = b ^ (k + powerPeriod b S) % S := by
  exact Nat.sInf_mem
    (s := {p | 0 < p ∧ ∃ K, ∀ k ≥ K, b ^ k % S = b ^ (k + p) % S})
    (pow_period_exists b S hS)

private theorem pow_mod_lift {b S p L K k k₂ : ℕ}
    (hperiod : ∀ n ≥ K, b ^ n % S = b ^ (n + p) % S) (hpL : p ∣ L)
    (hk : K ≤ k) (hkk₂ : k ≤ k₂) (hmod : k % L = k₂ % L) :
    b ^ k % S = b ^ k₂ % S := by
  obtain ⟨t, ht⟩ := hpL.trans (Nat.ModEq.dvd' hmod)
  have hidx : k₂ = k + t * p := by
    have hs := Nat.sub_add_cancel hkk₂
    rw [ht, Nat.mul_comm p t] at hs
    omega
  rw [hidx]
  have hmul (n : ℕ) : b ^ k % S = b ^ (k + n * p) % S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hperiod _ (hk.trans (Nat.le_add_right _ _)))
  exact hmul t


private theorem graph_phase_lifting (b : ℕ) (hb : 2 ≤ b) :
    0 < graphPeriod b ∧ ∃ K, ∀ d u u' k k₂, 1 ≤ d → d < b →
      u ∈ commaDangerFinalSet b d → K ≤ k → k ≤ k₂ →
      k % graphPeriod b = k₂ % graphPeriod b →
      commaIntervalStep b d u k u' → commaIntervalStep b d u k₂ u' := by
  classical
  let A := (Finset.Ico 1 b).sigma fun d => insert 0 (commaDangerFinalSet b d)
  let P (q : Σ _ : ℕ, ℕ) := powerPeriod b (commaCycleSum b q.1 q.2)
  have hA (q : Σ _ : ℕ, ℕ) (hq : q ∈ A) : 1 ≤ q.1 ∧ q.1 < b :=
    Finset.mem_Ico.mp (Finset.mem_sigma.mp hq).1
  have hpos (q : Σ _ : ℕ, ℕ) (hq : q ∈ A) : 0 < P q :=
    (power_period_spec b _ (cycle_sum_pos hb (hA q hq).1 q.2)).1
  have hgraph : graphPeriod b = A.lcm P := rfl
  have hL : 0 < graphPeriod b := by
    rw [hgraph]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun q hq => (hpos q hq).ne')
  let cutoff (q : Σ _ : ℕ, ℕ) :=
    if h : 1 ≤ q.1 ∧ q.1 < b then
      ((power_period_spec b _ (cycle_sum_pos hb h.1 q.2)).2).choose else 0
  have hcut (q : Σ _ : ℕ, ℕ) (hq : q ∈ A) : ∀ k ≥ cutoff q,
      b ^ k % commaCycleSum b q.1 q.2 = b ^ (k + P q) % commaCycleSum b q.1 q.2 := by
    dsimp only [cutoff]
    rw [dite_eq_left (hA q hq)]
    exact ((power_period_spec b _ (cycle_sum_pos hb (hA q hq).1 q.2)).2).choose_spec
  refine ⟨hL, max 3 (A.sup cutoff), ?_⟩
  intro d u u' k k₂ hd hdb hu hk hkk₂ hmod hstep
  have hq : (⟨d, u⟩ : Σ _ : ℕ, ℕ) ∈ A :=
    Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hd, hdb⟩, Finset.mem_insert_of_mem hu⟩
  have hpL : P ⟨d, u⟩ ∣ graphPeriod b := by
    rw [hgraph]
    exact Finset.dvd_lcm (f := P) hq
  have hcutoff : cutoff ⟨d, u⟩ ≤ k :=
    (Finset.le_sup hq).trans ((le_max_right _ _).trans hk)
  have hres := pow_mod_lift (hcut ⟨d, u⟩ hq) hpL hcutoff hkk₂ hmod
  exact interval_lift_mod hb hd hdb ((le_max_left _ _).trans hk) hkk₂ hu hres hstep

/-- For `b ≥ 2`, all base-`b` comma sequences with positive initial values terminate if and only if
`G_b'` has no cycle.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 11 (`jis-2025-25.5.5-prop-11`). -/
public theorem commaTerminating_iff_no_cycle (b : ℕ) (hb : 2 ≤ b) :
    (∀ v, 0 < v → IsCommaTerminating b v) ↔
      ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x := by
  constructor
  · exact terminating_no_cycle b hb
  · intro hcycle
    exact no_cycle_terminating_of_periodic b hb hcycle (graph_phase_lifting b hb)

end

end MetaMathlibExt
