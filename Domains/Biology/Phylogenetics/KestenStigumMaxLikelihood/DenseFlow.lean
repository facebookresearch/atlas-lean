/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.ReconstructionU

/-!
# Ancestral reconstruction on locally dense trees below the Kesten–Stigum threshold

The `ℓ`-completion of a rooted tree pads each leaf with a complete binary tree; `cnt t j` is
the number of its vertices at depth `j`. A tree is *locally* `(ℓ, ℘)`-dense if every vertex at
a depth that is a multiple of `ℓ` has at least `2^ℓ - ℘` descendants `ℓ` levels below in the
completion. (Roch–Sly state Definition 3.4 as a whole-level count; the proof of their
Claim 3.1 uses this per-vertex form, which is what their constructions supply.)

Spreading a unit flow evenly over the descendants at each `ℓ`-level, the flow into a vertex at
depth `k` is at most `ρ^{-(⌈k/ℓ⌉ - 1)}`, `ρ = 2^ℓ - ℘`. With branch lengths at most `g`, the
second moment of the EKPS statistic is then at most `1 + ρ q / (1 - q)` with `q = e^{2g}/s`,
whenever `e^{2g} < s` and `s^ℓ ≤ ρ`. Such `s` and `ℓ` exist exactly when `g < g* = log √2`
(`e^{2g*} = 2`), and then the maximum-likelihood root estimate is correct with probability
bounded away from `1/2` uniformly in the size of the tree.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution RTreeU

variable {X : Type*}

/- The number of vertices at depth `j` below the root of the `ℓ`-completion (each leaf padded by
a complete binary tree). -/
def cnt : RTreeU X → ℕ → ℕ
  | .leaf _, j => 2 ^ j
  | .unary _ _, 0 => 1
  | .unary _ s, j + 1 => cnt s j
  | .node _ _ _ _, 0 => 1
  | .node _ l _ r, j + 1 => cnt l j + cnt r j

theorem cnt_zero (t : RTreeU X) : cnt t 0 = 1 := by cases t <;> simp [cnt]

theorem cnt_pos (t : RTreeU X) (j : ℕ) : 0 < cnt t j := by
  induction t generalizing j with
  | leaf _ => simp [cnt]
  | unary w s ih => cases j <;> simp [cnt, ih]
  | node a l b r ihl _ => cases j <;> simp [cnt]; have := ihl ‹_›; omega

/- The remaining number of levels to the next `ℓ`-level after one step down. -/
def nextR (ℓ r : ℕ) : ℕ := if r = 1 then ℓ else r - 1

/- Local `(ℓ, ℘)`-density, `r` the number of levels from the current vertex down to the next
`ℓ`-level (`r = ℓ` at an `ℓ`-level). -/
def DenseOff (ℓ ℘ : ℕ) : ℕ → RTreeU X → Prop
  | _, .leaf _ => True
  | r, .unary w s => (r = ℓ → 2 ^ ℓ - ℘ ≤ cnt (.unary w s) ℓ) ∧ DenseOff ℓ ℘ (nextR ℓ r) s
  | r, .node a l b r' =>
      (r = ℓ → 2 ^ ℓ - ℘ ≤ cnt (.node a l b r') ℓ) ∧ DenseOff ℓ ℘ (nextR ℓ r) l ∧
        DenseOff ℓ ℘ (nextR ℓ r) r'

/- A rooted tree is locally `(ℓ, ℘)`-dense. -/
def LocDense (ℓ ℘ : ℕ) (t : RTreeU X) : Prop := DenseOff ℓ ℘ ℓ t

variable [DecidableEq X]

/- The even-split flow: the current `ℓ`-level ancestor has mass `m` spread evenly over its `N`
descendants on the next `ℓ`-level, `r` levels below the current vertex. -/
noncomputable def flowR (ℓ : ℕ) : ℝ → ℕ → ℕ → RTreeU X → X → ℝ
  | m, N, r, .leaf x => fun y => if y = x then m * cnt (.leaf x : RTreeU X) r / N else 0
  | m, N, r, .unary _ s =>
      if r = 1 then flowR ℓ (m / N) (cnt s ℓ) ℓ s else flowR ℓ m N (r - 1) s
  | m, N, r, .node _ l _ r' =>
      if r = 1 then fun y => flowR ℓ (m / N) (cnt l ℓ) ℓ l y + flowR ℓ (m / N) (cnt r' ℓ) ℓ r' y
      else fun y => flowR ℓ m N (r - 1) l y + flowR ℓ m N (r - 1) r' y

omit [DecidableEq X] in
theorem flowSumU_add (t : RTreeU X) (Ψ Φ : X → ℝ) :
    flowSumU t (fun y => Ψ y + Φ y) = flowSumU t Ψ + flowSumU t Φ := by
  simp [flowSumU, List.sum_map_add]

omit [DecidableEq X] in
/- The flow outside a subtree's labels does not affect its flow sum. -/
theorem flowSumU_congr {t : RTreeU X} {Ψ Φ : X → ℝ} (h : ∀ x ∈ t.labels, Ψ x = Φ x) :
    flowSumU t Ψ = flowSumU t Φ := by
  unfold flowSumU
  congr 1
  exact List.map_congr_left fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)

/- The flow of a subtree vanishes off its labels. -/
theorem flowR_eq_zero_of_notMem (ℓ : ℕ) (m : ℝ) (N r : ℕ) (t : RTreeU X) {y : X}
    (hy : y ∉ t.labels) : flowR ℓ m N r t y = 0 := by
  induction t generalizing m N r with
  | leaf x =>
    simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil,
      List.mem_singleton] at hy
    simp [flowR, hy]
  | unary w s ih =>
    rw [labels_unary] at hy
    simp only [flowR]; split_ifs <;> exact ih _ _ _ hy
  | node a l b r' ihl ihr =>
    rw [labels_node, List.mem_append, not_or] at hy
    simp only [flowR]; split_ifs <;> simp [ihl _ _ _ hy.1, ihr _ _ _ hy.2]

/- **Conservation.** The flow into the leaves of a subtree is its inflow `m · cnt t r / N`. -/
theorem flowSumU_flowR (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℝ) (N : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (t : RTreeU X) (hnd : t.labels.Nodup) :
    flowSumU t (flowR ℓ m N r t) = m * cnt t r / N := by
  induction t generalizing m N r with
  | leaf x => simp [flowSumU, RTreeU.leaves, flowR]
  | unary w s ih =>
    rw [labels_unary] at hnd
    rw [flowSumU_unary]
    simp only [flowR]
    split_ifs with h1
    · subst h1
      rw [ih (m / N) (cnt s ℓ) hℓ hnd]
      have := cnt_pos s ℓ
      simp only [cnt, cnt_zero, Nat.cast_one, mul_one]
      field_simp
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [ih m N (by omega) hnd]
      simp [cnt]
  | node a l b r' ihl ihr =>
    have hnd' := hnd
    rw [labels_node, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    rw [flowSumU_node]
    simp only [flowR]
    split_ifs with h1
    · subst h1
      rw [flowSumU_congr (t := l) (Φ := flowR ℓ (m / N) (cnt l ℓ) ℓ l) (fun x hx => by
          rw [flowR_eq_zero_of_notMem ℓ _ _ _ r' (fun h => hdisj _ hx _ h rfl), add_zero]),
        flowSumU_congr (t := r') (Φ := flowR ℓ (m / N) (cnt r' ℓ) ℓ r') (fun x hx => by
          rw [flowR_eq_zero_of_notMem ℓ _ _ _ l (fun h => hdisj _ h _ hx rfl), zero_add]),
        ihl _ _ hℓ hndl, ihr _ _ hℓ hndr]
      have := cnt_pos l ℓ
      have := cnt_pos r' ℓ
      simp only [cnt, cnt_zero]
      field_simp
      ring
    · obtain ⟨r'', rfl⟩ : ∃ r'', r = r'' + 1 := ⟨r - 1, by omega⟩
      rw [flowSumU_congr (t := l) (Φ := flowR ℓ m N (r'' + 1 - 1) l) (fun x hx => by
          rw [flowR_eq_zero_of_notMem ℓ _ _ _ r' (fun h => hdisj _ hx _ h rfl), add_zero]),
        flowSumU_congr (t := r') (Φ := flowR ℓ m N (r'' + 1 - 1) r') (fun x hx => by
          rw [flowR_eq_zero_of_notMem ℓ _ _ _ l (fun h => hdisj _ h _ hx rfl), zero_add]),
        ihl m N (by omega) hndl, ihr m N (by omega) hndr]
      simp only [cnt, Nat.add_sub_cancel]
      push_cast
      ring

/-! ### Flow bounds -/

/- Every child subtree at global depth `k + 1` (the subtree hanging at a vertex of depth `k`)
receives a flow in `[0, M (k + 1)]`. -/
def FBnd (M : ℕ → ℝ) (Ψ : X → ℝ) : ℕ → RTreeU X → Prop
  | _, .leaf _ => True
  | k, .unary _ s => (0 ≤ flowSumU s Ψ ∧ flowSumU s Ψ ≤ M (k + 1)) ∧ FBnd M Ψ (k + 1) s
  | k, .node _ l _ r =>
      (0 ≤ flowSumU l Ψ ∧ flowSumU l Ψ ≤ M (k + 1)) ∧
        (0 ≤ flowSumU r Ψ ∧ flowSumU r Ψ ≤ M (k + 1)) ∧ FBnd M Ψ (k + 1) l ∧ FBnd M Ψ (k + 1) r

omit [DecidableEq X] in
theorem FBnd_congr {M : ℕ → ℝ} {Ψ Φ : X → ℝ} {k : ℕ} {t : RTreeU X}
    (h : ∀ x ∈ t.labels, Ψ x = Φ x) (hF : FBnd M Φ k t) : FBnd M Ψ k t := by
  induction t generalizing k with
  | leaf _ => trivial
  | unary w s ih =>
    rw [labels_unary] at h
    obtain ⟨h1, h2⟩ := hF
    exact ⟨by rwa [flowSumU_congr h], ih h h2⟩
  | node a l b r ihl ihr =>
    rw [labels_node] at h
    have hl : ∀ x ∈ l.labels, Ψ x = Φ x := fun x hx => h x (List.mem_append_left _ hx)
    have hr : ∀ x ∈ r.labels, Ψ x = Φ x := fun x hx => h x (List.mem_append_right _ hx)
    obtain ⟨h1, h2, h3, h4⟩ := hF
    exact ⟨by rwa [flowSumU_congr hl], by rwa [flowSumU_congr hr], ihl hl h3, ihr hr h4⟩

omit [DecidableEq X] in
theorem cnt_child_le_unary (w : ℝ) (s : RTreeU X) {r : ℕ} (hr : 1 ≤ r) :
    cnt s (r - 1) ≤ cnt (.unary w s) r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp [cnt]

omit [DecidableEq X] in
theorem cnt_child_le_node_left (a : ℝ) (l : RTreeU X) (b : ℝ) (r' : RTreeU X) {r : ℕ}
    (hr : 1 ≤ r) : cnt l (r - 1) ≤ cnt (.node a l b r') r := by
  obtain ⟨r'', rfl⟩ : ∃ r'', r = r'' + 1 := ⟨r - 1, by omega⟩
  simp [cnt]

omit [DecidableEq X] in
theorem cnt_child_le_node_right (a : ℝ) (l : RTreeU X) (b : ℝ) (r' : RTreeU X) {r : ℕ}
    (hr : 1 ≤ r) : cnt r' (r - 1) ≤ cnt (.node a l b r') r := by
  obtain ⟨r'', rfl⟩ : ∃ r'', r = r'' + 1 := ⟨r - 1, by omega⟩
  simp [cnt]

omit [DecidableEq X] in
theorem rho_inv_pow_anti {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 1 ≤ s) {a b : ℕ} (h : a ≤ b) :
    ρ * (s ^ b)⁻¹ ≤ ρ * (s ^ a)⁻¹ := by
  have hs0 : 0 < s := by linarith
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hs0 a) (pow_le_pow_right₀ hs h)) hρ

omit [DecidableEq X] in
theorem rho_step_bound {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs0 : 0 < s) {ℓ : ℕ} (hsρ : s ^ ℓ ≤ ρ) (n : ℕ) :
    ρ * (s ^ n)⁻¹ ≤ ρ * (s ^ (n + ℓ))⁻¹ * ρ := by
  have h1 : 0 < s ^ n := pow_pos hs0 n
  have h2 : 0 < s ^ ℓ := pow_pos hs0 ℓ
  have hA : 0 ≤ ρ * (s ^ n)⁻¹ := by positivity
  have hB : 1 ≤ ρ / s ^ ℓ := (one_le_div h2).mpr hsρ
  calc ρ * (s ^ n)⁻¹ = ρ * (s ^ n)⁻¹ * 1 := by ring
    _ ≤ ρ * (s ^ n)⁻¹ * (ρ / s ^ ℓ) := mul_le_mul_of_nonneg_left hB hA
    _ = ρ * (s ^ (n + ℓ))⁻¹ * ρ := by rw [pow_add]; field_simp

/- **The even-split flow is small deep down.** In a locally `(ℓ, ℘)`-dense tree, with
`ρ = 2^ℓ - ℘ ≥ 1`, `1 ≤ s` and `s^ℓ ≤ ρ`, the even-split flow into a subtree at depth `k` is at
most `ρ s^{-k}`. The invariant: the current `ℓ`-level ancestor's mass `m` is at most
`ρ s^{-(k + r)}` (`k + r` the depth of the next `ℓ`-level), spread over `N ≥ ρ` descendants
there, of which the current vertex has `cnt t r ≤ N`. -/
theorem flowR_FBnd {ℓ ℘ : ℕ} (hℓ : 1 ≤ ℓ) {ρ s : ℝ} (hρ : ρ = ((2 ^ ℓ - ℘ : ℕ) : ℝ))
    (hρ1 : 1 ≤ ρ) (hs : 1 ≤ s) (hsρ : s ^ ℓ ≤ ρ) (t : RTreeU X) (hnd : t.labels.Nodup) :
    ∀ (k : ℕ) (m : ℝ) (N r : ℕ), 1 ≤ r → r ≤ ℓ → DenseOff ℓ ℘ r t → 0 ≤ m → ρ ≤ N →
      cnt t r ≤ N → m ≤ ρ * (s ^ (k + r))⁻¹ →
      FBnd (fun k => ρ * (s ^ k)⁻¹) (flowR ℓ m N r t) k t := by
  have hs0 : 0 < s := by linarith
  induction t with
  | leaf x => intro _ _ _ _ _ _ _ _ _ _ _; trivial
  | unary w c ih =>
    rw [labels_unary] at hnd
    intro k m N r hr1 hrℓ hD hm hN hcnt hmB
    obtain ⟨-, hDc⟩ := hD
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by linarith) hN
    simp only [FBnd, flowR]
    by_cases h1 : r = 1
    · subst h1
      simp only [ite_true, nextR, ite_true] at hDc ⊢
      have hcl := cnt_pos c ℓ
      rw [flowSumU_flowR ℓ hℓ _ _ hℓ c hnd]
      have hflow : m / N * cnt c ℓ / cnt c ℓ = m / N := by field_simp
      rw [hflow]
      have hmN : m / N ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ := by
        rw [div_le_iff₀ hNpos]
        calc m ≤ ρ * (s ^ (k + 1))⁻¹ := hmB
          _ ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ * ρ := rho_step_bound (by linarith) hs0 hsρ (k + 1)
          _ ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ * N :=
              mul_le_mul_of_nonneg_left hN (by have := hs0; positivity)
      refine ⟨⟨div_nonneg hm hNpos.le,
        hmN.trans (rho_inv_pow_anti (by linarith) hs (by omega))⟩, ?_⟩
      · have hD' : DenseOff ℓ ℘ ℓ c := hDc
        refine ih hnd (k + 1) (m / N) (cnt c ℓ) ℓ hℓ le_rfl hD' (div_nonneg hm hNpos.le) ?_ le_rfl
          hmN
        -- density at the new `ℓ`-level
        cases c with
        | leaf y => simp only [cnt]; rw [hρ]; push_cast; exact_mod_cast Nat.sub_le _ _
        | unary w' c' => rw [hρ]; exact_mod_cast hD'.1 rfl
        | node a' l' b' r' => rw [hρ]; exact_mod_cast hD'.1 rfl
    · simp only [h1, ite_false, nextR] at hDc ⊢
      have hc := cnt_child_le_unary w c hr1
      rw [flowSumU_flowR ℓ hℓ _ _ (by omega) c hnd]
      have hrr : k + 1 + (r - 1) = k + r := by omega
      refine ⟨⟨div_nonneg (mul_nonneg hm (Nat.cast_nonneg _)) hNpos.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hNpos]
        calc m * cnt c (r - 1) ≤ m * N := by gcongr; exact_mod_cast hc.trans hcnt
          _ ≤ ρ * (s ^ (k + 1))⁻¹ * N := by
              gcongr
              exact hmB.trans (rho_inv_pow_anti (by linarith) hs (by omega))
      · refine ih hnd (k + 1) m N (r - 1) (by omega) (by omega) hDc hm hN (hc.trans hcnt) ?_
        rwa [hrr]
  | node a l b r' ihl ihr =>
    have hnd' := hnd
    rw [labels_node, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    intro k m N r hr1 hrℓ hD hm hN hcnt hmB
    obtain ⟨-, hDl, hDr⟩ := hD
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by linarith) hN
    have hzl : ∀ (m' : ℝ) (N' r'' : ℕ), ∀ x ∈ l.labels, flowR ℓ m' N' r'' r' x = 0 :=
      fun m' N' r'' x hx => flowR_eq_zero_of_notMem ℓ _ _ _ r' (fun h => hdisj _ hx _ h rfl)
    have hzr : ∀ (m' : ℝ) (N' r'' : ℕ), ∀ x ∈ r'.labels, flowR ℓ m' N' r'' l x = 0 :=
      fun m' N' r'' x hx => flowR_eq_zero_of_notMem ℓ _ _ _ l (fun h => hdisj _ h _ hx rfl)
    simp only [FBnd, flowR]
    by_cases h1 : r = 1
    · subst h1
      simp only [ite_true, nextR] at hDl hDr ⊢
      have hmN : m / N ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ := by
        rw [div_le_iff₀ hNpos]
        calc m ≤ ρ * (s ^ (k + 1))⁻¹ := hmB
          _ ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ * ρ := rho_step_bound (by linarith) hs0 hsρ (k + 1)
          _ ≤ ρ * (s ^ (k + 1 + ℓ))⁻¹ * N :=
              mul_le_mul_of_nonneg_left hN (by have := hs0; positivity)
      have hmN' : m / N ≤ ρ * (s ^ (k + 1))⁻¹ :=
        hmN.trans (rho_inv_pow_anti (by linarith) hs (by omega))
      have hdens : ∀ c : RTreeU X, DenseOff ℓ ℘ ℓ c → ρ ≤ (cnt c ℓ : ℝ) := by
        intro c hD'
        cases c with
        | leaf y => simp only [cnt]; rw [hρ]; push_cast; exact_mod_cast Nat.sub_le _ _
        | unary w' c' => rw [hρ]; exact_mod_cast hD'.1 rfl
        | node a' l' b' r'' => rw [hρ]; exact_mod_cast hD'.1 rfl
      have fl : flowSumU l (fun y => flowR ℓ (m / N) (cnt l ℓ) ℓ l y +
          flowR ℓ (m / N) (cnt r' ℓ) ℓ r' y) = m / N := by
        rw [flowSumU_congr (Φ := flowR ℓ (m / N) (cnt l ℓ) ℓ l)
          (fun x hx => by rw [hzl _ _ _ x hx, add_zero]), flowSumU_flowR ℓ hℓ _ _ hℓ l hndl]
        have := cnt_pos l ℓ; field_simp
      have fr : flowSumU r' (fun y => flowR ℓ (m / N) (cnt l ℓ) ℓ l y +
          flowR ℓ (m / N) (cnt r' ℓ) ℓ r' y) = m / N := by
        rw [flowSumU_congr (Φ := flowR ℓ (m / N) (cnt r' ℓ) ℓ r')
          (fun x hx => by rw [hzr _ _ _ x hx, zero_add]), flowSumU_flowR ℓ hℓ _ _ hℓ r' hndr]
        have := cnt_pos r' ℓ; field_simp
      rw [fl, fr]
      refine ⟨⟨div_nonneg hm hNpos.le, hmN'⟩, ⟨div_nonneg hm hNpos.le, hmN'⟩, ?_, ?_⟩
      · exact FBnd_congr (fun x hx => by rw [hzl _ _ _ x hx, add_zero])
          (ihl hndl (k + 1) (m / N) (cnt l ℓ) ℓ hℓ le_rfl hDl (div_nonneg hm hNpos.le)
            (hdens l hDl) le_rfl hmN)
      · exact FBnd_congr (fun x hx => by rw [hzr _ _ _ x hx, zero_add])
          (ihr hndr (k + 1) (m / N) (cnt r' ℓ) ℓ hℓ le_rfl hDr (div_nonneg hm hNpos.le)
            (hdens r' hDr) le_rfl hmN)
    · simp only [h1, ite_false, nextR] at hDl hDr ⊢
      have hcl := cnt_child_le_node_left a l b r' hr1
      have hcr := cnt_child_le_node_right a l b r' hr1
      have hrr : k + 1 + (r - 1) = k + r := by omega
      have fl : flowSumU l (fun y => flowR ℓ m N (r - 1) l y + flowR ℓ m N (r - 1) r' y) =
          m * cnt l (r - 1) / N := by
        rw [flowSumU_congr (Φ := flowR ℓ m N (r - 1) l)
          (fun x hx => by rw [hzl _ _ _ x hx, add_zero]),
          flowSumU_flowR ℓ hℓ _ _ (by omega) l hndl]
      have fr : flowSumU r' (fun y => flowR ℓ m N (r - 1) l y + flowR ℓ m N (r - 1) r' y) =
          m * cnt r' (r - 1) / N := by
        rw [flowSumU_congr (Φ := flowR ℓ m N (r - 1) r')
          (fun x hx => by rw [hzr _ _ _ x hx, zero_add]),
          flowSumU_flowR ℓ hℓ _ _ (by omega) r' hndr]
      have hbound : ∀ c : ℕ, c ≤ N → m * c / N ≤ ρ * (s ^ (k + 1))⁻¹ := by
        intro c hc
        rw [div_le_iff₀ hNpos]
        calc m * c ≤ m * N := by gcongr
          _ ≤ ρ * (s ^ (k + 1))⁻¹ * N := by
              gcongr
              exact hmB.trans (rho_inv_pow_anti (by linarith) hs (by omega))
      rw [fl, fr]
      refine ⟨⟨by positivity, hbound _ (hcl.trans hcnt)⟩,
        ⟨by positivity, hbound _ (hcr.trans hcnt)⟩, ?_, ?_⟩
      · exact FBnd_congr (fun x hx => by rw [hzl _ _ _ x hx, add_zero])
          (ihl hndl (k + 1) m N (r - 1) (by omega) (by omega) hDl hm hN (hcl.trans hcnt)
            (by rwa [hrr]))
      · exact FBnd_congr (fun x hx => by rw [hzr _ _ _ x hx, zero_add])
          (ihr hndr (k + 1) m N (r - 1) (by omega) (by omega) hDr hm hN (hcr.trans hcnt)
            (by rwa [hrr]))

/-! ### The second-moment bound -/

/- `∑_e e^{2 d(e⁺)} Ψ(e)²` over the edges `e`, `d(e⁺)` the distance of the lower endpoint to
the root and `Ψ(e)` the flow through `e`. -/
noncomputable def Qb (Ψ : X → ℝ) : RTreeU X → ℝ
  | .leaf _ => 0
  | .unary w s => Real.exp (2 * w) * (flowSumU s Ψ ^ 2 + Qb Ψ s)
  | .node a l b r =>
      Real.exp (2 * a) * (flowSumU l Ψ ^ 2 + Qb Ψ l) +
        Real.exp (2 * b) * (flowSumU r Ψ ^ 2 + Qb Ψ r)

omit [DecidableEq X] in
theorem Qb_nonneg (Ψ : X → ℝ) (t : RTreeU X) : 0 ≤ Qb Ψ t := by
  induction t with
  | leaf _ => simp [Qb]
  | unary w s ih => simp only [Qb]; positivity
  | node a l b r ihl ihr => simp only [Qb]; positivity

omit [DecidableEq X] in
/- `Q(t, Ψ) ≤ (∑ Ψ)² + ∑_e e^{2 d(e⁺)} Ψ(e)²`. -/
theorem QrecU_le (Ψ : X → ℝ) (t : RTreeU X) : QrecU Ψ t ≤ flowSumU t Ψ ^ 2 + Qb Ψ t := by
  induction t with
  | leaf x => simp [QrecU, Qb, flowSumU, RTreeU.leaves]
  | unary w s ih =>
    simp only [QrecU, Qb, flowSumU_unary]
    have := mul_le_mul_of_nonneg_left ih (Real.exp_pos (2 * w)).le
    nlinarith [sq_nonneg (flowSumU s Ψ)]
  | node a l b r ihl ihr =>
    simp only [QrecU, Qb, flowSumU_node]
    have h1 := mul_le_mul_of_nonneg_left ihl (Real.exp_pos (2 * a)).le
    have h2 := mul_le_mul_of_nonneg_left ihr (Real.exp_pos (2 * b)).le
    nlinarith [sq_nonneg (flowSumU l Ψ), sq_nonneg (flowSumU r Ψ)]

omit [DecidableEq X] in
/- **The flow-weighted sum is geometric.** With branch lengths at most `g`, flows bounded by
`ρ s^{-k}` at depth `k` and `q = e^{2g}/s < 1`, the edges below a subtree at depth `k₀`
contribute `e^{2gk₀} ∑ ≤ (∑ Ψ) ρ q^{k₀+1}/(1 - q)`. -/
theorem Qb_le {g ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (hq : Real.exp (2 * g) / s < 1)
    (Ψ : X → ℝ) (t : RTreeU X) (ht : ∀ w ∈ t.lengths, w ≤ g) :
    ∀ k₀ : ℕ, FBnd (fun k => ρ * (s ^ k)⁻¹) Ψ k₀ t → 0 ≤ flowSumU t Ψ →
      Real.exp (2 * g * k₀) * Qb Ψ t ≤
        flowSumU t Ψ * (ρ * (Real.exp (2 * g) / s) ^ (k₀ + 1) / (1 - Real.exp (2 * g) / s)) := by
  set q := Real.exp (2 * g) / s with hqdef
  have hq0 : 0 < q := by positivity
  have h1q : 0 < 1 - q := by linarith
  -- the bound on the root edge of a child subtree
  have edge : ∀ (k₀ : ℕ) (a F : ℝ), a ≤ g → 0 ≤ F → F ≤ ρ * (s ^ (k₀ + 1))⁻¹ →
      Real.exp (2 * g * k₀) * Real.exp (2 * a) * F ^ 2 ≤ F * (ρ * q ^ (k₀ + 1)) := by
    intro k₀ a F ha hF0 hF
    have he : Real.exp (2 * g * k₀) * Real.exp (2 * a) ≤ Real.exp (2 * g) ^ (k₀ + 1) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
    have hq' : Real.exp (2 * g) ^ (k₀ + 1) * (ρ * (s ^ (k₀ + 1))⁻¹) = ρ * q ^ (k₀ + 1) := by
      rw [hqdef, div_pow]; field_simp
    calc Real.exp (2 * g * k₀) * Real.exp (2 * a) * F ^ 2
        ≤ Real.exp (2 * g) ^ (k₀ + 1) * F ^ 2 := by gcongr
      _ = F * (Real.exp (2 * g) ^ (k₀ + 1) * F) := by ring
      _ ≤ F * (Real.exp (2 * g) ^ (k₀ + 1) * (ρ * (s ^ (k₀ + 1))⁻¹)) := by gcongr
      _ = F * (ρ * q ^ (k₀ + 1)) := by rw [hq']
  have scale : ∀ (k₀ : ℕ) (a : ℝ), a ≤ g →
      Real.exp (2 * g * k₀) * Real.exp (2 * a) ≤ Real.exp (2 * g * ((k₀ + 1 : ℕ) : ℝ)) := by
    intro k₀ a ha
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast; nlinarith
  have geom : ∀ (k₀ : ℕ) (F : ℝ), 0 ≤ F →
      F * (ρ * q ^ (k₀ + 1)) + F * (ρ * q ^ (k₀ + 1 + 1) / (1 - q)) =
        F * (ρ * q ^ (k₀ + 1) / (1 - q)) := by
    intro k₀ F _
    field_simp
    ring
  induction t with
  | leaf x =>
    intro k₀ _ hF
    simp only [Qb, mul_zero]
    have : 0 ≤ ρ * q ^ (k₀ + 1) / (1 - q) := by positivity
    positivity
  | unary w c ih =>
    simp only [RTreeU.lengths, List.mem_cons] at ht
    have hw : w ≤ g := ht w (Or.inl rfl)
    have htc : ∀ v ∈ c.lengths, v ≤ g := fun v hv => ht v (Or.inr hv)
    intro k₀ hFB _
    obtain ⟨⟨hF0, hFM⟩, hFc⟩ := hFB
    rw [flowSumU_unary]
    simp only [Qb]
    have e1 := edge k₀ w (flowSumU c Ψ) hw hF0 hFM
    have e2 : Real.exp (2 * g * k₀) * Real.exp (2 * w) * Qb Ψ c ≤
        Real.exp (2 * g * ((k₀ + 1 : ℕ) : ℝ)) * Qb Ψ c :=
      mul_le_mul_of_nonneg_right (scale k₀ w hw) (Qb_nonneg Ψ c)
    have e3 := ih htc (k₀ + 1) hFc hF0
    have := geom k₀ (flowSumU c Ψ) hF0
    nlinarith
  | node a l b r ihl ihr =>
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at ht
    have ha : a ≤ g := ht a (Or.inl rfl)
    have hb : b ≤ g := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ v ∈ l.lengths, v ≤ g := fun v hv => ht v (Or.inr (Or.inr (Or.inl hv)))
    have htr : ∀ v ∈ r.lengths, v ≤ g := fun v hv => ht v (Or.inr (Or.inr (Or.inr hv)))
    intro k₀ hFB _
    obtain ⟨⟨hFl0, hFlM⟩, ⟨hFr0, hFrM⟩, hFBl, hFBr⟩ := hFB
    rw [flowSumU_node]
    simp only [Qb]
    have e1 := edge k₀ a (flowSumU l Ψ) ha hFl0 hFlM
    have e1' := edge k₀ b (flowSumU r Ψ) hb hFr0 hFrM
    have e2 : Real.exp (2 * g * k₀) * Real.exp (2 * a) * Qb Ψ l ≤
        Real.exp (2 * g * ((k₀ + 1 : ℕ) : ℝ)) * Qb Ψ l :=
      mul_le_mul_of_nonneg_right (scale k₀ a ha) (Qb_nonneg Ψ l)
    have e2' : Real.exp (2 * g * k₀) * Real.exp (2 * b) * Qb Ψ r ≤
        Real.exp (2 * g * ((k₀ + 1 : ℕ) : ℝ)) * Qb Ψ r :=
      mul_le_mul_of_nonneg_right (scale k₀ b hb) (Qb_nonneg Ψ r)
    have e3 := ihl htl (k₀ + 1) hFBl hFl0
    have e3' := ihr htr (k₀ + 1) hFBr hFr0
    have g1 := geom k₀ (flowSumU l Ψ) hFl0
    have g2 := geom k₀ (flowSumU r Ψ) hFr0
    nlinarith

omit [DecidableEq X] in
/- **A unit flow with bounded second moment on locally dense trees** (the core of Roch–Sly,
Claim 3.1, with local density; the bound is derived here). Let `1 ≤ ℓ`, `℘ < 2^ℓ`,
`ρ = 2^ℓ - ℘`, `1 ≤ s` with `e^{2g} < s` and `s^ℓ ≤ ρ`, and `q = e^{2g}/s`. Every locally
`(ℓ, ℘)`-dense rooted tree with distinct labels and branch lengths in `[0, g]` carries a unit
flow `Ψ` with `Q(t, Ψ) ≤ 1 + ρ q / (1 - q)`. -/
theorem exists_unitFlow_QrecU_le {ℓ ℘ : ℕ} (hℓ : 1 ≤ ℓ) (h℘ : ℘ < 2 ^ ℓ) {g s : ℝ}
    (hs : 1 ≤ s) (hgs : Real.exp (2 * g) < s) (hsρ : s ^ ℓ ≤ ((2 ^ ℓ - ℘ : ℕ) : ℝ))
    (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w ∧ w ≤ g) (hnd : t.labels.Nodup)
    (hD : LocDense ℓ ℘ t) :
    ∃ Ψ : X → ℝ, flowSumU t Ψ = 1 ∧ QrecU Ψ t ≤ 1 + ((2 ^ ℓ - ℘ : ℕ) : ℝ) *
      (Real.exp (2 * g) / s) / (1 - Real.exp (2 * g) / s) := by
  classical
  set ρ : ℝ := ((2 ^ ℓ - ℘ : ℕ) : ℝ) with hρdef
  have hρ1 : 1 ≤ ρ := by rw [hρdef]; exact_mod_cast (by omega : 1 ≤ 2 ^ ℓ - ℘)
  have hs0 : 0 < s := by linarith
  have hq : Real.exp (2 * g) / s < 1 := (div_lt_one hs0).mpr hgs
  set Ψ := flowR ℓ 1 (cnt t ℓ) ℓ t
  have hF : flowSumU t Ψ = 1 := by
    rw [flowSumU_flowR ℓ hℓ _ _ hℓ t hnd]
    have := cnt_pos t ℓ
    field_simp
  have hroot : ρ ≤ (cnt t ℓ : ℝ) := by
    cases t with
    | leaf y => simp only [cnt]; rw [hρdef]; push_cast; exact_mod_cast Nat.sub_le _ _
    | unary w c => rw [hρdef]; exact_mod_cast hD.1 rfl
    | node a l b r => rw [hρdef]; exact_mod_cast hD.1 rfl
  have hm : (1 : ℝ) ≤ ρ * (s ^ (0 + ℓ))⁻¹ := by
    rw [zero_add, ← div_eq_mul_inv, one_le_div (pow_pos hs0 ℓ)]; exact hsρ
  have hFB := flowR_FBnd hℓ hρdef hρ1 hs hsρ t hnd 0 1 (cnt t ℓ) ℓ hℓ le_rfl hD zero_le_one hroot
    le_rfl hm
  have hQb := Qb_le (by linarith) hs0 hq Ψ t (fun w hw => (ht w hw).2) 0 hFB (by rw [hF]; norm_num)
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, zero_add, pow_one, hF] at hQb
  have hQ := QrecU_le Ψ t
  rw [hF] at hQ
  refine ⟨Ψ, hF, ?_⟩
  linarith

/- Below the Kesten–Stigum threshold, the parameters of `exists_unitFlow_QrecU_le` exist for every
`℘`: if `0 ≤ g` and `e^{2g} < 2`, there are `s` with `1 ≤ s`, `e^{2g} < s`, and arbitrarily large
`ℓ` with `℘ < 2^ℓ` and `s^ℓ ≤ 2^ℓ - ℘`. -/
theorem exists_dense_params {g : ℝ} (hg0 : 0 ≤ g) (hg : Real.exp (2 * g) < 2) (℘ ℓ₀ : ℕ) :
    ∃ s : ℝ, 1 ≤ s ∧ Real.exp (2 * g) < s ∧ ∃ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧ ℘ < 2 ^ ℓ ∧
      s ^ ℓ ≤ ((2 ^ ℓ - ℘ : ℕ) : ℝ) := by
  set s := (Real.exp (2 * g) + 2) / 2
  have he1 : 1 ≤ Real.exp (2 * g) := Real.one_le_exp (by linarith)
  refine ⟨s, by simp only [s]; linarith, by simp only [s]; linarith, ?_⟩
  have hs2 : s / 2 < 1 := by simp only [s]; linarith
  have hs0 : 0 ≤ s / 2 := by simp only [s]; positivity
  -- `(s/2)^ℓ → 0` and `2^ℓ → ∞`
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hs2
  obtain ⟨L₂, hL₂⟩ := pow_unbounded_of_one_lt (2 * (℘ : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨ℓ₀ + L₁ + L₂ + 1, by omega, by omega, ?_, ?_⟩
  · have h1 : (2 * (℘ : ℝ)) < 2 ^ (ℓ₀ + L₁ + L₂ + 1) := hL₂.trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have : (℘ : ℝ) < 2 ^ (ℓ₀ + L₁ + L₂ + 1) := by linarith [Nat.cast_nonneg (α := ℝ) ℘]
    exact_mod_cast this
  · set ℓ := ℓ₀ + L₁ + L₂ + 1
    have h1 : (2 * (℘ : ℝ)) < 2 ^ ℓ := hL₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (s / 2) ^ ℓ ≤ 1 / 2 := by
      calc (s / 2) ^ ℓ ≤ (s / 2) ^ L₁ := pow_le_pow_of_le_one hs0 hs2.le (by omega)
        _ ≤ 1 / 2 := hL₁.le
    have h℘ : ℘ ≤ 2 ^ ℓ := by
      have : (℘ : ℝ) ≤ 2 ^ ℓ := by linarith [Nat.cast_nonneg (α := ℝ) ℘]
      exact_mod_cast this
    rw [Nat.cast_sub h℘]
    push_cast
    have : (s / 2) ^ ℓ * 2 ^ ℓ = s ^ ℓ := by
      rw [← mul_pow, div_mul_cancel₀ s two_ne_zero]
    rw [← this]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ℓ]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
