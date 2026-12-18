/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Observable

/-!
# Critical bridge bounds from the boundary identity

From the boundary identity: the critical bridge mass of every strip is at most one, and the
self-avoiding-walk generating function diverges at the critical activity (Duminil-Copin and
Smirnov, Section 3: either some side term stays positive as the parallelogram widens, or a
bound `A_{T+1} - A_T ≤ K B_{T+1}^2` forces `B_T ≥ c / T`).

The paper has `K = x_c`. In the vertex-counting convention used here, cutting a walk at a
vertex of the top row counts that vertex twice, so `K = x_c⁻¹`; the argument only needs some
positive constant.

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

/-! ### Constants -/

private theorem criticalActivity_pos : 0 < criticalActivity := by
  unfold criticalActivity
  have : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

private theorem cos_three_pi_div_eight_pos : 0 < Real.cos (3 * Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem cos_pi_div_four_pos : 0 < Real.cos (Real.pi / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### Parallelogram sums as finite sums -/

/-- Walks ending at a bottom vertex other than the origin. -/
private def botP (l : List HoneycombVertex) : Prop :=
  ∃ i : ℤ, i ≠ 0 ∧ l.getLast? = some ⟨i, 0, false⟩

/-- Walks ending at a top vertex of the strip of height `T`. -/
private def topP (T : ℕ) (l : List HoneycombVertex) : Prop :=
  ∃ i : ℤ, l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩

/-- Walks ending at a left-side vertex. -/
private def leftP (L : ℕ) (l : List HoneycombVertex) : Prop :=
  ∃ j : ℤ, l.getLast? = some ⟨-(L : ℤ), j, false⟩

/-- Walks ending at a right-side vertex. -/
private def rightP (L : ℕ) (l : List HoneycombVertex) : Prop :=
  ∃ j : ℤ, l.getLast? = some ⟨(L : ℤ), j, true⟩

open Classical in
/-- The walks in the parallelogram with property `P`, as a finset. -/
private noncomputable def paraFinset (T L : ℕ) (P : List HoneycombVertex → Prop) :
    Finset (List HoneycombVertex) :=
  (finite_paraWalk T L).toFinset.filter P

private theorem mem_paraFinset {T L : ℕ} {P : List HoneycombVertex → Prop}
    {l : List HoneycombVertex} : l ∈ paraFinset T L P ↔ ParaWalk T L l ∧ P l := by
  classical
  simp [paraFinset]

private theorem paraSum_eq (T L : ℕ) (P : List HoneycombVertex → Prop) :
    paraSum T L P = ∑ l ∈ paraFinset T L P, criticalActivity ^ l.length := by
  rw [paraSum, ← Finset.tsum_subtype]
  exact (Equiv.subtypeEquivRight fun l => mem_paraFinset.symm).tsum_eq
    (fun l : {l // l ∈ paraFinset T L P} => criticalActivity ^ l.1.length)

private theorem paraA_eq (T L : ℕ) :
    paraA T L = ∑ l ∈ paraFinset T L botP, criticalActivity ^ l.length :=
  paraSum_eq _ _ _

private theorem paraB_eq (T L : ℕ) :
    paraB T L = ∑ l ∈ paraFinset T L (topP T), criticalActivity ^ l.length :=
  paraSum_eq _ _ _

private theorem paraEL_eq (T L : ℕ) :
    paraEL T L = ∑ l ∈ paraFinset T L (leftP L), criticalActivity ^ l.length :=
  paraSum_eq _ _ _

private theorem paraER_eq (T L : ℕ) :
    paraER T L = ∑ l ∈ paraFinset T L (rightP L), criticalActivity ^ l.length :=
  paraSum_eq _ _ _

private theorem paraSum_nonneg (T L : ℕ) (P : List HoneycombVertex → Prop) :
    0 ≤ paraSum T L P := by
  rw [paraSum_eq]
  exact Finset.sum_nonneg fun _ _ => pow_nonneg criticalActivity_pos.le _

private theorem paraA_nonneg (T L : ℕ) : 0 ≤ paraA T L := paraSum_nonneg _ _ _

private theorem paraB_nonneg (T L : ℕ) : 0 ≤ paraB T L := paraSum_nonneg _ _ _

private theorem paraEL_nonneg (T L : ℕ) : 0 ≤ paraEL T L := paraSum_nonneg _ _ _

private theorem paraER_nonneg (T L : ℕ) : 0 ≤ paraER T L := paraSum_nonneg _ _ _

private theorem paraFinset_mono {T T' L L' : ℕ} (hT : T ≤ T') (hL : L ≤ L')
    (P : List HoneycombVertex → Prop) : paraFinset T L P ⊆ paraFinset T' L' P := by
  intro l hl
  rw [mem_paraFinset] at hl ⊢
  obtain ⟨⟨hs, hh, hin⟩, hp⟩ := hl
  refine ⟨⟨hs, hh, fun v hv => ?_⟩, hp⟩
  obtain ⟨h1, h2, h3, h4⟩ := hin v hv
  exact ⟨h1, by omega, by omega, by omega⟩

private theorem paraA_mono_L (T : ℕ) {L L' : ℕ} (hL : L ≤ L') : paraA T L ≤ paraA T L' := by
  rw [paraA_eq, paraA_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (paraFinset_mono le_rfl hL _)
    fun _ _ _ => pow_nonneg criticalActivity_pos.le _

private theorem paraB_mono_L (T : ℕ) {L L' : ℕ} (hL : L ≤ L') : paraB T L ≤ paraB T L' := by
  rw [paraB_eq, paraB_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (paraFinset_mono le_rfl hL _)
    fun _ _ _ => pow_nonneg criticalActivity_pos.le _

/-- Dropping the two side terms of the boundary identity: for every height `T ≥ 1` and every
width `L`, $\cos(3\pi/8) A_{T,L} + B_{T,L} \le 1$. -/
private theorem cos_mul_paraA_add_paraB_le_one {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    Real.cos (3 * Real.pi / 8) * paraA T L + paraB T L ≤ 1 := by
  have hid := boundary_identity hT L
  nlinarith [mul_nonneg cos_pi_div_eight_pos.le (paraEL_nonneg T L),
    mul_nonneg cos_pi_div_four_pos.le (paraER_nonneg T L)]

private theorem paraB_le_one {T : ℕ} (hT : 1 ≤ T) (L : ℕ) : paraB T L ≤ 1 := by
  linarith [cos_mul_paraA_add_paraB_le_one hT L,
    mul_nonneg cos_three_pi_div_eight_pos.le (paraA_nonneg T L)]

private theorem paraA_le {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    paraA T L ≤ 1 / Real.cos (3 * Real.pi / 8) := by
  rw [le_div_iff₀ cos_three_pi_div_eight_pos]
  linarith [cos_mul_paraA_add_paraB_le_one hT L, paraB_nonneg T L]

/-! ### The strip bridge bound -/

private theorem BridgePath.ext' {h : ℕ} {p q : BridgePath h} (hpq : p.vertices = q.vertices) :
    p = q := by
  cases p; cases q; cases hpq; rfl

/-- **Critical bridge mass is at most one.** For every height $h \ge 1$, the critical weights
of the bridges of height $h$ are summable, and their total `stripMass h` is at most $1$.
Derived here from `boundary_identity`. -/
theorem bridge_bound {h : ℕ} (hh : 1 ≤ h) : Summable (weight (h := h)) ∧ stripMass h ≤ 1 := by
  classical
  have hnn : 0 ≤ weight (h := h) := fun p => pow_nonneg criticalActivity_pos.le _
  have hsum : ∀ s : Finset (BridgePath h), ∑ p ∈ s, weight p ≤ 1 := by
    intro s
    set L : ℕ := s.sup fun p => (p.vertices.map fun v => v.x.natAbs).sum
    have hL : ∀ p ∈ s, ∀ v ∈ p.vertices, v.x.natAbs ≤ L := by
      intro p hp v hv
      have h1 : v.x.natAbs ≤ (p.vertices.map fun v => v.x.natAbs).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hv)
      exact h1.trans (Finset.le_sup (f := fun p => (p.vertices.map fun v => v.x.natAbs).sum) hp)
    have hinj : Set.InjOn (fun p : BridgePath h => p.vertices) ↑s :=
      fun p _ q _ hpq => BridgePath.ext' hpq
    have himg : s.image (fun p => p.vertices) ⊆ paraFinset h L (topP h) := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
      rw [mem_paraFinset]
      refine ⟨⟨⟨p.distinct, p.connected⟩, p.source, fun v hv => ?_⟩, p.terminal⟩
      obtain ⟨h1, h2⟩ := p.inStrip v hv
      have h3 := hL p hp v hv
      exact ⟨h1, h2, by omega, by omega⟩
    calc ∑ p ∈ s, weight p = ∑ l ∈ s.image (fun p => p.vertices), criticalActivity ^ l.length := by
          rw [Finset.sum_image hinj]; rfl
      _ ≤ ∑ l ∈ paraFinset h L (topP h), criticalActivity ^ l.length :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            fun _ _ _ => pow_nonneg criticalActivity_pos.le _
      _ = paraB h L := (paraB_eq h L).symm
      _ ≤ 1 := paraB_le_one hh L
  exact ⟨summable_of_sum_le hnn hsum, Real.tsum_le_of_sum_le hnn hsum⟩

/-! ### Finite families of walks against the generating function -/

private theorem sum_le_of_summable
    (hs : Summable fun n ↦ (sawCount n : ℝ) * criticalActivity ^ n)
    (F : Finset (List HoneycombVertex))
    (hF : ∀ l ∈ F, l.head? = some origin ∧ IsSAWList l) :
    ∑ l ∈ F, criticalActivity ^ l.length ≤
      criticalActivity * ∑' n, (sawCount n : ℝ) * criticalActivity ^ n := by
  classical
  have hx := criticalActivity_pos
  have hpos : ∀ l ∈ F, 0 < l.length := by
    intro l hl
    obtain ⟨hh, -⟩ := hF l hl
    cases l with
    | nil => simp at hh
    | cons a t => simp
  set M := F.sup List.length
  have hmaps : ∀ l ∈ F, l.length - 1 ∈ Finset.range M := by
    intro l hl
    have h1 : l.length ≤ M := Finset.le_sup (f := List.length) hl
    have h2 := hpos l hl
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ n ∈ Finset.range M, ∑ l ∈ F with l.length - 1 = n, criticalActivity ^ l.length
      ≤ ∑ n ∈ Finset.range M, (sawCount n : ℝ) * criticalActivity ^ (n + 1) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hc : ∀ l ∈ F.filter (fun l => l.length - 1 = n),
            criticalActivity ^ l.length = criticalActivity ^ (n + 1) := by
          intro l hl
          rw [Finset.mem_filter] at hl
          have h2 := hpos l hl.1
          congr 1
          omega
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
        have hmem : ∀ l ∈ F.filter (fun l => l.length - 1 = n),
            l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l := by
          intro l hl
          rw [Finset.mem_filter] at hl
          have h2 := hpos l hl.1
          exact ⟨by omega, (hF l hl.1).1, (hF l hl.1).2⟩
        have hcard : (F.filter (fun l => l.length - 1 = n)).card ≤ sawCount n := by
          have := finite_SAW n
          rw [← Nat.card_eq_finsetCard]
          unfold sawCount
          let f : (F.filter (fun l => l.length - 1 = n)) → SAW n := fun l =>
            (⟨l.1, hmem l.1 l.2⟩ : {l : List HoneycombVertex //
              l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l})
          refine Nat.card_le_card_of_injective f fun a b hab => Subtype.ext ?_
          exact congrArg (fun s : {l : List HoneycombVertex //
            l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l} => s.1) hab
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = criticalActivity * ∑ n ∈ Finset.range M, (sawCount n : ℝ) * criticalActivity ^ n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ criticalActivity * ∑' n, (sawCount n : ℝ) * criticalActivity ^ n := by
        gcongr
        exact hs.sum_le_tsum _ fun n _ => by positivity

private theorem sum_sum_le_of_summable
    (hs : Summable fun n ↦ (sawCount n : ℝ) * criticalActivity ^ n)
    (I : Finset ℕ) (G : ℕ → Finset (List HoneycombVertex))
    (hG : ∀ i ∈ I, ∀ l ∈ G i, l.head? = some origin ∧ IsSAWList l)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G i) (G j)) :
    ∑ i ∈ I, ∑ l ∈ G i, criticalActivity ^ l.length ≤
      criticalActivity * ∑' n, (sawCount n : ℝ) * criticalActivity ^ n := by
  classical
  rw [← Finset.sum_biUnion (by
    intro i hi j hj hij
    exact hdisj i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) hij)]
  refine sum_le_of_summable hs _ fun l hl => ?_
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hG i hi l hl

private theorem paraFinset_saw {T L : ℕ} {P : List HoneycombVertex → Prop}
    {l : List HoneycombVertex} (hl : l ∈ paraFinset T L P) :
    l.head? = some origin ∧ IsSAWList l := by
  rw [mem_paraFinset] at hl
  exact ⟨hl.1.2.1, hl.1.1⟩

/-! ### Cutting a walk at the top row -/

/-- Horizontal translation by `-i`. -/
private def shiftX (i : ℤ) (v : HoneycombVertex) : HoneycombVertex := ⟨v.x - i, v.y, v.side⟩

private theorem step_shiftX (i : ℤ) (v : HoneycombVertex) (d : Fin 3) :
    step (shiftX i v) d = shiftX i (step v d) := by
  rcases v with ⟨x, y, side⟩
  fin_cases d <;> cases side <;> simp [step, shiftX] <;> omega

private theorem adjacent_shiftX {i : ℤ} {v w : HoneycombVertex} (h : Adjacent v w) :
    Adjacent (shiftX i v) (shiftX i w) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d, step_shiftX i v d⟩

private theorem shiftX_injective (i : ℤ) : Function.Injective (shiftX i) := by
  intro v w h
  rcases v with ⟨x, y, s⟩
  rcases w with ⟨x', y', s'⟩
  simp only [shiftX, HoneycombVertex.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [HoneycombVertex.mk.injEq]
  exact ⟨by omega, h2, h3⟩

private theorem shiftX_neg_shiftX (i : ℤ) (v : HoneycombVertex) :
    shiftX (-i) (shiftX i v) = v := by
  rcases v with ⟨x, y, s⟩
  simp [shiftX]

private theorem step_of_side_false {v : HoneycombVertex} (h : v.side = false) (d : Fin 3) :
    (step v d).side = true ∧ ((step v d).y = v.y ∨ step v d = ⟨v.x, v.y - 1, true⟩) := by
  rcases v with ⟨x, y, s⟩
  simp only at h
  subst h
  fin_cases d <;> simp [step]

/-- A walk from the origin to the bottom row that reaches row `T ≥ 1` (and no higher) visits a
down-vertex of row `T`. -/
private theorem exists_top_true {T : ℕ} (hT : 1 ≤ T) {l : List HoneycombVertex}
    (hs : IsSAWList l) (hhead : l.head? = some origin) {e : HoneycombVertex}
    (hlast : l.getLast? = some e) (he : e.y = 0) {v : HoneycombVertex} (hv : v ∈ l)
    (hvy : v.y = T) : ∃ u ∈ l, u.y = T ∧ u.side = true := by
  cases hside : v.side
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
    obtain ⟨w, t', rfl⟩ : ∃ w t', t = w :: t' := by
      cases t with
      | nil =>
        exfalso
        have hve : v = e := by simpa using hlast
        rw [hve] at hvy
        omega
      | cons w t' => exact ⟨w, t', rfl⟩
    obtain ⟨s', u, rfl⟩ : ∃ s' u, s = s' ++ [u] := by
      rcases List.eq_nil_or_concat s with h | ⟨s', u, h⟩
      · exfalso
        subst h
        have hvo : v = origin := by simpa using hhead
        rw [hvo] at hvy
        simp [origin] at hvy
        omega
      · exact ⟨s', u, by simpa using h⟩
    have hl' : s' ++ [u] ++ v :: w :: t' = s' ++ (u :: v :: w :: t') := by simp
    rw [hl'] at hs
    obtain ⟨hnd, hch⟩ := hs
    have hch2 := (List.isChain_append.1 hch).2.1
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch2
    obtain ⟨huv, hvw, -⟩ := hch2
    have hnd2 : (u :: v :: w :: t').Nodup := hnd.sublist (List.sublist_append_right _ _)
    have huw : u ≠ w := by
      intro h
      subst h
      simp at hnd2
    obtain ⟨d1, hd1⟩ := huv.symm
    obtain ⟨d2, hd2⟩ := hvw
    obtain ⟨hs1, hy1⟩ := step_of_side_false hside d1
    obtain ⟨hs2, hy2⟩ := step_of_side_false hside d2
    rw [hd1] at hs1 hy1
    rw [hd2] at hs2 hy2
    rcases hy1 with hy1 | hy1
    · exact ⟨u, by simp, by rw [hy1, hvy], hs1⟩
    rcases hy2 with hy2 | hy2
    · exact ⟨w, by simp, by rw [hy2, hvy], hs2⟩
    exact absurd (hy1.trans hy2.symm) huw
  · exact ⟨v, hv, hvy, hside⟩

/-- A decomposition of a walk at a down-vertex of row `T`. -/
private def TopDecomp (T : ℕ) (l : List HoneycombVertex)
    (q : List HoneycombVertex × HoneycombVertex × List HoneycombVertex) : Prop :=
  l = q.1 ++ q.2.1 :: q.2.2 ∧ q.2.1.y = T ∧ q.2.1.side = true

open Classical in
/-- Cut a walk at a down-vertex of row `T`: the first piece ends there, the second piece is the
rest reversed and translated so that it starts where the first piece started. -/
private noncomputable def splitTop (T : ℕ) (l : List HoneycombVertex) :
    List HoneycombVertex × List HoneycombVertex :=
  if h : ∃ q, TopDecomp T l q then
    (h.choose.1 ++ [h.choose.2.1],
      (h.choose.2.1 :: h.choose.2.2).reverse.map
        (shiftX (((h.choose.2.1 :: h.choose.2.2).getLast?).getD origin).x))
  else ([], [])

/-- Glue the two pieces of `splitTop` back together. -/
private def joinTop (p : List HoneycombVertex × List HoneycombVertex) : List HoneycombVertex :=
  p.1.dropLast ++
    (p.2.map (shiftX (-((p.1.getLast?.getD origin).x - (p.2.getLast?.getD origin).x)))).reverse

private theorem joinTop_split (pre : List HoneycombVertex) (u : HoneycombVertex)
    (post : List HoneycombVertex) (i : ℤ) :
    joinTop (pre ++ [u], (u :: post).reverse.map (shiftX i)) = pre ++ u :: post := by
  have hk : ((pre ++ [u]).getLast?.getD origin).x -
      (((u :: post).reverse.map (shiftX i)).getLast?.getD origin).x = i := by
    simp [shiftX]
  unfold joinTop
  dsimp only
  rw [hk]
  simp only [List.dropLast_concat, List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  rw [show shiftX (-i) ∘ shiftX i = id from funext (shiftX_neg_shiftX i), List.map_id]

private theorem splitTop_spec {T : ℕ} {l : List HoneycombVertex} (h : ∃ q, TopDecomp T l q) :
    ∃ pre u post, l = pre ++ u :: post ∧ u.y = (T : ℤ) ∧ u.side = true ∧
      splitTop T l = (pre ++ [u],
        (u :: post).reverse.map (shiftX (((u :: post).getLast?).getD origin).x)) := by
  refine ⟨h.choose.1, h.choose.2.1, h.choose.2.2, h.choose_spec.1, h.choose_spec.2.1,
    h.choose_spec.2.2, ?_⟩
  unfold splitTop
  split_ifs
  rfl

private theorem split_mem {T L : ℕ} (hT : 1 ≤ T) {l : List HoneycombVertex}
    (hl : ParaWalk (T + 1) L l) {i₀ : ℤ} (hlast : l.getLast? = some ⟨i₀, 0, false⟩)
    (hnot : ¬ ∀ v ∈ l, InPara T L v) :
    (splitTop T l).1 ∈ paraFinset (T + 1) L (topP (T + 1)) ∧
      (splitTop T l).2 ∈ paraFinset (T + 1) (2 * L) (topP (T + 1)) ∧
      (splitTop T l).1.length + (splitTop T l).2.length = l.length + 1 ∧
      joinTop (splitTop T l) = l := by
  obtain ⟨hsaw, hhead, hin⟩ := hl
  push Not at hnot
  obtain ⟨v, hv, hvT⟩ := hnot
  have hvy : v.y = T := by
    obtain ⟨h1, h2, h3, h4⟩ := hin v hv
    unfold InPara at hvT
    push_cast at h2
    omega
  obtain ⟨u, hu, huy, hus⟩ := exists_top_true hT hsaw hhead hlast rfl hv hvy
  obtain ⟨s, t, hst⟩ := List.append_of_mem hu
  obtain ⟨pre, u', post, hl, hu'y, hu's, hsplit⟩ :=
    splitTop_spec (T := T) (l := l) ⟨(s, u, t), hst, huy, hus⟩
  rw [hsplit]
  -- the last vertex
  have he_mem : (⟨i₀, 0, false⟩ : HoneycombVertex) ∈ l := by
    rw [← List.dropLast_append_getLast? _ hlast]
    simp
  have hlast' : (u' :: post).getLast? = some ⟨i₀, 0, false⟩ := by
    rw [hl, List.getLast?_append] at hlast
    cases h : (u' :: post).getLast? with
    | none => simp at h
    | some z =>
      rw [h] at hlast
      simpa using hlast
  rw [hlast']
  simp only [Option.getD_some]
  obtain ⟨hnd, hch⟩ := hsaw
  rw [hl] at hnd hch hhead hin
  have e2 : pre ++ u' :: post = (pre ++ [u']) ++ post := by simp
  have hch1 : (pre ++ [u']).IsChain Adjacent := by
    rw [e2] at hch
    exact (List.isChain_append.1 hch).1
  have hch2 : (u' :: post).IsChain Adjacent := (List.isChain_append.1 hch).2.1
  have hnd1 : (pre ++ [u']).Nodup := by
    rw [e2] at hnd
    exact hnd.sublist (List.sublist_append_left _ _)
  have hnd2 : (u' :: post).Nodup := hnd.sublist (List.sublist_append_right _ _)
  have hi₀ := hin _ (hl ▸ he_mem)
  obtain ⟨-, -, hi₁, hi₂⟩ := hi₀
  dsimp only at hi₁ hi₂
  refine ⟨?_, ?_, ?_, (joinTop_split pre u' post _).trans hl.symm⟩
  · -- the first piece is a bridge in the parallelogram
    rw [mem_paraFinset]
    refine ⟨⟨⟨hnd1, hch1⟩, ?_, fun w hw => hin w ?_⟩, ⟨u'.x, ?_⟩⟩
    · rcases pre with _ | ⟨a, pre⟩ <;> simpa using hhead
    · rw [List.mem_append] at hw ⊢
      rcases hw with hw | hw
      · exact Or.inl hw
      · simp only [List.mem_singleton] at hw
        subst hw
        simp
    · rw [List.getLast?_concat]
      rcases u' with ⟨ux, uy, us⟩
      simp only at hu'y hu's
      subst hu's
      simp only [Option.some.injEq, HoneycombVertex.mk.injEq, true_and, and_true]
      push_cast
      omega
  · -- the second piece, reversed and translated, is a bridge in the wider parallelogram
    rw [mem_paraFinset]
    refine ⟨⟨⟨(List.nodup_reverse.2 hnd2).map (shiftX_injective _), ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_map]
      exact List.isChain_reverse.2 (hch2.imp fun a b h => adjacent_shiftX h.symm)
    · rw [List.head?_map, List.head?_reverse, hlast']
      simp [shiftX, origin]
    · intro w hw
      rw [List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rw [List.mem_reverse] at hw'
      obtain ⟨h1, h2, h3, h4⟩ := hin w' (List.mem_append_right _ hw')
      refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [shiftX] <;> push_cast <;> omega
    · refine ⟨u'.x - i₀, ?_⟩
      rw [List.getLast?_map, List.getLast?_reverse]
      rcases u' with ⟨ux, uy, us⟩
      simp only at hu'y hu's
      subst hu's
      simp only [List.head?_cons, Option.map_some, shiftX, Option.some.injEq,
        HoneycombVertex.mk.injEq, true_and, and_true]
      push_cast
      omega
  · simp only [hl, List.length_append, List.length_map, List.length_reverse, List.length_cons,
      List.length_nil]
    omega

private theorem paraA_succ_sub_le {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    paraA (T + 1) L - paraA T L ≤
      criticalActivity⁻¹ * (paraB (T + 1) L * paraB (T + 1) (2 * L)) := by
  classical
  have hx := criticalActivity_pos
  rw [paraA_eq, paraA_eq, paraB_eq, paraB_eq,
    ← Finset.sum_sdiff (paraFinset_mono (Nat.le_succ T) le_rfl botP), add_sub_cancel_right,
    Finset.sum_mul_sum, ← Finset.sum_product']
  set DA := paraFinset (T + 1) L botP \ paraFinset T L botP with hDA
  have props : ∀ l ∈ DA,
      (splitTop T l).1 ∈ paraFinset (T + 1) L (topP (T + 1)) ∧
      (splitTop T l).2 ∈ paraFinset (T + 1) (2 * L) (topP (T + 1)) ∧
      (splitTop T l).1.length + (splitTop T l).2.length = l.length + 1 ∧
      joinTop (splitTop T l) = l := by
    intro l hl
    rw [Finset.mem_sdiff, mem_paraFinset, mem_paraFinset] at hl
    obtain ⟨⟨hw, hpa⟩, hns⟩ := hl
    obtain ⟨i₀, -, hlast⟩ := id hpa
    exact split_mem hT hw hlast fun h => hns ⟨⟨hw.1, hw.2.1, h⟩, hpa⟩
  have hinj : Set.InjOn (splitTop T) ↑DA := by
    intro l hl l' hl' h
    rw [← (props l (Finset.mem_coe.1 hl)).2.2.2, ← (props l' (Finset.mem_coe.1 hl')).2.2.2, h]
  have himg : DA.image (splitTop T) ⊆
      paraFinset (T + 1) L (topP (T + 1)) ×ˢ paraFinset (T + 1) (2 * L) (topP (T + 1)) := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨(props l hl).1, (props l hl).2.1⟩
  calc ∑ l ∈ DA, criticalActivity ^ l.length
      = ∑ l ∈ DA, criticalActivity⁻¹ * (criticalActivity ^ (splitTop T l).1.length *
          criticalActivity ^ (splitTop T l).2.length) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← pow_add, (props l hl).2.2.1, pow_succ,
          mul_comm (criticalActivity ^ l.length) criticalActivity, ← mul_assoc,
          inv_mul_cancel₀ hx.ne', one_mul]
    _ = criticalActivity⁻¹ * ∑ p ∈ DA.image (splitTop T),
          criticalActivity ^ p.1.length * criticalActivity ^ p.2.length := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ criticalActivity⁻¹ * ∑ p ∈ paraFinset (T + 1) L (topP (T + 1)) ×ˢ
          paraFinset (T + 1) (2 * L) (topP (T + 1)),
          criticalActivity ^ p.1.length * criticalActivity ^ p.2.length :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity)
          (inv_nonneg.2 hx.le)

/-! ### Limits of the boundary terms as the parallelogram widens -/

/-- The bottom term of the strip of height `T`, as the parallelogram widens. -/
private noncomputable def supA (T : ℕ) : ℝ := ⨆ L, paraA T L

/-- The top term of the strip of height `T`, as the parallelogram widens. -/
private noncomputable def supB (T : ℕ) : ℝ := ⨆ L, paraB T L

private theorem le_supA {T : ℕ} (hT : 1 ≤ T) (L : ℕ) : paraA T L ≤ supA T :=
  le_ciSup ⟨1 / Real.cos (3 * Real.pi / 8), by rintro _ ⟨L', rfl⟩; exact paraA_le hT L'⟩ L

private theorem le_supB {T : ℕ} (hT : 1 ≤ T) (L : ℕ) : paraB T L ≤ supB T :=
  le_ciSup ⟨1, by rintro _ ⟨L', rfl⟩; exact paraB_le_one hT L'⟩ L

private theorem supB_nonneg {T : ℕ} (hT : 1 ≤ T) : 0 ≤ supB T :=
  (paraB_nonneg T 0).trans (le_supB hT 0)

private theorem supA_supB_le {T : ℕ} (hT : 1 ≤ T) :
    Real.cos (3 * Real.pi / 8) * supA T + supB T ≤ 1 := by
  have c3 := cos_three_pi_div_eight_pos
  have key : ∀ L L', Real.cos (3 * Real.pi / 8) * paraA T L + paraB T L' ≤ 1 := by
    intro L L'
    have h1 := paraA_mono_L T (le_max_left L L')
    have h2 := paraB_mono_L T (le_max_right L L')
    linarith [mul_le_mul_of_nonneg_left h1 c3.le, cos_mul_paraA_add_paraB_le_one hT (max L L')]
  have hB : ∀ L, supB T ≤ 1 - Real.cos (3 * Real.pi / 8) * paraA T L := fun L =>
    ciSup_le fun L' => by linarith [key L L']
  have hA : supA T ≤ (1 - supB T) / Real.cos (3 * Real.pi / 8) :=
    ciSup_le fun L => by
      rw [le_div_iff₀ c3]
      linarith [hB L]
  have := (le_div_iff₀ c3).1 hA
  linarith

private theorem one_le_supA_supB {T : ℕ} (hT : 1 ≤ T)
    (hE : ∀ c > 0, ∃ L, paraEL T L + paraER T L < c) :
    1 ≤ Real.cos (3 * Real.pi / 8) * supA T + supB T := by
  by_contra hlt
  push Not at hlt
  obtain ⟨L, hL⟩ := hE _ (sub_pos.2 hlt)
  have hid := boundary_identity hT L
  have h1 := mul_le_mul_of_nonneg_left (le_supA hT L) cos_three_pi_div_eight_pos.le
  have h2 := le_supB hT L
  have h3 := mul_le_of_le_one_left (paraEL_nonneg T L) (Real.cos_le_one (Real.pi / 8))
  have h4 := mul_le_of_le_one_left (paraER_nonneg T L) (Real.cos_le_one (Real.pi / 4))
  linarith

private theorem supA_succ_le {T : ℕ} (hT : 1 ≤ T) :
    supA (T + 1) ≤ supA T + criticalActivity⁻¹ * supB (T + 1) ^ 2 := by
  have hx := criticalActivity_pos
  refine ciSup_le fun L => ?_
  have h1 := paraA_succ_sub_le hT L
  have h2 := le_supA hT L
  have h3 := le_supB (by omega : 1 ≤ T + 1) L
  have h4 := le_supB (by omega : 1 ≤ T + 1) (2 * L)
  have h5 : paraB (T + 1) L * paraB (T + 1) (2 * L) ≤ supB (T + 1) ^ 2 := by
    rw [sq]
    exact mul_le_mul h3 h4 (paraB_nonneg _ _) ((paraB_nonneg _ _).trans h3)
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hx.le)
  linarith

/-- One step of the recursion `b_T ≤ b_{T+1} + K b_{T+1}^2` keeps `b_T ≥ m / T`. -/
private theorem rec_step {m K t bT b' : ℝ} (hm : 0 < m) (hK : 0 < K) (hKm : K * m ≤ 1)
    (ht : 1 ≤ t) (hb' : 0 ≤ b') (hT : m / t ≤ bT) (hrec : bT ≤ b' + K * b' ^ 2) :
    m / (t + 1) ≤ b' := by
  by_contra hlt
  push Not at hlt
  have ht0 : 0 < t := by linarith
  have h1 : b' * (t + 1) < m := by rwa [lt_div_iff₀ (by linarith)] at hlt
  have h2 : K * (b' * (t + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1.le hK.le).trans hKm
  have h3 : m ≤ bT * t := by rwa [div_le_iff₀ ht0] at hT
  have h4 : m ≤ (b' + K * b' ^ 2) * t := h3.trans (mul_le_mul_of_nonneg_right hrec ht0.le)
  have hB : m * (t + 1) ^ 2 ≤ (b' * (t + 1)) * t * ((t + 1) + K * (b' * (t + 1))) := by
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (t + 1))
    calc m * (t + 1) ^ 2 ≤ (b' + K * b' ^ 2) * t * (t + 1) ^ 2 := this
      _ = (b' * (t + 1)) * t * ((t + 1) + K * (b' * (t + 1))) := by ring
  have hnn : 0 ≤ b' * (t + 1) * t := by positivity
  have hC : (b' * (t + 1)) * t * ((t + 1) + K * (b' * (t + 1))) ≤
      (b' * (t + 1)) * t * (t + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hnn
  have hD : (b' * (t + 1)) * t * (t + 2) < m * t * (t + 2) := by
    have : 0 < t * (t + 2) := by positivity
    nlinarith
  nlinarith

/-- The finsets of walks in the parallelograms of dimensions `(T, L)` and `(T', L')` ending at
`u a` and `v b`, respectively, are disjoint if `u a ≠ v b` for every `a b : ℤ`. -/
private theorem disjoint_paraFinset_of_getLast {T L T' L' : ℕ} {u v : ℤ → HoneycombVertex}
    (huv : ∀ a b, u a ≠ v b) :
    Disjoint (paraFinset T L fun l => ∃ a, l.getLast? = some (u a))
      (paraFinset T' L' fun l => ∃ b, l.getLast? = some (v b)) := by
  classical
  unfold paraFinset
  refine Finset.disjoint_filter_filter' _ _ ?_
  rw [Pi.disjoint_iff]
  intro l
  rw [disjoint_iff_inf_le]
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [ha, Option.some.injEq] at hb
  exact huv a b hb

/-- **Divergence at the critical activity.** With $c_n$ = `sawCount n` and
$x_c = (2\cos(\pi/8))^{-1}$, the series $\sum_n c_n x_c^n$ does not converge. Derived here from
`boundary_identity`, following Duminil-Copin and Smirnov, Section 3. -/
theorem not_summable_sawCount_critical :
    ¬ Summable fun n ↦ (sawCount n : ℝ) * criticalActivity ^ n := by
  classical
  intro hs
  have hx := criticalActivity_pos
  set S := criticalActivity * ∑' n, (sawCount n : ℝ) * criticalActivity ^ n with hS
  have hS0 : 0 ≤ S :=
    mul_nonneg hx.le (tsum_nonneg fun n => by positivity)
  by_cases hcase : ∃ T, 1 ≤ T ∧ ∃ c > 0, ∀ L, c ≤ paraEL T L + paraER T L
  · -- some side term stays positive: infinitely many disjoint families of walks
    obtain ⟨T, -, c, hc, hL⟩ := hcase
    obtain ⟨N, hN⟩ := exists_nat_gt (S / c)
    have hdisjLR : ∀ L, Disjoint (paraFinset T L (leftP L)) (paraFinset T L (rightP L)) :=
      fun L => disjoint_paraFinset_of_getLast fun a b h => by simp at h
    have hle := sum_sum_le_of_summable hs (Finset.range N)
      (fun L => paraFinset T L (leftP L) ∪ paraFinset T L (rightP L))
      (by
        intro i _ l hl
        rcases Finset.mem_union.1 hl with hl | hl <;> exact paraFinset_saw hl)
      (by
        intro i _ j _ hij
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
          exact disjoint_paraFinset_of_getLast fun a b h => by simp_all)
    have hsplit : ∀ L ∈ Finset.range N,
        ∑ l ∈ paraFinset T L (leftP L) ∪ paraFinset T L (rightP L), criticalActivity ^ l.length
          = paraEL T L + paraER T L := by
      intro L _
      rw [Finset.sum_union (hdisjLR L), paraEL_eq, paraER_eq]
    rw [Finset.sum_congr rfl hsplit] at hle
    have hlow : (N : ℝ) * c ≤ ∑ L ∈ Finset.range N, (paraEL T L + paraER T L) := by
      have := Finset.sum_le_sum fun L (_ : L ∈ Finset.range N) => hL L
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have : S < (N : ℝ) * c := by rwa [div_lt_iff₀ hc] at hN
    linarith
  · -- every side term vanishes in the limit
    push Not at hcase
    have c3 := cos_three_pi_div_eight_pos
    have hid : ∀ T, 1 ≤ T → Real.cos (3 * Real.pi / 8) * supA T + supB T = 1 := fun T hT =>
      le_antisymm (supA_supB_le hT) (one_le_supA_supB hT (hcase T hT))
    set K := Real.cos (3 * Real.pi / 8) * criticalActivity⁻¹ with hK
    have hKpos : 0 < K := by positivity
    have hrec : ∀ T, 1 ≤ T → supB T ≤ supB (T + 1) + K * supB (T + 1) ^ 2 := by
      intro T hT
      have h1 := hid T hT
      have h2 := hid (T + 1) (by omega)
      have h3 := mul_le_mul_of_nonneg_left (supA_succ_le hT) c3.le
      rw [hK]
      nlinarith
    -- the strip of height one carries a bridge of two vertices
    have hb1 : 0 < supB 1 := by
      have hmem : [origin, (⟨0, 0, true⟩ : HoneycombVertex)] ∈ paraFinset 1 0 (topP 1) := by
        rw [mem_paraFinset]
        refine ⟨⟨⟨by simp [origin], ?_⟩, rfl, ?_⟩, ⟨0, by simp⟩⟩
        · exact List.IsChain.cons_cons ⟨0, rfl⟩ (List.IsChain.singleton _)
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> simp [InPara, origin]
      have h1 : criticalActivity ^ 2 ≤ paraB 1 0 := by
        rw [paraB_eq]
        exact Finset.single_le_sum (f := fun l : List HoneycombVertex =>
          criticalActivity ^ l.length) (fun _ _ => by positivity) hmem
      have h2 := le_supB le_rfl 0
      have : 0 < criticalActivity ^ 2 := by positivity
      linarith
    set m := min (supB 1) (1 / K) with hm
    have hmpos : 0 < m := lt_min hb1 (by positivity)
    have hKm : K * m ≤ 1 :=
      calc K * m ≤ K * (1 / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le
        _ = 1 := mul_one_div_cancel hKpos.ne'
    have hlow : ∀ n : ℕ, m / ((n : ℝ) + 1) ≤ supB (n + 1) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add, div_one]
        exact min_le_left _ _
      | succ k ih =>
        have := rec_step hmpos hKpos hKm (t := (k : ℝ) + 1) (by linarith [k.cast_nonneg (α := ℝ)])
          (supB_nonneg (by omega : 1 ≤ k + 1 + 1)) ih (hrec (k + 1) (by omega))
        push_cast
        exact this
    -- the harmonic series diverges
    obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (2 * S / m)).exists
    have hlt : ∀ i : ℕ, m / (2 * ((i : ℝ) + 1)) < ⨆ L, paraB (i + 1) L := by
      intro i
      have h1 := hlow i
      have h2 : m / (2 * ((i : ℝ) + 1)) < m / ((i : ℝ) + 1) := by
        apply div_lt_div_of_pos_left hmpos (by positivity)
        linarith [i.cast_nonneg (α := ℝ)]
      exact lt_of_lt_of_le h2 h1
    choose Lf hLf using fun i => exists_lt_of_lt_ciSup (hlt i)
    have hle := sum_sum_le_of_summable hs (Finset.range N)
      (fun i => paraFinset (i + 1) (Lf i) (topP (i + 1)))
      (fun i _ l hl => paraFinset_saw hl)
      (by
        intro i _ j _ hij
        exact disjoint_paraFinset_of_getLast fun a b h => by simp at h; omega)
    have hsum : ∀ i ∈ Finset.range N,
        ∑ l ∈ paraFinset (i + 1) (Lf i) (topP (i + 1)), criticalActivity ^ l.length =
          paraB (i + 1) (Lf i) := fun i _ => (paraB_eq _ _).symm
    rw [Finset.sum_congr rfl hsum] at hle
    have hge : m / 2 * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range N, paraB (i + 1) (Lf i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (hLf i).le
      calc m / 2 * (1 / ((i : ℝ) + 1)) = m / (2 * ((i : ℝ) + 1)) := by
            field_simp
        _ ≤ paraB (i + 1) (Lf i) := this
    have hgt : S < m / 2 * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
      have := mul_lt_mul_of_pos_left hN (by positivity : 0 < m / 2)
      have e : m / 2 * (2 * S / m) = S := by field_simp
      linarith
    linarith

end Combinatorics.HoneycombSAW
