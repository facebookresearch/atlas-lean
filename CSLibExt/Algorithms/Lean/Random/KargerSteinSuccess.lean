/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.KargerStein
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Success probability of Karger–Stein FastCut

D. R. Karger and C. Stein, *A New Approach to the Minimum Cut Problem*, JACM 43(4), 1996,
[Section 4, Lemma 4.3 and its proof](https://people.csail.mit.edu/karger/Papers/contract.pdf).

For a valid multigraph state with $n$ vertices and minimum cut size $k$, the theorem
`fastCut_success_probability` states that

* one contraction phase of FastCut, to $\lceil 1 + n/\sqrt{2}\rceil$ vertices, keeps a fixed
  minimum cut with probability at least $1/2$;
* if the recursion has depth at most $d$, FastCut returns a cut of weight $k$ with probability
  at least $2/(d + 30)$;
* the depth is at most $2 \lfloor \log_2 n \rfloor + 8$;
* hence FastCut returns a cut of weight $k$ with probability at least $c / \log n$, for a
  constant $c > 0$.

The source proves its bound for the event that a fixed minimum cut corresponds to a leaf of the
recursion tree, and notes that FastCut then outputs some minimum cut. The theorem states the
bound for that output.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Karger

open scoped ENNReal

universe u

variable {V : Type u} [DecidableEq V]

/-! ### Contraction runs -/

omit [DecidableEq V] in
/-- A coloring with a crossing edge in a valid state is a cut of it. -/
private theorem isCut_of_cutSize_pos {st : State V} (hv : st.Valid) {X : V → Bool}
    (h : 0 < cutSize st.edges X) : IsCut st X := by
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter] at he
  obtain ⟨he, hx⟩ := he
  obtain ⟨h1, h2, -⟩ := hv.2 e he
  have hne : X e.1 ≠ X e.2 := by simpa using hx
  cases h₁ : X e.1
  · exact ⟨⟨e.2, h2, by rw [h₁] at hne; simpa using hne.symm⟩, ⟨e.1, h1, h₁⟩⟩
  · exact ⟨⟨e.1, h1, h₁⟩, ⟨e.2, h2, by rw [h₁] at hne; simpa using hne.symm⟩⟩

/-- The vertex map of a contraction run pulls every coloring of the output state back to a
coloring of the input state with the same number of crossing edges. -/
private theorem cutSize_comp_of_mem_contractSteps : ∀ (fuel : ℕ) (st : State V)
    (o : State V × (V → V)), o ∈ (contractSteps fuel st).support →
    ∀ Y : V → Bool, cutSize st.edges (Y ∘ o.2) = cutSize o.1.edges Y
  | 0, st, o, ho, Y => by
      rw [contractSteps, PMF.mem_support_pure_iff] at ho
      subst ho
      rfl
  | fuel + 1, st, o, ho, Y => by
      rw [contractSteps] at ho
      split at ho
      next =>
        obtain ⟨e, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
        obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        rw [← cutSize_comp_of_mem_contractSteps fuel (contract st e) (s, f) hs Y,
          cutSize_contract]
        rfl
      next =>
        rw [PMF.mem_support_pure_iff] at ho
        subst ho
        rfl

omit [DecidableEq V] in
/-- A cut of a valid state with exactly two vertices crosses every edge. -/
private theorem cutSize_eq_length_of_two {st : State V} (hv : st.Valid)
    (hn : st.verts.length = 2) {X : V → Bool} (hX : IsCut st X) :
    cutSize st.edges X = st.edges.length := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hn
  obtain ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩ := hX
  rw [hab] at hv1 hw1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hw1
  have hXab : X a ≠ X b := by
    rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> simp_all
  apply congrArg List.length
  apply List.filter_eq_self.2
  intro e he
  obtain ⟨ha, hb, hne⟩ := hv.2 e he
  rw [hab] at ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · rw [ha, hb]; simpa using hXab
  · rw [ha, hb]; simpa using Ne.symm hXab
  · exact absurd (ha.trans hb.symm) hne

/-! ### Survival of a fixed cut -/

omit [DecidableEq V] in
/-- A cut has at least two vertices. -/
private theorem two_le_length_of_isCut {st : State V} {X : V → Bool} (hX : IsCut st X) :
    2 ≤ st.verts.length := by
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := hX
  match h : st.verts, hv, hw with
  | [], hv, _ => simp at hv
  | [a], hv, hw =>
      simp only [List.mem_singleton] at hv hw
      subst hv hw
      simp_all
  | _ :: _ :: _, _, _ => simp

omit [DecidableEq V] in
/-- Averaging against a uniform edge draw is the mean over the edge list. -/
private theorem tsum_drawEdge_mul (l : List (V × V)) (h : 0 < l.length) (F : V × V → ℝ≥0∞) :
    ∑' e, drawEdge l h e * F e = (l.map F).sum / l.length := by
  classical
  simp_rw [drawEdge_apply, ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.tsum_mul_left]
  rw [Finset.sum_list_map_count]
  congr 1
  rw [tsum_eq_sum (s := l.toFinset) fun e he => by
    rw [List.count_eq_zero_of_not_mem (by simpa using he)]; simp]
  simp [nsmul_eq_mul]

omit [DecidableEq V] in
/-- Summing a constant over the entries of a list that satisfy `p`, by Mathlib's
`List.sum_map_ite`. -/
private theorem sum_map_ite (l : List (V × V)) (p : V × V → Bool) (a : ℝ≥0∞) :
    (l.map fun e => if p e then a else 0).sum = (l.filter p).length * a := by
  simp [List.sum_map_ite, List.map_const', List.sum_replicate, nsmul_eq_mul]

omit [DecidableEq V] in
/-- A drawn edge lies in the edge list. -/
private theorem mem_of_mem_support_drawEdge {l : List (V × V)} {h : 0 < l.length} {e : V × V}
    (he : e ∈ (drawEdge l h).support) : e ∈ l := by
  classical
  by_contra hne
  rw [PMF.mem_support_iff, drawEdge_apply, List.count_eq_zero_of_not_mem hne] at he
  simp at he

/-- Renaming an endpoint of an edge that a coloring does not cut leaves the coloring unchanged. -/
private theorem comp_rename_eq {X : V → Bool} {e : V × V} (hsame : X e.1 = X e.2) :
    X ∘ rename e.2 e.1 = X := by
  funext v
  change X (rename e.2 e.1 v) = X v
  unfold rename
  split_ifs with h
  · rw [h]; exact hsame
  · rfl

/-- A run of `fuel` contractions on a valid state with `n` vertices and minimum cut size
`k ≥ 1` keeps a fixed minimum cut with probability at least `t (t - 1) / (n (n - 1))`, where
`t = n - fuel ≥ 2` is the number of vertices left. -/
private theorem survive_ge (X : V → Bool) {k : ℕ} (hk1 : 1 ≤ k) : ∀ (fuel : ℕ) (st : State V),
    st.Valid → IsMinCut st k → cutSize st.edges X = k → fuel + 2 ≤ st.verts.length →
    ENNReal.ofReal (((st.verts.length - fuel : ℕ) : ℝ) *
        (((st.verts.length - fuel : ℕ) : ℝ) - 1) /
      ((st.verts.length : ℝ) * ((st.verts.length : ℝ) - 1))) ≤
      (contractSteps fuel st).toOuterMeasure {o | X ∘ o.2 = X}
  | 0, st, _, _, _, _ => by
      rw [contractSteps, PMF.toOuterMeasure_pure_apply,
        ite_eq_left (show (st, id) ∈ {o : State V × (V → V) | X ∘ o.2 = X} from rfl),
        Nat.sub_zero]
      exact ENNReal.ofReal_le_one.2 (div_self_le_one _)
  | fuel + 1, st, hv, hmin, hk, hn => by
      have hXc : IsCut st X := isCut_of_cutSize_pos hv (by omega)
      have hE : 0 < st.edges.length :=
        (show 0 < cutSize st.edges X by omega).trans_le (List.length_filter_le _ _)
      rw [contractSteps, dite_eq_left hE, PMF.toOuterMeasure_bind_apply]
      set B : ℝ := ((st.verts.length - (fuel + 1) : ℕ) : ℝ) *
          (((st.verts.length - (fuel + 1) : ℕ) : ℝ) - 1) /
        (((st.verts.length - 1 : ℕ) : ℝ) * (((st.verts.length - 1 : ℕ) : ℝ) - 1)) with hB
      have hstep : ∀ e, drawEdge st.edges hE e *
          (if (!(X e.1 != X e.2)) = true then ENNReal.ofReal B else 0) ≤
          drawEdge st.edges hE e * ((contractSteps fuel (contract st e)).map
            fun (s, f) => (s, f ∘ rename e.2 e.1)).toOuterMeasure {o | X ∘ o.2 = X} := by
        intro e
        by_cases he : e ∈ st.edges
        · split_ifs with hsame
          · have hsame : X e.1 = X e.2 := by simpa using hsame
            have hren := comp_rename_eq hsame
            obtain ⟨hvc, hlen⟩ := valid_contract hv he
            have hkc : cutSize (contract st e).edges X = k := by
              rw [cutSize_contract]
              exact (congrArg (cutSize st.edges) hren).trans hk
            have ih := survive_ge X hk1 fuel (contract st e) hvc
              (isMinCut_contract hv hmin hXc hk he hsame) hkc (by rw [hlen]; omega)
            rw [hlen, Nat.sub_sub, Nat.add_comm 1 fuel] at ih
            gcongr
            rw [PMF.toOuterMeasure_map_apply]
            refine ih.trans (PMF.toOuterMeasure_mono _ ?_)
            rintro ⟨s, f⟩ ⟨hsf, -⟩
            change X ∘ f = X at hsf
            change X ∘ (f ∘ rename e.2 e.1) = X
            rw [← Function.comp_assoc, hsf, hren]
          · simp
        · have h0 : drawEdge st.edges hE e = 0 := by
            rw [drawEdge_apply, List.count_eq_zero_of_not_mem he]
            simp
          simp [h0]
      refine le_trans ?_ (tsum_le_tsum hstep)
      rw [tsum_drawEdge_mul, sum_map_ite]
      have hkm : k ≤ st.edges.length := by
        rw [← hk, cutSize]; exact List.length_filter_le _ _
      have hcount : (st.edges.filter fun e => !(X e.1 != X e.2)).length =
          st.edges.length - k := by
        have := List.length_eq_length_filter_add (l := st.edges) (fun e => X e.1 != X e.2)
        rw [cutSize] at hk
        omega
      have hdeg := card_mul_le_two_mul_edges hv hmin (by omega)
      rw [hcount, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_natCast st.edges.length,
        ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hE)]
      apply ENNReal.ofReal_le_ofReal
      -- arithmetic: `t (t - 1) / (n (n - 1)) ≤ (m - k) / m · t (t - 1) / ((n - 1) (n - 2))`
      have hN : ((fuel + 3 : ℕ) : ℝ) ≤ st.verts.length := by exact_mod_cast hn
      have hT : ((st.verts.length - (fuel + 1) : ℕ) : ℝ) = st.verts.length - (fuel + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc1 : ((st.verts.length - 1 : ℕ) : ℝ) = st.verts.length - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hc2 : ((st.edges.length - k : ℕ) : ℝ) = st.edges.length - k := by
        rw [Nat.cast_sub hkm]
      have hdeg' : (st.verts.length : ℝ) * k ≤ 2 * st.edges.length := by exact_mod_cast hdeg
      have hM : (0 : ℝ) < st.edges.length := by exact_mod_cast hE
      rw [hB, hT, hc1, hc2]
      push_cast at hN
      set N : ℝ := (st.verts.length : ℝ)
      set M : ℝ := (st.edges.length : ℝ)
      set F : ℝ := (fuel : ℝ)
      have hF : 0 ≤ F := Nat.cast_nonneg _
      have h1 : 0 < N - 1 := by linarith
      have h2 : 0 < N - 1 - 1 := by linarith
      have hN0 : 0 < N := by linarith
      have hTT : 0 ≤ (N - (F + 1)) * (N - (F + 1) - 1) := by
        apply mul_nonneg <;> linarith
      rw [div_le_div_iff₀ (by positivity) hM]
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hkey : (N - 2) * M ≤ (M - k) * N := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hkey hTT, mul_pos hN0 h1, mul_pos h1 h2]

/-- Contracting to `t ≥ 2` vertices keeps a fixed minimum cut with probability at least
`t (t - 1) / (n (n - 1))`. -/
private theorem contractTo_survive_ge {st : State V} (hv : st.Valid) {k : ℕ}
    (hmin : IsMinCut st k) (hk1 : 1 ≤ k) {X : V → Bool} (hk : cutSize st.edges X = k) {t : ℕ}
    (ht : 2 ≤ t) (htn : t ≤ st.verts.length) :
    ENNReal.ofReal ((t : ℝ) * (t - 1) / ((st.verts.length : ℝ) * (st.verts.length - 1))) ≤
      (contractTo t st).toOuterMeasure {o | X ∘ o.2 = X} := by
  have h := survive_ge X hk1 (st.verts.length - t) st hv hmin hk (by omega)
  rw [Nat.sub_sub_self htn] at h
  exact h

/-- One contraction phase of FastCut keeps a fixed minimum cut with probability at least `1/2`. -/
private theorem half_le_survive {st : State V} (hv : st.Valid) {k : ℕ} (hmin : IsMinCut st k)
    (hk1 : 1 ≤ k) {X : V → Bool} (hk : cutSize st.edges X = k) :
    1 / 2 ≤ (contractTo (fastCutTarget st.verts.length) st).toOuterMeasure {o | X ∘ o.2 = X} := by
  have hn := two_le_length_of_isCut (isCut_of_cutSize_pos hv (by omega : 0 < cutSize st.edges X))
  by_cases htn : fastCutTarget st.verts.length ≤ st.verts.length
  · have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hceil : 1 + (st.verts.length : ℝ) / Real.sqrt 2 ≤ fastCutTarget st.verts.length :=
      Nat.le_ceil _
    have hN : (2 : ℝ) ≤ st.verts.length := by exact_mod_cast hn
    have hs0 : 0 < (st.verts.length : ℝ) / Real.sqrt 2 := div_pos (by linarith) hroot
    have ht2 : 2 ≤ fastCutTarget st.verts.length := by
      have : (1 : ℝ) < fastCutTarget st.verts.length := by linarith
      exact_mod_cast this
    refine le_trans ?_ (contractTo_survive_ge hv hmin hk1 hk ht2 htn)
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    apply ENNReal.ofReal_le_ofReal
    set N : ℝ := (st.verts.length : ℝ)
    set T : ℝ := (fastCutTarget st.verts.length : ℝ)
    set s : ℝ := N / Real.sqrt 2
    have hss : s * s = N ^ 2 / 2 := by
      simp only [s, div_mul_div_comm, hsq]
      ring
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul (show 1 + s ≤ T by linarith) (show s ≤ T - 1 by linarith) hs0.le
      (by linarith)]
  · have h0 : st.verts.length - fastCutTarget st.verts.length = 0 := by omega
    rw [contractTo, h0, contractSteps, PMF.toOuterMeasure_pure_apply,
      ite_eq_left (show (st, id) ∈ {o : State V × (V → V) | X ∘ o.2 = X} from rfl)]
    exact ENNReal.half_le_self

/-- The FastCut base case, below seven vertices, returns a coloring with at most `k` crossing
edges, where `k ≥ 1` is the minimum cut size, with probability at least `1/15`. -/
private theorem base_ge {st : State V} (hv : st.Valid) {k : ℕ} (hmin : IsMinCut st k)
    (hk1 : 1 ≤ k) (hsmall : st.verts.length < 7) :
    ENNReal.ofReal (1 / 15) ≤ (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y ≤ k} := by
  obtain ⟨X, hX, hk⟩ := hmin.1
  have hn := two_le_length_of_isCut hX
  have hE : st.edges ≠ [] := by
    intro h
    rw [h] at hk
    simp [cutSize] at hk
    omega
  have hpos : ∀ Y, IsCut st Y → 0 < cutSize st.edges Y := fun Y hY => by
    have := hmin.2 Y hY
    omega
  rw [fastCut.eq_def, dite_eq_right hE, dite_eq_left hsmall, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (PMF.toOuterMeasure_mono _ (s := {o | X ∘ o.2 = X}) ?_)
  · refine le_trans ?_ (contractTo_survive_ge hv hmin hk1 hk le_rfl hn)
    apply ENNReal.ofReal_le_ofReal
    have h6 : (st.verts.length : ℝ) ≤ 6 := by exact_mod_cast (by omega : st.verts.length ≤ 6)
    have h2 : (2 : ℝ) ≤ st.verts.length := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
    norm_num
    nlinarith
  · rintro ⟨s, f⟩ ⟨hsf, hsupp⟩
    change X ∘ f = X at hsf
    have hvs : s.Valid := (contractTo_spec hv hn hsupp).1
    have h2 : s.verts.length = 2 := contractTo_reaches_target hv hpos le_rfl hn hsupp
    have hL := cutSize_comp_of_mem_contractSteps _ st (s, f) hsupp
    have hXs : cutSize s.edges X = k := by
      rw [← hL X]
      change cutSize st.edges (X ∘ f) = k
      rw [hsf, hk]
    change cutSize st.edges (terminalCut s ∘ f) ≤ k
    rw [hL, cutSize_terminalCut_of_two hvs h2,
      ← cutSize_eq_length_of_two hvs h2 (isCut_of_cutSize_pos (X := X) hvs (by omega)), hXs]

/-! ### The recursion -/

omit [DecidableEq V] in
/-- If one draw from `b` has weight at most `k` with probability at least `r ≤ 1`, the lighter
of two independent draws has weight at most `k` with probability at least `2 r - r ^ 2`. -/
private theorem pair_ge (st : State V) (k : ℕ) (b : PMF (V → Bool)) {r : ℝ} (hr1 : r ≤ 1)
    (hb : ENNReal.ofReal r ≤ b.toOuterMeasure {Y | cutSize st.edges Y ≤ k}) :
    ENNReal.ofReal (2 * r - r ^ 2) ≤
      ((b.bind fun X => b.bind fun Y => PMF.pure (X, Y)).map
        fun (X, Y) => lighterCut st X Y).toOuterMeasure {Y | cutSize st.edges Y ≤ k} := by
  set E : Set (V → Bool) := {Y | cutSize st.edges Y ≤ k} with hE
  set q := b.toOuterMeasure E with hq
  have hsum : q + b.toOuterMeasure Eᶜ = 1 := by
    rw [hq, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact b.tsum_coe
  have hq1 : q ≤ 1 := hsum ▸ le_self_add
  have hinner : ∀ X, (b.bind fun Y => PMF.pure (X, Y)).toOuterMeasure
      ((fun p : (V → Bool) × (V → Bool) => lighterCut st p.1 p.2) ⁻¹' E) =
      E.indicator 1 X + Eᶜ.indicator (fun _ => q) X := by
    intro X
    rw [PMF.toOuterMeasure_bind_apply]
    by_cases hX : X ∈ E
    · rw [Set.indicator_of_mem hX, Set.indicator_of_notMem (by simpa using hX), add_zero]
      have h1 : ∀ Y, b Y * (PMF.pure (X, Y)).toOuterMeasure
          ((fun p : (V → Bool) × (V → Bool) => lighterCut st p.1 p.2) ⁻¹' E) = b Y := by
        intro Y
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_left, mul_one]
        change cutSize st.edges (lighterCut st X Y) ≤ k
        rw [cutSize_lighterCut]
        exact min_le_of_left_le hX
      simp_rw [h1]
      exact b.tsum_coe
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_mem (by simpa using hX), zero_add, hq,
        PMF.toOuterMeasure_apply]
      congr 1
      funext Y
      rw [PMF.toOuterMeasure_pure_apply, Set.indicator_apply]
      have hiff : (X, Y) ∈ (fun p : (V → Bool) × (V → Bool) => lighterCut st p.1 p.2) ⁻¹' E ↔
          Y ∈ E := by
        change cutSize st.edges (lighterCut st X Y) ≤ k ↔ cutSize st.edges Y ≤ k
        rw [cutSize_lighterCut, min_le_iff]
        exact or_iff_right hX
      by_cases hY : Y ∈ E
      · rw [ite_eq_left (hiff.2 hY), ite_eq_left hY, mul_one]
      · rw [ite_eq_right (mt hiff.1 hY), ite_eq_right hY, mul_zero]
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
  change _ ≤ ∑' X, b X * (b.bind fun Y => PMF.pure (X, Y)).toOuterMeasure
      ((fun p : (V → Bool) × (V → Bool) => lighterCut st p.1 p.2) ⁻¹' E)
  simp_rw [hinner, mul_add]
  rw [tsum_add]
  have hfirst : ∑' X, b X * E.indicator 1 X = q := by
    rw [hq, PMF.toOuterMeasure_apply]
    congr 1
    funext X
    by_cases hX : X ∈ E <;> simp [hX]
  have hsecond : ∑' X, b X * Eᶜ.indicator (fun _ => q) X = q * b.toOuterMeasure Eᶜ := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    congr 1
    funext X
    by_cases hX : X ∈ Eᶜ <;> simp [hX, mul_comm]
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hc : b.toOuterMeasure Eᶜ = 1 - q :=
    ENNReal.eq_sub_of_add_eq hqtop (by rw [add_comm]; exact hsum)
  rw [hfirst, hsecond, hc]
  set a := q.toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hqa : q = ENNReal.ofReal a := (ENNReal.ofReal_toReal hqtop).symm
  have ha1 : a ≤ 1 := by
    rw [hqa] at hq1
    exact (ENNReal.ofReal_le_one).1 hq1
  have hra : r ≤ a := by
    rw [hqa] at hb
    exact (ENNReal.ofReal_le_ofReal_iff ha0).1 hb
  rw [hqa, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha0, ← ENNReal.ofReal_mul ha0,
    ← ENNReal.ofReal_add ha0 (mul_nonneg ha0 (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- One FastCut branch on a state with at least seven vertices returns a cut of weight at most
the minimum `k ≥ 1` with probability at least `r / 2`, if FastCut does so with probability at
least `r` on every state that the contraction phase can produce. -/
private theorem branch_ge {st : State V} (hv : st.Valid) {k : ℕ} (hmin : IsMinCut st k)
    (hk1 : 1 ≤ k) (h7 : 7 ≤ st.verts.length) {r : ℝ}
    (ih : ∀ (s : State V) (hs : s.Valid), IsMinCut s k →
      s.verts.length = fastCutTarget st.verts.length →
      ENNReal.ofReal r ≤ (fastCut s hs).toOuterMeasure {Y | cutSize s.edges Y ≤ k}) :
    ENNReal.ofReal (r / 2) ≤
      ((contractTo (fastCutTarget st.verts.length) st).bindOnSupport fun o ho =>
        have hs := contractTo_spec hv (fastCutTarget_bounds h7).2.le ho
        (fastCut o.1 hs.1).map fun X => X ∘ o.2).toOuterMeasure
        {Y | cutSize st.edges Y ≤ k} := by
  obtain ⟨X, -, hk⟩ := hmin.1
  have ht := fastCutTarget_bounds h7
  have hpos : ∀ Y, IsCut st Y → 0 < cutSize st.edges Y := fun Y hY => by
    have := hmin.2 Y hY
    omega
  set p := contractTo (fastCutTarget st.verts.length) st with hp
  rw [PMF.toOuterMeasure_bindOnSupport_apply]
  have hterm : ∀ o, p o * {o : State V × (V → V) | X ∘ o.2 = X}.indicator
      (fun _ => ENNReal.ofReal r) o ≤
      p o * (if h : p o = 0 then 0 else
        ((fastCut o.1 (contractTo_spec hv ht.2.le h).1).map fun Y => Y ∘ o.2).toOuterMeasure
          {Y | cutSize st.edges Y ≤ k}) := by
    intro o
    by_cases h0 : p o = 0
    · simp [h0]
    rw [dite_eq_right h0]
    by_cases hS : o ∈ {o : State V × (V → V) | X ∘ o.2 = X}
    · rw [Set.indicator_of_mem hS]
      gcongr
      have ho : o ∈ p.support := h0
      have hvo : o.1.Valid := (contractTo_spec hv ht.2.le ho).1
      have hlift := (contractTo_spec hv ht.2.le ho).2.2.2.2
      have hlen : o.1.verts.length = fastCutTarget st.verts.length :=
        contractTo_reaches_target hv hpos ht.1 ht.2.le ho
      have hL := cutSize_comp_of_mem_contractSteps _ st o ho
      have hXo : cutSize o.1.edges X = k := by
        rw [← hL X, show X ∘ o.2 = X from hS, hk]
      have hmino : IsMinCut o.1 k :=
        ⟨⟨X, isCut_of_cutSize_pos (X := X) hvo (by omega), hXo⟩, fun Y hY => by
          obtain ⟨hc, hw⟩ := hlift Y hY
          rw [← hw]
          exact hmin.2 _ hc⟩
      rw [PMF.toOuterMeasure_map_apply]
      refine (ih o.1 hvo hmino hlen).trans (PMF.toOuterMeasure_mono _ ?_)
      rintro Y ⟨hY, -⟩
      change cutSize st.edges (Y ∘ o.2) ≤ k
      rw [hL]
      exact hY
    · rw [Set.indicator_of_notMem hS]
      simp
  refine le_trans ?_ (tsum_le_tsum hterm)
  have hconst : ∑' o, p o * {o : State V × (V → V) | X ∘ o.2 = X}.indicator
      (fun _ => ENNReal.ofReal r) o =
      ENNReal.ofReal r * p.toOuterMeasure {o | X ∘ o.2 = X} := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    congr 1
    funext o
    by_cases hS : o ∈ {o : State V × (V → V) | X ∘ o.2 = X} <;> simp [hS, mul_comm]
  rw [hconst, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  gcongr
  rw [← one_div]
  exact half_le_survive hv hmin hk1 hk

/-- If the FastCut recursion on a valid state with minimum cut size `k ≥ 1` has depth at most
`d`, FastCut returns a cut of weight at most `k` with probability at least `2 / (d + 30)`. -/
private theorem fastCut_ge {k : ℕ} (hk1 : 1 ≤ k) (d : ℕ) : ∀ (st : State V) (hv : st.Valid),
    IsMinCut st k → fastCutTarget^[d] st.verts.length < 7 →
    ENNReal.ofReal (2 / ((d : ℝ) + 30)) ≤
      (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y ≤ k} := by
  induction d with
  | zero =>
      intro st hv hmin hd
      refine le_trans (le_of_eq ?_) (base_ge hv hmin hk1 hd)
      norm_num
  | succ d ih =>
      intro st hv hmin hd
      by_cases hsmall : st.verts.length < 7
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (base_ge hv hmin hk1 hsmall)
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast
        linarith
      obtain ⟨X, hX, hk⟩ := hmin.1
      have hE : st.edges ≠ [] := by
        intro h
        rw [h] at hk
        simp [cutSize] at hk
        omega
      have h7 : 7 ≤ st.verts.length := Nat.le_of_not_gt hsmall
      rw [fastCut.eq_def, dite_eq_right hE, dite_eq_right hsmall]
      dsimp only
      have hb := branch_ge hv hmin hk1 h7 (r := 2 / ((d : ℝ) + 30))
        fun s hs hmins hlen => ih s hs hmins (by
          rw [hlen, ← Function.iterate_succ_apply]
          exact hd)
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      refine le_trans ?_ (pair_ge st k _ ?_ hb)
      · apply ENNReal.ofReal_le_ofReal
        push_cast
        set D : ℝ := (d : ℝ) + 30
        have hD : (30 : ℝ) ≤ D := by linarith
        rw [show (d : ℝ) + 1 + 30 = D + 1 by ring,
          show 2 * (2 / D / 2) - (2 / D / 2) ^ 2 = (2 * D - 1) / D ^ 2 by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [div_div, div_le_one (by positivity)]
        linarith

/-! ### States with a cut of weight zero -/

/-- A contraction run never moves a vertex across a coloring that no edge crosses. -/
private theorem comp_eq_of_cutSize_eq_zero (X : V → Bool) : ∀ (fuel : ℕ) (st : State V)
    (o : State V × (V → V)), o ∈ (contractSteps fuel st).support →
    cutSize st.edges X = 0 → X ∘ o.2 = X
  | 0, st, o, ho, _ => by
      rw [contractSteps, PMF.mem_support_pure_iff] at ho
      subst ho
      rfl
  | fuel + 1, st, o, ho, h0 => by
      rw [contractSteps] at ho
      split at ho
      next =>
        obtain ⟨e, he, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
        obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        have hmem := mem_of_mem_support_drawEdge he
        have hsame : X e.1 = X e.2 := by
          by_contra hne
          have hf : e ∈ st.edges.filter fun e => X e.1 != X e.2 := by
            simpa [List.mem_filter, hmem] using hne
          have := List.length_pos_of_mem hf
          unfold cutSize at h0
          omega
        have hren := comp_rename_eq hsame
        have h0' : cutSize (contract st e).edges X = 0 := by
          rw [cutSize_contract]
          exact (congrArg (cutSize st.edges) hren).trans h0
        have hf := comp_eq_of_cutSize_eq_zero X fuel (contract st e) (s, f) hs h0'
        change X ∘ f = X at hf
        change X ∘ (f ∘ rename e.2 e.1) = X
        rw [← Function.comp_assoc, hf, hren]
      next =>
        rw [PMF.mem_support_pure_iff] at ho
        subst ho
        rfl

/-- For a valid input, the vertex map of a contraction run sends every input vertex to a vertex
of the output state. -/
private theorem mem_verts_of_mem_contractSteps : ∀ (fuel : ℕ) (st : State V), st.Valid →
    ∀ o ∈ (contractSteps fuel st).support, ∀ v ∈ st.verts, o.2 v ∈ o.1.verts
  | 0, st, _, o, ho, v, hv => by
      rw [contractSteps, PMF.mem_support_pure_iff] at ho
      subst ho
      exact hv
  | fuel + 1, st, hst, o, ho, v, hv => by
      rw [contractSteps] at ho
      split at ho
      next =>
        obtain ⟨e, he, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
        obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        have hmem := mem_of_mem_support_drawEdge he
        obtain ⟨h1, -, hne⟩ := hst.2 e hmem
        refine mem_verts_of_mem_contractSteps fuel (contract st e) (valid_contract hst hmem).1
          (s, f) hs _ ?_
        change rename e.2 e.1 v ∈ st.verts.erase e.2
        rw [hst.1.mem_erase_iff]
        unfold rename
        split_ifs with hve
        · exact ⟨hne, h1⟩
        · exact ⟨hve, hv⟩
      next =>
        rw [PMF.mem_support_pure_iff] at ho
        subst ho
        exact hv

/-- A cut of a valid input that a contraction run keeps is a cut of the output state. -/
private theorem isCut_of_comp_eq {fuel : ℕ} {st : State V} (hv : st.Valid)
    {o : State V × (V → V)} (ho : o ∈ (contractSteps fuel st).support) {X : V → Bool}
    (hX : IsCut st X) (hXf : X ∘ o.2 = X) : IsCut o.1 X := by
  obtain ⟨⟨v, hv', hXv⟩, ⟨w, hw', hXw⟩⟩ := hX
  have hm := mem_verts_of_mem_contractSteps fuel st hv o ho
  exact ⟨⟨o.2 v, hm v hv', (congrFun hXf v).trans hXv⟩,
    ⟨o.2 w, hm w hw', (congrFun hXf w).trans hXw⟩⟩

/-- On a valid state with a cut of weight zero, every coloring FastCut can return has weight
zero. -/
private theorem cutSize_eq_zero_of_mem_fastCut {st : State V} (hv : st.Valid) {X : V → Bool}
    (hX : IsCut st X) (h0 : cutSize st.edges X = 0) {Y : V → Bool}
    (hY : Y ∈ (fastCut st hv).support) : cutSize st.edges Y = 0 := by
  have hn := two_le_length_of_isCut hX
  rw [fastCut.eq_def] at hY
  split at hY
  next he =>
    rw [PMF.mem_support_pure_iff] at hY
    subst hY
    simp [cutSize, he]
  next he =>
    split at hY
    · obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hY
      have hvs : s.Valid := (contractTo_spec hv hn hs).1
      have hstop : s.verts.length = 2 ∨ s.edges = [] := (contractTo_spec hv hn hs).2.2.1
      have hL := cutSize_comp_of_mem_contractSteps _ st (s, f) hs
      change cutSize st.edges (terminalCut s ∘ f) = 0
      rw [hL]
      rcases hstop with h2 | hE
      · have hXf : X ∘ f = X := comp_eq_of_cutSize_eq_zero X _ st (s, f) hs h0
        have hw : cutSize s.edges X = 0 := by
          rw [← hL X]
          change cutSize st.edges (X ∘ f) = 0
          rw [hXf, h0]
        rw [cutSize_eq_length_of_two hvs h2 (isCut_of_comp_eq hv hs hX hXf)] at hw
        rw [cutSize_terminalCut_of_two hvs h2, hw]
      · simp [cutSize, hE]
    next hsmall =>
      have ht := fastCutTarget_bounds (Nat.le_of_not_gt hsmall)
      obtain ⟨⟨Y₁, Y₂⟩, hyz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hY
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hyz
      obtain ⟨Y₁', hy₁, Y₂', hy₂, rfl, rfl⟩ := hyz
      let branch := (contractTo (fastCutTarget st.verts.length) st).bindOnSupport fun o ho =>
        have hs := contractTo_spec hv ht.2.le ho
        (fastCut o.1 hs.1).map fun X => X ∘ o.2
      have hbranch (W : V → Bool) (hw : W ∈ branch.support) : cutSize st.edges W = 0 := by
        obtain ⟨o, ho, hw⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp hw
        have hs := contractTo_spec hv ht.2.le ho
        have hlt := hs.2.2.2.1 ht.2 he
        obtain ⟨U, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        have hL := cutSize_comp_of_mem_contractSteps _ st o ho
        have hXf : X ∘ o.2 = X := comp_eq_of_cutSize_eq_zero X _ st o ho h0
        have hw0 : cutSize o.1.edges X = 0 := by
          rw [← hL X, hXf, h0]
        rw [hL]
        exact cutSize_eq_zero_of_mem_fastCut hs.1 (isCut_of_comp_eq hv ho hX hXf) hw0 hu
      change cutSize st.edges (lighterCut st _ _) = 0
      rw [cutSize_lighterCut, hbranch _ hy₁, hbranch _ hy₂, min_self]
termination_by st.verts.length
decreasing_by assumption

/-! ### Depth of the recursion -/

/-- The recursive target shrinks the distance to `4 + 2√2` by a factor `√2`. -/
private theorem fastCutTarget_sub_le (n : ℕ) :
    (fastCutTarget n : ℝ) - (4 + 2 * Real.sqrt 2) ≤
      ((n : ℝ) - (4 + 2 * Real.sqrt 2)) / Real.sqrt 2 := by
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 + n / Real.sqrt 2 by positivity)
  have hdiv : (4 + 2 * Real.sqrt 2) / Real.sqrt 2 = 2 * Real.sqrt 2 + 2 := by
    rw [div_eq_iff hroot.ne']
    nlinarith
  rw [sub_div, hdiv]
  change ((⌈1 + (n : ℝ) / Real.sqrt 2⌉₊ : ℕ) : ℝ) - _ ≤ _
  linarith

private theorem iterate_fastCutTarget_sub_le (n j : ℕ) :
    ((fastCutTarget^[j] n : ℕ) : ℝ) - (4 + 2 * Real.sqrt 2) ≤
      ((n : ℝ) - (4 + 2 * Real.sqrt 2)) / Real.sqrt 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      refine (fastCutTarget_sub_le _).trans ?_
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right ih hroot.le

/-- The FastCut recursion on `n` vertices has depth at most `2 log₂ n + 8`. -/
private theorem iterate_fastCutTarget_lt (n : ℕ) : fastCutTarget^[2 * Nat.log 2 n + 8] n < 7 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : Real.sqrt 2 ^ (2 * Nat.log 2 n + 8) = (2 : ℝ) ^ (Nat.log 2 n + 4) := by
    rw [show 2 * Nat.log 2 n + 8 = 2 * (Nat.log 2 n + 4) by ring, pow_mul, hsq]
  have h := iterate_fastCutTarget_sub_le n (2 * Nat.log 2 n + 8)
  rw [hp] at h
  have hpow : (8 * n : ℝ) < 2 ^ (Nat.log 2 n + 4) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have : 8 * n < 2 ^ (Nat.log 2 n + 4) := by
      rw [pow_succ] at hlt
      rw [pow_add]
      omega
    exact_mod_cast this
  have h2 : (0 : ℝ) < 2 ^ (Nat.log 2 n + 4) := by positivity
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 ≤ 71 / 50 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hq : ((n : ℝ) - (4 + 2 * Real.sqrt 2)) / 2 ^ (Nat.log 2 n + 4) < 1 / 8 := by
    rw [div_lt_div_iff₀ h2 (by norm_num)]
    linarith
  have : ((fastCutTarget^[2 * Nat.log 2 n + 8] n : ℕ) : ℝ) < 7 := by linarith
  exact_mod_cast this

/-- The bound `2 / (d + 30)` at the depth bound `d = 2 log₂ n + 8` is at least
`log 2 / (20 log n)`. -/
private theorem log_bound {n : ℕ} (hn : 2 ≤ n) :
    Real.log 2 / 20 / Real.log n ≤ 2 / (((2 * Nat.log 2 n + 8 : ℕ) : ℝ) + 30) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  push_cast
  rw [div_div, div_le_div_iff₀ (mul_pos (by norm_num) (hlog2.trans_le hlogn)) (by positivity)]
  nlinarith

/-! ### The success probability -/

/-- On a state with minimum cut size `k`, FastCut returns a coloring of weight at most `k` only
when it has weight exactly `k`. -/
private theorem fastCut_le_eq {st : State V} (hv : st.Valid) {k : ℕ} (hmin : IsMinCut st k) :
    (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y ≤ k} ≤
      (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y = k} := by
  obtain ⟨X, hX, -⟩ := hmin.1
  refine PMF.toOuterMeasure_mono _ fun Y ⟨hY, hsupp⟩ => ?_
  exact le_antisymm hY (minCut_le_of_mem_fastCut hv (two_le_length_of_isCut hX) hmin hsupp)

/-- On a valid state with a cut of weight zero, FastCut returns a coloring of weight zero with
probability one. -/
private theorem fastCut_eq_one_of_zero {st : State V} (hv : st.Valid) (hmin : IsMinCut st 0) :
    (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y = 0} = 1 := by
  obtain ⟨X, hX, h0⟩ := hmin.1
  exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun Y hY =>
    cutSize_eq_zero_of_mem_fastCut hv hX h0 hY

/-- **FastCut returns a minimum cut with probability $\Omega(1/\log n)$.** Let $G$ be a valid
multigraph state with $n$ vertices and minimum cut size $k$, and let
$t = \lceil 1 + n/\sqrt{2}\rceil$.

1. Let $X$ be a coloring of the vertices with $k$ crossing edges, for instance a minimum cut.
   Random contraction of $G$ to $t$ vertices returns, with probability at least $1/2$, a vertex
   map $f$ with $X \circ f = X$; then any two vertices that $f$ sends to the same super-vertex lie
   on the same side of $X$.
2. Suppose that $d$ applications of $m \mapsto \lceil 1 + m/\sqrt{2}\rceil$ to $n$ give a number
   below $7$, that is, the FastCut recursion on $G$ has depth at most $d$. Then FastCut returns a
   cut with $k$ crossing edges, that is, a minimum cut, with probability at least $2/(d + 30)$.
3. For every $n$, $2\ell + 8$ such applications to $n$ give a number below $7$, where
   $\ell = \lfloor \log_2 n \rfloor$ for $n \ge 1$ and $\ell = 0$ for $n = 0$.
4. Hence there is a constant $c > 0$ such that, on every such $G$, FastCut returns a minimum cut
   with probability at least $c / \log n$.

Source: D. R. Karger and C. Stein, JACM 43(4), 1996, Section 4, proof of Lemma 4.3. Item 1 is
the survival bound there, from Corollary 2.3. Item 2 follows from the recurrence $p_0 = 1/15$,
$p_{j+1} \ge p_j - p_j^2/4$ for the success probability $p_j$ at recursion level $j$, whose
solution satisfies $z_j < 59 + 2j$ for $z_j = 4/p_j - 1$, so $p_j > 2/(j + 30)$. Items 3 and 4
are the depth bound $2 \log_2 n + O(1)$ and its consequence; the constant $8$ is derived here.
The source proves these bounds for the event that the fixed minimum cut corresponds to a leaf of
the recursion tree, and notes that FastCut then outputs some minimum cut. -/
theorem fastCut_success_probability :
    (∀ (st : State V), st.Valid → ∀ k, IsMinCut st k → ∀ X : V → Bool,
      cutSize st.edges X = k →
      1 / 2 ≤ (contractTo (fastCutTarget st.verts.length) st).toOuterMeasure
        {o | X ∘ o.2 = X}) ∧
    (∀ (st : State V) (hv : st.Valid) (k d : ℕ), IsMinCut st k →
      fastCutTarget^[d] st.verts.length < 7 →
      ENNReal.ofReal (2 / ((d : ℝ) + 30)) ≤
        (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y = k}) ∧
    (∀ n, fastCutTarget^[2 * Nat.log 2 n + 8] n < 7) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (st : State V) (hv : st.Valid) (k : ℕ), IsMinCut st k →
      ENNReal.ofReal (c / Real.log st.verts.length) ≤
        (fastCut st hv).toOuterMeasure {Y | cutSize st.edges Y = k} := by
  refine ⟨fun st hv k hmin X hk => ?_, fun st hv k d hmin hd => ?_, iterate_fastCutTarget_lt,
    Real.log 2 / 20, div_pos (Real.log_pos (by norm_num)) (by norm_num), fun st hv k hmin => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [(PMF.toOuterMeasure_apply_eq_one_iff (contractTo (fastCutTarget st.verts.length) st)
        {o | X ∘ o.2 = X}).2 fun o ho => comp_eq_of_cutSize_eq_zero X _ st o ho hk]
      exact ENNReal.half_le_self
    · exact half_le_survive hv hmin hk1 hk
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [fastCut_eq_one_of_zero hv hmin]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      exact ENNReal.ofReal_le_one.2 ((div_le_one (by positivity)).2 (by linarith))
    · exact (fastCut_ge hk1 d st hv hmin hd).trans (fastCut_le_eq hv hmin)
  · obtain ⟨X, hX, -⟩ := hmin.1
    have hn := two_le_length_of_isCut hX
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [fastCut_eq_one_of_zero hv hmin]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogn : Real.log 2 ≤ Real.log st.verts.length :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      exact ENNReal.ofReal_le_one.2 ((div_le_one (hlog2.trans_le hlogn)).2 (by linarith))
    · refine le_trans (ENNReal.ofReal_le_ofReal (log_bound hn)) ?_
      exact (fastCut_ge hk1 _ st hv hmin (iterate_fastCutTarget_lt _)).trans
        (fastCut_le_eq hv hmin)

end Cslib.Algorithms.Lean.Karger
