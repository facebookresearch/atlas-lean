/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.DenseFlow

/-!
# Rerooting the Cavender–Farris–Neyman law

The edge law is symmetric and composes along a path (`edgeStep a` then `edgeStep b` is
`edgeStep (a + b)`), and the uniform law is stationary. Hence the leaf law does not depend on
where the tree is rooted: moving the root edge one step into a subtree, or rooting at a point
inside the root edge, gives the same leaf law.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution RTreeU

-- The flip probability of an edge of nonnegative weight lies in `[0, 1/2)`.
theorem cfnFlip_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ cfnFlip w := by
  unfold cfnFlip
  have : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

-- The edge law is symmetric in its two states.
theorem edgeStep_symm {w : ℝ} (hw : 0 ≤ w) (b c : Bool) : edgeStep w b c = edgeStep w c b := by
  rw [edgeStep_apply hw, edgeStep_apply hw]
  by_cases h : c = b
  · subst h; rfl
  · have h' : b ≠ c := fun h'' => h h''.symm
    simp [h, h']

-- The edge laws compose along a path.
theorem edgeStep_bind {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Bool) :
    (edgeStep a c).bind (edgeStep b) = edgeStep (a + b) c := by
  ext d
  have h0a := cfnFlip_nonneg ha
  have h0b := cfnFlip_nonneg hb
  have h1a : cfnFlip a ≤ 1 := (cfnFlip_lt_half a).le.trans (by norm_num)
  have h1b : cfnFlip b ≤ 1 := (cfnFlip_lt_half b).le.trans (by norm_num)
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [edgeStep_apply ha, edgeStep_apply hb, edgeStep_apply (add_nonneg ha hb)]
  have key : (1 - cfnFlip a) * (1 - cfnFlip b) + cfnFlip a * cfnFlip b =
      1 - cfnFlip (a + b) := by
    simp only [cfnFlip, neg_add, Real.exp_add]; ring
  have key2 : (1 - cfnFlip a) * cfnFlip b + cfnFlip a * (1 - cfnFlip b) = cfnFlip (a + b) := by
    simp only [cfnFlip, neg_add, Real.exp_add]; ring
  have hnn : 0 ≤ 1 - cfnFlip a := by linarith
  have hnn' : 0 ≤ 1 - cfnFlip b := by linarith
  cases c <;> cases d <;>
    simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, ← ENNReal.ofReal_mul,
      h0a, h0b, hnn, hnn', ← ENNReal.ofReal_add, mul_nonneg] <;>
    congr 1 <;> first | linear_combination key | linear_combination key2

/-! ### Moments of the law of a tree with unary vertices -/

variable {X : Type*} [DecidableEq X]

-- The edges of a rooted tree with unary vertices, each recorded as the set of labels below it
-- with its length.
def edgesU : RTreeU X → List (Finset X × ℝ)
  | .leaf _ => []
  | .unary w s => (s.labels.toFinset, w) :: edgesU s
  | .node a l b r => (l.labels.toFinset, a) :: (r.labels.toFinset, b) :: (edgesU l ++ edgesU r)

theorem edgesU_sides_subset {t : RTreeU X} : ∀ e ∈ edgesU t, e.1 ⊆ t.labels.toFinset := by
  induction t with
  | leaf _ => simp [edgesU]
  | unary w s ih =>
    intro e he
    simp only [edgesU, List.mem_cons] at he
    rw [labels_unary]
    rcases he with rfl | he
    · exact le_rfl
    · exact ih e he
  | node a l b r ihl ihr =>
    intro e he
    simp only [edgesU, List.mem_cons, List.mem_append] at he
    rw [labels_node, List.toFinset_append]
    rcases he with rfl | rfl | he | he
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact (ihl e he).trans Finset.subset_union_left
    · exact (ihr e he).trans Finset.subset_union_right

theorem chi_combine_labels {L : List X} {A : Finset X} (fl fr : X → Bool) (Al Ar : Finset X)
    (hAl : Al = A.filter (· ∈ L)) (hAr : Ar = A.filter (· ∉ L)) :
    chi A (fun x => if x ∈ L then fl x else fr x) = chi Al fl * chi Ar fr := by
  refine chi_combine A Al Ar (fun i hi => ?_) (fun i hi => ?_) ?_ ?_ fl fr
  · rw [hAl] at hi; exact (Finset.mem_filter.mp hi).2
  · rw [hAr] at hi; exact (Finset.mem_filter.mp hi).2
  · rw [hAl, hAr, Finset.filter_union_filter_not_eq]
  · rw [hAl, hAr]; exact Finset.disjoint_filter_filter_not _ _ _

/- **Moments of the law of a rooted tree** with unary vertices, nonnegative branch lengths and
distinct labels: for `A` a set of its labels and root state `c`,
`E[∏_{i ∈ A} σ_i] = spin(c)^{|A|} exp(-∑ w_e)` over the edges whose set of labels below meets
`A` oddly. -/
theorem pmfExp_lawU_chi [Fintype X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w)
    (hnd : t.labels.Nodup) (A : Finset X) (hA : A ⊆ t.labels.toFinset) (c : Bool) :
    pmfExp (t.law c) (chi A) = spin c ^ A.card * Real.exp (-oddW (edgesU t) A) := by
  induction t generalizing A c with
  | leaf y =>
    simp only [RTreeU.law, pmfExp_pure, chi, Finset.prod_const, edgesU, oddW, List.map_nil,
      List.sum_nil, neg_zero, Real.exp_zero, mul_one]
  | unary w s ih =>
    simp only [RTreeU.lengths, List.mem_cons] at ht
    have hw : 0 ≤ w := ht w (Or.inl rfl)
    have hts : ∀ v ∈ s.lengths, 0 ≤ v := fun v hv => ht v (Or.inr hv)
    rw [labels_unary] at hnd hA
    simp only [RTreeU.law, pmfExp_bind, ih hts hnd A hA]
    have he := pmfExp_edgeStep_spin_pow hw c A.card
    simp only [pmfExp] at he
    simp only [sum_toReal_mul_right', he, edgesU, oddW_cons,
      Finset.inter_eq_left.mpr hA, neg_add, Real.exp_add]
    split_ifs <;> (try simp only [neg_zero, Real.exp_zero]) <;> ring
  | node a l b r ihl ihr =>
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ l.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ r.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [labels_node, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    rw [labels_node, List.toFinset_append] at hA
    set Al := A.filter (· ∈ l.labels)
    set Ar := A.filter (· ∉ l.labels)
    have hAl : Al = A ∩ l.labels.toFinset := by ext x; simp [Al]
    have hAr : Ar = A ∩ r.labels.toFinset := by
      ext x
      simp only [Ar, Finset.mem_filter, Finset.mem_inter, List.mem_toFinset]
      constructor
      · rintro ⟨hx, hxl⟩
        refine ⟨hx, ?_⟩
        rcases Finset.mem_union.mp (hA hx) with h | h
        · exact absurd (List.mem_toFinset.mp h) hxl
        · exact List.mem_toFinset.mp h
      · rintro ⟨hx, hxr⟩; exact ⟨hx, fun h => hdisj _ h _ hxr rfl⟩
    have hAd : Disjoint Al Ar := Finset.disjoint_filter_filter_not _ _ _
    have hcard : A.card = Al.card + Ar.card := by
      rw [← Finset.card_union_of_disjoint hAd, Finset.filter_union_filter_not_eq]
    have hcomb : ∀ fl fr : X → Bool,
        chi A (fun x => if x ∈ l.labels then fl x else fr x) = chi Al fl * chi Ar fr :=
      fun fl fr => chi_combine_labels fl fr Al Ar rfl rfl
    have hl := fun c => ihl htl hndl Al (by rw [hAl]; exact Finset.inter_subset_right) c
    have hr := fun c => ihr htr hndr Ar (by rw [hAr]; exact Finset.inter_subset_right) c
    simp only [pmfExp] at hl hr
    simp only [RTreeU.law, pmfExp_bind, pmfExp_pure, hcomb]
    simp only [sum_toReal_mul_right', sum_toReal_mul_left', hl, hr]
    have hel := pmfExp_edgeStep_spin_pow ha c Al.card
    have her := pmfExp_edgeStep_spin_pow hb c Ar.card
    simp only [pmfExp] at hel her
    rw [hel, her]
    have hW : oddW (edgesU (.node a l b r)) A = (if Odd Al.card then a else 0) +
        ((if Odd Ar.card then b else 0) + (oddW (edgesU l) Al + oddW (edgesU r) Ar)) := by
      simp only [edgesU, oddW_cons, oddW_append]
      rw [oddW_inter (edgesU_sides_subset (t := l)), oddW_inter (edgesU_sides_subset (t := r)),
        ← hAl, ← hAr]
    rw [hW, hcard, pow_add]
    simp only [neg_add, Real.exp_add]
    split_ifs <;> (try simp only [neg_zero, Real.exp_zero]) <;> ring

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
