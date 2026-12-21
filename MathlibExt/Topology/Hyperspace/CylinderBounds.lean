/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Uniform shrinking of cylinders for compact families of maps -/

public noncomputable section

open Set Function Filter Metric TopologicalSpace Topology

namespace CompactCylinders

variable {X : Type*}

/-- **Outer-first prefix of an address.**

For a sequence of self-maps, the prefix of length $k$ is the composition of the first $k$
letters, with the first letter outermost. The empty prefix is the identity.

Source: The address notation is defined here. A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, p. 2, use the stream space; their forward chains compose the letters
in the other order. -/
@[expose]
def word (w : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k+1 => w 0 ∘ word (fun i ↦ w (i+1)) k

variable [MetricSpace X] [CompactSpace X] [Nonempty X]
local notation "Maps" => NonemptyCompacts C(X, X)
local notation "W(" w ")" => (fun i ↦ ContinuousMap.toFun (Subtype.val (w i)))

omit [Nonempty X] in
private lemma eval_cont (F : Maps) (k : ℕ) :
    Continuous (fun p : (ℕ → F) × X ↦ word W(p.1) k p.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    change Continuous (fun p : (ℕ → F) × X ↦ ((p.1 0).val) (word W(fun i ↦ p.1 (i+1)) k p.2))
    have htail : Continuous (fun p : (ℕ → F) × X ↦ word W(fun i ↦ p.1 (i+1)) k p.2) := by
      have hc : Continuous (fun p : (ℕ → F) × X ↦ ((fun i : ℕ ↦ p.1 (i+1)), p.2)) := by fun_prop
      exact ih.comp hc
    fun_prop

private def delta (F : Maps) (k : ℕ) (p : (ℕ → F) × X × X) :=
  dist (word W(p.1) k p.2.1) (word W(p.1) k p.2.2)

private lemma attained (F : Maps) (k : ℕ) : ∃ p, ∀ q, delta F k q ≤ delta F k p := by
  have hc : Continuous (delta F k) := ((eval_cont F k).comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).dist ((eval_cont F k).comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd)))
  obtain ⟨p,_,h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨p, fun q ↦ h (mem_univ q)⟩

/-- **Maximum diameter of a word image at a fixed depth.**

For a nonempty compact family $F$ of continuous self-maps of a nonempty compact metric space,
$D_k$ is the supremum of the distances between two points with the same prefix of length $k$,
allowing all addresses in $F$ and both starting points. This is a maximum.

Source: Word-diameter quantity defined here in the compact family setting of A. Arbieto and
A. Trilles, [*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3. -/
@[expose]
def width (F : Maps) (k : ℕ) : ℝ := sSup (range fun p : (ℕ → F) × X × X ↦
  dist (word W(p.1) k p.2.1) (word W(p.1) k p.2.2))

private lemma width_max (F : Maps) (k : ℕ) : ∃ p, delta F k p = width F k ∧
    ∀ q, delta F k q ≤ width F k := by
  obtain ⟨p,h⟩ := attained F k
  have hg : IsGreatest (range (delta F k)) (delta F k p) := by
    refine ⟨mem_range_self p, ?_⟩; rintro _ ⟨q,rfl⟩; exact h q
  have he : width F k = delta F k p := hg.csSup_eq
  exact ⟨p, he.symm, he ▸ h⟩

/-- **Two seeds after a common prefix.**

For every address in a compact family of continuous maps on a nonempty compact metric space,
the distance between the images of any two seeds under the length-$k$ prefix is at most $D_k$.
Some address and two seeds attain equality. No decrease of distances is required here.

Source: Extreme-value application in the compact parameter space of A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3; the word estimate is derived here. -/
theorem prefix_bound (F : Maps) (k : ℕ) :
    (∀ (w : ℕ → F) (x y : X), dist (word W(w) k x) (word W(w) k y) ≤ width F k) ∧
    ∃ (w : ℕ → F) (x y : X), dist (word W(w) k x) (word W(w) k y) = width F k := by
  obtain ⟨⟨w,x,y⟩,he,h⟩ := width_max F k; exact ⟨fun v a b ↦ h (v,a,b),w,x,y,he⟩

omit [CompactSpace X] [Nonempty X] in
private lemma nonexp {F : Maps} (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y)
    (f : F) (x y : X) : dist (f.val x) (f.val y) ≤ dist x y := by
  rcases eq_or_ne x y with rfl | hn; · simp
  exact (h f.val f.prop x y hn).le

omit [Nonempty X] in
private lemma gap (F : Maps) (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y)
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ (f : F) (x y : X), ε ≤ dist x y →
      dist (f.val x) (f.val y) ≤ dist x y - δ := by
  let K := {p : F × X × X | ε ≤ dist p.2.1 p.2.2}
  let gain (p : F × X × X) := dist p.2.1 p.2.2 - dist (p.1.val p.2.1) (p.1.val p.2.2)
  have hK : IsClosed K := isClosed_le continuous_const (by fun_prop)
  have hg : Continuous gain := by dsimp [gain]; fun_prop
  rcases K.eq_empty_or_nonempty with h0 | hn
  · exact ⟨1,one_pos,fun f x y hxy ↦ (notMem_empty (f,x,y) (h0 ▸ (show (f,x,y) ∈ K from hxy))).elim⟩
  obtain ⟨p,hp,hm⟩ := hK.isCompact.exists_isMinOn hn hg.continuousOn
  have hh := h p.1.val p.1.prop p.2.1 p.2.2 (dist_pos.mp (he.trans_le hp))
  exact ⟨gain p,sub_pos.mpr hh,fun f x y hxy ↦ by
    have := hm (show (f,x,y) ∈ K from hxy); dsimp [gain] at this ⊢; linarith⟩

/-- **Uniform shrinking of all words without a common contraction factor.**

Suppose every map in a nonempty compact family of continuous self-maps of a nonempty compact
metric space strictly decreases the distance between any two distinct points. The maximum
diameter $D_k$ of all length-$k$ word images tends to zero, uniformly over words and seeds.
There need not be a Lipschitz constant below one valid even for a single letter.

Source: Derived here in the compact-family framework of A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3. Viro et al., *Elementary Topology: Problem Textbook*, §17,
Problem 17.22, p. 96, asks only about a fixed point for one map. -/
theorem shrinking (F : Maps) (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    Tendsto (width F) atTop (𝓝 0) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let w : ℕ → F := fun _ ↦ Classical.ofNonempty
  have pos (k) : 0 ≤ width F k := dist_nonneg.trans ((prefix_bound F k).1 w x x)
  apply Metric.tendsto_atTop.mpr; intro ε he
  obtain ⟨δ,hd,hgap⟩ := gap F h (half_pos he)
  have step (k) : width F (k+1) ≤ max (ε/2) (width F k - δ) := by
    obtain ⟨v,a,b,eq⟩ := (prefix_bound F (k+1)).2
    let u := fun i ↦ v (i+1)
    let s := word W(u) k a; let t := word W(u) k b
    change dist ((v 0).val s) ((v 0).val t) = _ at eq
    rw [← eq]; by_cases hh : ε/2 ≤ dist s t
    · exact (hgap (v 0) s t hh).trans <| le_max_of_le_right
        (sub_le_sub_right ((prefix_bound F k).1 u a b) δ)
    · exact (nonexp h (v 0) s t).trans (le_max_of_le_left (le_of_not_ge hh))
  have bound (k : ℕ) : width F k ≤ max (ε/2) (width F 0 - k*δ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (step k).trans; apply max_le (le_max_left ..)
      rcases le_total (ε/2) (width F 0 - k*δ) with ht | ht
      · rw [max_eq_right ht] at ih; apply le_max_of_le_right; push_cast; linarith
      · rw [max_eq_left ht] at ih; apply le_max_of_le_left; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (width F 0 / δ)
  refine ⟨N,fun n hn ↦ ?_⟩; rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos n)]
  have hh := (div_lt_iff₀ hd).mp (hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn))
  exact (bound n).trans_lt (max_lt (half_lt_self he) (by linarith))

omit [MetricSpace X] [CompactSpace X] [Nonempty X] in
private lemma extend_word (w : ℕ → X → X) (k : ℕ) (x : X) :
    word w (k+1) x = word w k (w k x) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact congrArg (w 0) (ih (fun i ↦ w (i+1)))

/-- **Continuous addresses for the shrinking cylinders.**

For a nonempty compact family $F$ of strictly distance-decreasing self-maps on a nonempty
compact metric space there is a continuous address map on the stream space $F^{\mathbb N}$.
Its value lies in every prefix image of the whole space and is the only point with that
property. Applying the first letter to the address of the tail gives the original address.
Every seed after a length-$k$ prefix is within $D_k$ of the address.

Source: The compact-parameter stream space is described by A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3. The quantitative seed estimate for outer-first prefixes is
derived here. -/
theorem coding (F : Maps) (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ a : C(ℕ → F, X), (∀ (w : ℕ → F) z, (∀ k, z ∈ range (word W(w) k)) ↔ z = a w) ∧
      (∀ w : ℕ → F, a w = (w 0).val (a (fun i ↦ w (i+1)))) ∧
      ∀ (w : ℕ → F) k x, dist (word W(w) k x) (a w) ≤ width F k := by
  classical
  have ex (w : ℕ → F) : (⋂ k, range (word W(w) k)).Nonempty := by
    have hc (k : ℕ) : IsCompact (range (word W(w) k)) := isCompact_range
      ((eval_cont F k).comp (continuous_const.prodMk continuous_id))
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro k; rintro _ ⟨x,rfl⟩; exact ⟨(w k).val x, (extend_word _ _ _).symm⟩
    · exact fun _ ↦ range_nonempty _
    · exact hc 0
    · exact fun k ↦ (hc k).isClosed
  choose a ha using ex
  have mem (w : ℕ → F) (k : ℕ) := mem_iInter.mp (ha w) k
  have bound (w : ℕ → F) (k : ℕ) (x : X) : dist (word W(w) k x) (a w) ≤ width F k := by
    obtain ⟨y,hy⟩ := mem w k; rw [← hy]; exact (prefix_bound F k).1 w x y
  let x : X := Classical.ofNonempty
  have conv : TendstoUniformly (fun k (w : ℕ → F) ↦ word W(w) k x) a atTop := by
    apply Metric.tendstoUniformly_iff.mpr; intro ε he
    filter_upwards [(shrinking F h).eventually (gt_mem_nhds he)] with k hk w
    rw [dist_comm]; exact (bound w k x).trans_lt hk
  have uniq (w : ℕ → F) (z : X) : (∀ k, z ∈ range (word W(w) k)) ↔ z = a w := by
    refine ⟨fun hz ↦ ?_, fun eq k ↦ eq ▸ mem w k⟩
    apply dist_le_zero.mp; apply le_of_tendsto_of_tendsto' tendsto_const_nhds (shrinking F h)
    intro k; obtain ⟨t,ht⟩ := hz k; rw [← ht]; exact bound w k t
  refine ⟨⟨a,conv.continuous (.of_forall fun k ↦ (eval_cont F k).comp
    (continuous_id.prodMk (continuous_const (y := x))))⟩,uniq,?_,bound⟩
  intro w; symm; apply (uniq _ _).mp; intro k; cases k with
  | zero => exact ⟨_,rfl⟩
  | succ k => obtain ⟨y,hy⟩ := mem (fun i ↦ w (i+1)) k; exact ⟨y,congrArg (w 0).val hy⟩

end CompactCylinders
