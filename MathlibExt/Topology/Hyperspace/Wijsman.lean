/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Pointwise distances and the Fell convergence tests -/

public noncomputable section

open Set Filter Metric TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Wijsman

local notation "Fell(" X ")" => TopologicalSpace.generateFrom
  (Set.union (Set.ofPred (fun S ↦ ∃ K : Set X, IsCompact K ∧
    S = Set.ofPred (fun F : Closeds X ↦ Disjoint (F : Set X) K)))
   (Set.ofPred (fun S ↦ ∃ U : Set X, IsOpen U ∧
    S = Set.ofPred (fun F : Closeds X ↦ Set.Nonempty (Set.inter (F : Set X) U)))))

/-- **Pointwise distance topology including the empty closed set.**

On the closed subsets of a metric space take the initial topology of all extended distance
functions $F\mapsto d(x,F)$, one for each $x$. Give the empty set distance $+\infty$ at every
point. On nonempty closed sets these are just the usual finite distances.

Source: J. Cao and H. J. K. Junnila, [*Hereditarily normal Wijsman hyperspaces are
metrizable*](https://arxiv.org/pdf/1211.0043v1), arXiv:1211.0043v1 (2012), §1, p. 1, define
the classical topology on **nonempty** closed sets. The empty-set convention here uses Mathlib's
`infEDist`. -/
@[expose, instance_reducible]
def topology (X : Type*) [MetricSpace X] : TopologicalSpace (Closeds X) :=
  .induced (fun (F : Closeds X) (x : X) ↦ infEDist x (F : Set X)) inferInstance

variable {X : Type*} [MetricSpace X] {ι : Type*} {l : Filter ι} {s : ι → Closeds X} {F : Closeds X}

private lemma pointwise : Tendsto s l (@nhds _ (topology X) F) ↔
    ∀ x, Tendsto (fun i ↦ infEDist x (s i : Set X)) l (𝓝 (infEDist x (F : Set X))) := by
  rw [topology, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; rfl

private lemma hit_miss : Tendsto s l (@nhds _ Fell(X) F) ↔
    (∀ K : Set X, IsCompact K → Disjoint (F : Set X) K → ∀ᶠ i in l, Disjoint (s i : Set X) K) ∧
    ∀ U : Set X, IsOpen U → ((F : Set X) ∩ U).Nonempty →
      ∀ᶠ i in l, ((s i : Set X) ∩ U).Nonempty := by
  rw [tendsto_nhds_generateFrom_iff]; constructor
  · intro h; exact ⟨fun K hK hd ↦ h _ (.inl ⟨K,hK,rfl⟩) hd,
      fun U hU hm ↦ h _ (.inr ⟨U,hU,rfl⟩) hm⟩
  · rintro ⟨hK,hU⟩ _ (⟨K,hc,rfl⟩ | ⟨U,ho,rfl⟩); exacts [hK K hc,hU U ho]

private lemma to_fell (h : Tendsto s l (@nhds _ (topology X) F)) :
    Tendsto s l (@nhds _ Fell(X) F) := by
  have hp := pointwise.mp h; apply hit_miss.mpr; constructor
  · intro K hc hd; classical
    have pos (x : K) : 0 < infEDist x.val (F : Set X) := by
      rw [infEDist_pos_iff_notMem_closure,F.isClosed.closure_eq]
      exact fun hx ↦ disjoint_left.mp hd hx x.prop
    choose r h0 hr using fun x : K ↦ ENNReal.lt_iff_exists_nnreal_btwn.mp (pos x)
    obtain ⟨J,hJ⟩ := hc.elim_finite_subcover (fun x : K ↦ Metric.eball x.val (r x))
      (fun _ ↦ Metric.isOpen_eball) (fun x hx ↦
        mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_eball_self (h0 _)⟩)
    filter_upwards [(eventually_all_finite J.finite_toSet).mpr (fun x _ ↦ (hp x.val).eventually
      (lt_mem_nhds (hr x)))] with i hi
    apply disjoint_left.mpr; intro y hy hk
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (hJ hk)
    have he : edist x.val y < r x := by
      simpa only [Metric.mem_eball, edist_comm y x.val] using hy'
    exact (hi x hx).not_ge ((infEDist_le_edist_of_mem hy).trans he.le)
  · rintro U ho ⟨x,hx,hu⟩; obtain ⟨r,hr,sub⟩ := EMetric.mem_nhds_iff.mp (ho.mem_nhds hu)
    have ht := (hp x).eventually (gt_mem_nhds (show infEDist x (F : Set X) < r by
      rw [infEDist_zero_of_mem hx]; exact hr))
    filter_upwards [ht] with i hi; obtain ⟨y,hy,he⟩ := infEDist_lt_iff.mp hi
    exact ⟨y,hy,sub (by simpa only [Metric.mem_eball, edist_comm y x] using he)⟩

private lemma to_dist (h : Tendsto s l (@nhds _ Fell(X) F)) (x : X)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < infEDist x (F : Set X) → IsCompact (closedBall x (r : ℝ))) :
    Tendsto (fun i ↦ infEDist x (s i : Set X)) l (𝓝 (infEDist x (F : Set X))) := by
  obtain ⟨miss,hit⟩ := hit_miss.mp h
  apply tendsto_order.mpr; constructor
  · intro a ha; obtain ⟨r,har,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    have eq : closedBall x (r : ℝ) = Metric.closedEBall x (r : ℝ≥0∞) := by ext; simp
    have hd := (disjoint_closedEBall_of_lt_infEDist hr).symm
    rw [← eq] at hd
    filter_upwards [miss _ (hc _ hr) hd] with i hi
    apply har.trans_le; apply le_infEDist.mpr; intro y hy
    have hn := fun hm ↦ disjoint_left.mp hi hy hm
    rw [eq] at hn
    exact le_of_lt (lt_of_not_ge (show ¬ edist x y ≤ r by simpa [nndist_comm y x] using hn))
  · intro a ha; obtain ⟨y,hy,he⟩ := infEDist_lt_iff.mp ha
    have hb : y ∈ Metric.eball x a := by simpa [Metric.mem_eball,edist_comm] using he
    filter_upwards [hit _ Metric.isOpen_eball ⟨y,hy,hb⟩] with i hi
    obtain ⟨z,hz,hb'⟩ := hi
    exact (infEDist_le_edist_of_mem hz).trans_lt (by simpa [Metric.mem_eball,edist_comm] using hb')

private lemma escape {K : Set X} (hK : IsClosed K) (hn : ¬ IsCompact K) :
    ∃ u : ℕ → X, (∀ n, u n ∈ K) ∧ Tendsto u atTop (cocompact X) := by
  rw [isCompact_iff_isSeqCompact] at hn
  unfold IsSeqCompact at hn; push Not at hn
  obtain ⟨u,hu,h⟩ := hn; refine ⟨u,hu,?_⟩
  apply (hasBasis_cocompact.tendsto_right_iff).mpr; intro C hc
  by_contra! he
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.isSeqCompact.subseq_of_frequently_in
    (by simpa using he : ∃ᶠ n in atTop, u n ∈ C)
  exact h z (hK.mem_of_tendsto hz (.of_forall fun n ↦ hu (φ n))) φ hφ hz

private lemma add_point (u : ℕ → X) (hu : Tendsto u atTop (cocompact X)) (F : Closeds X) :
    Tendsto (fun n ↦ F ⊔ {u n}) atTop (@nhds _ Fell(X) F) := by
  apply hit_miss.mpr; constructor
  · intro K hc hd
    filter_upwards [hu.eventually (hc.compl_mem_cocompact)] with n hn
    exact disjoint_union_left.mpr ⟨hd,by simpa using hn⟩
  · rintro U _ ⟨x,hx,hu'⟩; exact .of_forall fun n ↦ ⟨x,Or.inl hx,hu'⟩

private lemma ball_test {x : X} {F : Closeds X} (r : ℝ≥0) (hr : (r : ℝ≥0∞) < infEDist x (F : Set X))
    (test : ∀ u : ℕ → X, Tendsto u atTop (cocompact X) →
      Tendsto (fun n ↦ infEDist x ((F ⊔ {u n} : Closeds X) : Set X)) atTop
        (𝓝 (infEDist x (F : Set X)))) : IsCompact (closedBall x (r : ℝ)) := by
  by_contra hn; obtain ⟨u,hu,he⟩ := escape isClosed_closedBall hn
  obtain ⟨n,h⟩ := ((test u he).eventually (lt_mem_nhds hr)).exists
  have hb := infEDist_le_edist_of_mem (x := x)
    (show u n ∈ ((F ⊔ {u n} : Closeds X) : Set X) from Or.inr rfl)
  exact h.not_ge (hb.trans (by rw [edist_comm]; exact_mod_cast (mem_closedBall.mp (hu n))))

/-- **The Fell topology is coarser than pointwise extended distance.**

On all closed subsets of a metric space, pointwise convergence of the extended distance
functions implies the Fell hit-open and miss-compact convergence tests, including at the
empty set. The assertion holds for arbitrary filters.

Source: J. Cao and H. J. K. Junnila, [*Hereditarily normal Wijsman hyperspaces are
metrizable*](https://arxiv.org/pdf/1211.0043v1), arXiv:1211.0043v1 (2012), §2, p. 2, state the
comparison for nonempty closed sets. The formulation including the empty set is derived here. -/
theorem finer : topology X ≤ Fell(X) := by
  apply le_of_nhds_le_nhds; intro A
  simpa only [comap_id] using (to_fell (s := id) (F := A) tendsto_id).le_comap

/-- **Local compact-ball criterion for one distance coordinate.**

Fix a closed set $F$ in a metric space and a point $x$. The extended distance at $x$ is
Fell-continuous at $F$ if and only if every closed ball about $x$ of finite radius strictly
below $d(x,F)$ is compact. Equivalently it suffices to test the sets $F\cup\{u_n\}$ for
sequences $u_n$ eventually outside each compact set.

Source: Derived here for the distance functionals described by J. Cao and H. J. K. Junnila,
[*Hereditarily normal Wijsman hyperspaces are metrizable*](https://arxiv.org/pdf/1211.0043v1),
arXiv:1211.0043v1 (2012), §1, p. 1. The pointwise compact-ball and insertion tests are not
attributed to that paper. -/
theorem coordinate_test (F : Closeds X) (x : X) :
    let C := ∀ r : ℝ≥0, (r : ℝ≥0∞) < infEDist x (F : Set X) → IsCompact (closedBall x (r : ℝ))
    (Tendsto (fun A : Closeds X ↦ infEDist x (A : Set X)) (@nhds _ Fell(X) F)
      (𝓝 (infEDist x (F : Set X))) ↔ C) ∧
    ((∀ u : ℕ → X, Tendsto u atTop (cocompact X) →
      Tendsto (fun n ↦ infEDist x ((F ⊔ {u n} : Closeds X) : Set X)) atTop
        (𝓝 (infEDist x (F : Set X)))) ↔ C) := by
  dsimp only
  have fromBalls := fun hc ↦ to_dist (s := id) (F := F) tendsto_id x hc
  have seq_of_cont := fun (ht : Tendsto (fun A : Closeds X ↦ infEDist x (A : Set X))
      (@nhds _ Fell(X) F) (𝓝 (infEDist x (F : Set X)))) (u : ℕ → X)
      (hu : Tendsto u atTop (cocompact X)) ↦
    ht.comp (add_point u hu F)
  exact ⟨⟨fun ht r hr ↦ ball_test r hr (seq_of_cont ht),fromBalls⟩,
    ⟨fun ht r hr ↦ ball_test r hr ht,fun hc ↦ seq_of_cont (fromBalls hc)⟩⟩

/-- **Agreement of Fell and Wijsman neighborhoods at a closed set.**

The two neighborhood filters agree at $F$ exactly when, for every center $x$, all finite
closed balls about $x$ of radius strictly below $d(x,F)$ are compact. Agreement can also
be tested solely by Wijsman convergence to $F$ of all insertions $F\cup\{u_n\}$ along
sequences escaping every compact subset. These insertions always converge to $F$ in the
Fell topology. No countability assumption on the hyperspace is needed.

Source: Derived here from the local tests for the distance coordinates. For the classical
comparison on nonempty sets see J. Cao and H. J. K. Junnila, [*Hereditarily normal Wijsman
hyperspaces are metrizable*](https://arxiv.org/pdf/1211.0043v1), arXiv:1211.0043v1 (2012), §2,
p. 2. -/
theorem local_test (F : Closeds X) :
    let E := @nhds _ Fell(X) F = @nhds _ (topology X) F
    (E ↔ ∀ (x : X) (r : ℝ≥0), (r : ℝ≥0∞) < infEDist x (F : Set X) →
      IsCompact (closedBall x (r : ℝ))) ∧
    (E ↔ ∀ u : ℕ → X, Tendsto u atTop (cocompact X) →
      Tendsto (fun n ↦ F ⊔ {u n}) atTop (@nhds _ (topology X) F)) ∧
    ∀ u : ℕ → X, Tendsto u atTop (cocompact X) →
      Tendsto (fun n ↦ F ⊔ {u n}) atTop (@nhds _ Fell(X) F) := by
  dsimp only
  have eqball : (@nhds _ Fell(X) F = @nhds _ (topology X) F) ↔
      ∀ (x : X) (r : ℝ≥0), (r : ℝ≥0∞) < infEDist x (F : Set X) → IsCompact (closedBall x r) := by
    rw [le_antisymm_iff]; constructor
    · intro e x; apply (coordinate_test F x).1.mp
      exact (pointwise.mp (show Tendsto id _ _ from tendsto_id.mono_right e.1)) x
    · intro h; refine ⟨?_,nhds_mono finer⟩
      have ht := (pointwise (s := id) (F := F)).mpr (fun x ↦ (coordinate_test F x).1.mpr (h x))
      simpa only [comap_id] using ht.le_comap
  refine ⟨eqball,⟨fun he u hu ↦ he ▸ add_point u hu F,fun h ↦ eqball.mpr ?_⟩,
    fun u hu ↦ add_point u hu F⟩
  intro x; exact (coordinate_test F x).2.mp fun u hu ↦ pointwise.mp (h u hu) x

/-- **Agreement at the empty set detects properness.**

For a metric space the Fell and extended Wijsman topologies on all closed subsets are equal
if and only if they have the same neighborhoods at the empty set, and this is equivalent
to properness: every finite closed ball is compact. Empty phase spaces are included.

Source: Derived here with the convention $d(x,\varnothing)=+\infty$. The nonempty-set convention
in J. Cao and H. J. K. Junnila, [*Hereditarily normal Wijsman hyperspaces are
metrizable*](https://arxiv.org/pdf/1211.0043v1), arXiv:1211.0043v1 (2012), §1, p. 1, does not
include this test. -/
theorem proper_iff : (Fell(X) = topology X ↔ ProperSpace X) ∧
    (@nhds _ Fell(X) (⊥ : Closeds X) = @nhds _ (topology X) ⊥ ↔ ProperSpace X) := by
  have p : @nhds _ Fell(X) (⊥ : Closeds X) = @nhds _ (topology X) ⊥ → ProperSpace X := by
    intro he; apply ProperSpace.of_isCompact_closedBall_of_le 0; intro x r hr
    exact (local_test ⊥).1.mp he x ⟨r,hr⟩ (by
      simpa only [Closeds.coe_bot, infEDist_empty] using ENNReal.coe_lt_top (r := ⟨r,hr⟩))
  have e (h : ProperSpace X) : Fell(X) = topology X := by
    apply ext_iff_nhds.mpr; intro F; apply (local_test F).1.mpr
    exact fun x r _ ↦ isCompact_closedBall x r
  exact ⟨⟨fun h ↦ p (congrArg (fun t ↦ @nhds _ t (⊥ : Closeds X)) h),e⟩,
    ⟨p,fun h ↦ congrArg (fun t ↦ @nhds _ t (⊥ : Closeds X)) (e h)⟩⟩

local notation "NonemptyPart(" X ")" => {F : Closeds X // Set.Nonempty (F : Set X)}

private lemma range_mem (F : NonemptyPart(X)) :
    range (Subtype.val : NonemptyPart(X) → Closeds X) ∈ @nhds _ Fell(X) F.val := by
  have ht := (hit_miss.mp (show Tendsto id (@nhds _ Fell(X) F.val) _ from tendsto_id)).2
    univ isOpen_univ (by simpa using F.prop)
  filter_upwards [ht] with G hG; exact ⟨⟨G,by simpa using hG⟩,rfl⟩

/-- **The nice-closed-balls criterion on nonempty closed sets.**

On the subspace of nonempty closed subsets of a metric space, the Fell and Wijsman topologies
coincide if and only if each closed ball different from the whole space is compact. The
whole space can itself be a noncompact closed ball. Thus this criterion on the nonempty
subspace does not demand properness of the ambient metric.

Source: Ľ. Holá, [*Embeddings in the Fell and Wijsman
topologies*](https://arxiv.org/pdf/1508.06441v2), arXiv:1508.06441v2 (2015), §3, p. 4, defines nice
closed balls and gives the direction that nice closed balls make the Fell and Wijsman topologies
agree, crediting it to G. Beer, *Topologies on Closed and Closed Convex Sets*, Kluwer, 1993 (not
read; unverified). The converse direction is derived here. J. Cao and H. J. K. Junnila,
[*Hereditarily normal Wijsman hyperspaces are metrizable*](https://arxiv.org/pdf/1211.0043v1),
arXiv:1211.0043v1 (2012), §1, p. 1 and §2, p. 2, give the nonempty-set convention and the general
topology comparison; these passages are not cited as a proof of the equality criterion. -/
theorem nice_balls_iff :
    induced (Subtype.val : NonemptyPart(X) → Closeds X) Fell(X) = induced Subtype.val (topology X) ↔
      ∀ (x : X) (r : ℝ), closedBall x r ≠ univ → IsCompact (closedBall x r) := by
  let v := (Subtype.val : NonemptyPart(X) → Closeds X)
  constructor
  · intro e x r hn
    obtain hr | hr := lt_or_ge r 0; · simpa only [closedBall_eq_empty.mpr hr] using isCompact_empty
    obtain ⟨y,hy⟩ : ∃ y, y ∉ closedBall x r := by simpa [eq_univ_iff_forall] using hn
    let F : NonemptyPart(X) := ⟨{y},singleton_nonempty y⟩
    have localEq := congrArg (fun t ↦ @nhds _ t F) e
    simp only [@nhds_induced _ _ Fell(X), @nhds_induced _ _ (topology X)] at localEq
    have hmem := range_mem F
    have eq := congrArg (Filter.map v) localEq
    change map v (comap v (@nhds _ Fell(X) F.val)) =
      map v (comap v (@nhds _ (topology X) F.val)) at eq
    rw [map_comap_of_mem hmem, map_comap_of_mem (nhds_mono finer hmem)] at eq
    let ρ : ℝ≥0 := ⟨r,hr⟩
    have hh : (ρ : ℝ≥0∞) < edist x y := by
      rw [edist_comm, edist_nndist, ENNReal.coe_lt_coe]; exact lt_of_not_ge hy
    have hF : infEDist x (F.val : Set X) = edist x y := infEDist_singleton
    exact (local_test F.val).1.mp eq x ρ (hF ▸ hh)
  · intro h
    apply ext_iff_nhds.mpr; intro F
    simp only [@nhds_induced _ _ Fell(X), @nhds_induced _ _ (topology X)]
    apply congrArg (comap v); apply (local_test F.val).1.mpr
    intro x r hr; apply h; intro eq
    obtain ⟨y,hy⟩ := F.prop
    have hm : y ∈ closedBall x (r : ℝ) := eq ▸ mem_univ y
    have hh : edist x y ≤ r := by rw [edist_comm]; exact_mod_cast mem_closedBall.mp hm
    exact hr.not_ge ((infEDist_le_edist_of_mem hy).trans hh)

/-- **Empty-set exception for an infinite equidistant space.**

In an infinite metric space in which distinct points have distance one, the Fell and extended
Wijsman neighborhoods agree at every nonempty closed set and disagree at the empty set.
Some sequence of singletons converges to the empty set in the Fell topology but not in the
extended Wijsman topology.

Source: Example derived here to distinguish the nonempty convention of J. Cao and H. J. K.
Junnila, [*Hereditarily normal Wijsman hyperspaces are metrizable*](https://arxiv.org/pdf/1211.0043v1),
arXiv:1211.0043v1 (2012), §1, p. 1, from the extended-distance convention. -/
theorem equidistant [Infinite X] (h : ∀ x y : X, x ≠ y → dist x y = 1) :
    (∀ F : Closeds X, (@nhds _ Fell(X) F = @nhds _ (topology X) F) ↔ (F : Set X).Nonempty) ∧
    ∃ u : ℕ → X, Tendsto (fun n ↦ ({u n} : Closeds X)) atTop (@nhds _ Fell(X) ⊥) ∧
      ¬ Tendsto (fun n ↦ ({u n} : Closeds X)) atTop (@nhds _ (topology X) ⊥) := by
  have whole (x : X) : closedBall x 1 = univ := eq_univ_of_forall fun y ↦ by
    rcases eq_or_ne y x with rfl | ne; · simp
    exact (h y x ne).le
  have small (x : X) {r : ℝ} (hr : r < 1) : closedBall x r ⊆ {x} := by
    intro y hy; by_contra hne; exact hr.not_ge ((h y x hne) ▸ mem_closedBall.mp hy)
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have eq : ball x (1/2) = {x} := (ball_subset_closedBall.trans (small x (by norm_num))).antisymm
      (singleton_subset_iff.mpr (mem_ball_self (by norm_num)))
    exact eq ▸ isOpen_ball
  have np : ¬ ProperSpace X := by
    intro hp; obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hc := isCompact_closedBall x 1; rw [whole, isCompact_iff_finite] at hc
    exact infinite_univ hc
  have no := mt (proper_iff (X := X)).2.mp np
  constructor
  · intro F; rcases (F : Set X).eq_empty_or_nonempty with he | hn
    · have e : F = ⊥ := SetLike.coe_injective he; subst F; simpa using no
    · simp only [hn,iff_true]; apply (local_test F).1.mpr; intro x r hr
      apply (finite_singleton x).subset _ |>.isCompact; apply small; by_contra! ge
      obtain ⟨y,hy⟩ := hn; have hd := mem_closedBall.mp (whole x ▸ mem_univ y)
      have hy' : edist x y ≤ r := by rw [edist_comm]; exact_mod_cast hd.trans ge
      exact hr.not_ge ((infEDist_le_edist_of_mem hy).trans hy')
  · have bad := mt ((local_test (⊥ : Closeds X)).2.1.mpr) no; push Not at bad
    obtain ⟨u,hu,hbad⟩ := bad
    exact ⟨u,by simpa using add_point u hu (⊥ : Closeds X),by simpa using hbad⟩

local notation "J" => Set.Ioc (0 : ℝ) 1

/-- **A nonempty Fell limit that is not a Wijsman limit on a half-open interval.**

On $(0,1]$ with its usual metric, let $F=\{1\}$ and $u_n=1/(n+1)$. The closed sets
$F\cup\{u_n\}$ converge to $F$ in the Fell topology but not in the Wijsman topology.
The failure already occurs in the distance coordinate at $1/4$. Thus local compactness of
the phase space does not suffice for agreement even at nonempty closed sets.

Source: Derived here. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov, [*Elementary Topology:
Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated online copy, §17, 17.T, p. 95, concerns compactness of closed bounded sets in
Euclidean space, not compactness relative to a half-open interval or convergence of closed sets. -/
theorem half_open_interval :
    ∃ (u : ℕ → J) (b x : J), (∀ n : ℕ, (u n : ℝ) = 1 / (n + 1 : ℝ)) ∧ (b : ℝ) = 1 ∧
      (x : ℝ) = 1 / 4 ∧ Tendsto (fun n ↦ ({b} ⊔ {u n} : Closeds J)) atTop
        (@nhds _ Fell(J) {b}) ∧ ¬ Tendsto (fun n ↦ infEDist x (({b} ⊔ {u n} : Closeds J) : Set J))
          atTop (𝓝 (edist x b)) := by
  let u (n : ℕ) : J := ⟨1 / (n + 1 : ℝ),by positivity,
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let b : J := ⟨1,by norm_num,le_rfl⟩; let x : J := ⟨1/4,by norm_num,by norm_num⟩
  have lim : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have esc : Tendsto u atTop (cocompact J) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr; intro K hc
    have hn : (0 : ℝ) ∉ Subtype.val '' K := by rintro ⟨z,_,hz⟩; exact z.prop.1.ne' hz
    have he := (hc.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds hn
    filter_upwards [lim.eventually he] with n h; exact fun hK ↦ h ⟨u n,hK,rfl⟩
  refine ⟨u,b,x,fun _ ↦ rfl,rfl,rfl,add_point u esc {b},?_⟩
  intro ht
  have far : ENNReal.ofReal (1 / 2) < edist x b := by
    rw [edist_dist]; apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr
    change (1 / 2 : ℝ) < |1 / 4 - 1|; norm_num
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (lt_mem_nhds far)).and
    (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))).exists
  have hmem : u n ∈ (({b} ⊔ {u n} : Closeds J) : Set J) := Or.inr rfl
  apply hn.not_ge; apply (infEDist_le_edist_of_mem hmem).trans
  rw [edist_dist]; apply ENNReal.ofReal_le_ofReal
  change |1/4 - (u n : ℝ)| ≤ 1 / 2; rw [abs_le]; constructor <;> linarith [(u n).prop.1]

end Wijsman
