/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! # Minimal surjective restrictions and singleton fibers -/

public section

open Set Function Topology Filter Metric

namespace IrreducibleSurjection

variable {X Y : Type*} {f : X → Y}

/-- **Surjections that remain onto on no proper closed subset.**

A map $f:X\to Y$ is an irreducible surjection if it is onto and no proper closed subset of
$X$ maps onto $Y$. This predicate uses only the topology of $X$; continuity, when required,
is a separate hypothesis.

Source: M. I. Cortez and T. Hauser, [*A note on the structural stability of almost one-to-one
maps*](https://arxiv.org/pdf/2509.23015v1), §1, p. 2, give the classical definition for continuous
surjections between compact Hausdorff spaces. -/
@[expose]
def Irreducible [TopologicalSpace X] (f : X → Y) : Prop :=
  Surjective f ∧ ∀ F : Set X, IsClosed F → f '' F = univ → F = univ

/-- **Values with exactly one preimage.**

For a map $f:X\to Y$, the singleton values are those $y$ for which $f^{-1}(y)=\{x\}$ for
some $x$. A value outside the image does not count. The inverse image of this locus consists
of the injectivity points of $f$.

Source: M. I. Cortez and T. Hauser, [*A note on the structural stability of almost one-to-one
maps*](https://arxiv.org/pdf/2509.23015v1), §1, pp. 1–2, distinguish the injectivity points in
the source from their images in the target. -/
@[expose]
def singletonValues (f : X → Y) : Set Y := {y | ∃ x : X, f ⁻¹' {y} = {x}}

private lemma single_iff (hs : Surjective f) (y : Y) :
    y ∈ singletonValues f ↔ (f ⁻¹' {y}).Subsingleton := by
  constructor
  · rintro ⟨x,h⟩; rw [h]; exact subsingleton_singleton
  · intro h; obtain ⟨x,hx⟩ := hs y
    exact ⟨x, h.eq_singleton_of_mem hx⟩

variable [TopologicalSpace X]

private lemma irreducible_iff (hs : Surjective f) : Irreducible f ↔
    ∀ U : Set X, IsOpen U → U.Nonempty → (kernImage f U).Nonempty := by
  constructor
  · rintro ⟨_,h⟩ U hU hn; by_contra! he
    have hh : f '' Uᶜ = univ := by simpa [kernImage_eq_compl] using he
    have h' := h Uᶜ hU.isClosed_compl hh; simp [hn.ne_empty] at h'
  · intro h; refine ⟨hs,fun F hF hf ↦ ?_⟩; by_contra he
    obtain ⟨y,hy⟩ := h Fᶜ hF.isOpen_compl (nonempty_compl.mpr he)
    simp [kernImage_compl, hf] at hy

/-- **Detecting an irreducible surjection by fibers in open sets.**

For a surjective closed map $f$, irreducibility is equivalent to the following test: for each
nonempty open $U$ in the source, some nonempty open $V$ in the base has $f^{-1}(V)\subseteq U$.
Equivalently, each such $U$ contains at least one entire fiber. No separation axioms are
needed, and closedness is used only to obtain the open set in the base.

Source: Classical open-fiber criteria as stated by M. I. Cortez and T. Hauser,
[*A note on the structural stability of almost one-to-one maps*](https://arxiv.org/pdf/2509.23015v1),
§1, p. 2, citing [AG01] in the compact Hausdorff setting. -/
theorem open_fiber_iff [TopologicalSpace Y] (hs : Surjective f) :
    (Irreducible f ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ y, f ⁻¹' {y} ⊆ U) ∧
    (IsClosedMap f → (Irreducible f ↔ ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ f ⁻¹' V ⊆ U)) := by
  rw [irreducible_iff hs]; constructor
  · rfl
  · intro hc; constructor
    · intro h U ho hn; exact ⟨kernImage f U,isClosedMap_iff_kernImage.mp hc ho,h _ ho hn,
        subset_kernImage_iff.mp Subset.rfl⟩
    · intro h U ho hn; obtain ⟨V,_,⟨y,hy⟩,hsub⟩ := h U ho hn
      exact ⟨y, subset_kernImage_iff.mpr hsub hy⟩

/-- **A minimal closed restriction still mapping onto the base.**

Suppose every fiber of $f:X\to Y$ is compact. Inside any prescribed closed set $C$ mapping
onto $Y$ there is a closed $K\subseteq C$ on which the restriction of $f$ is an irreducible
surjection. The base need not have a topology, and the whole source need not be compact.

Source: The fiberwise formulation extends the compact-source reduction already formalized in
Mathlib as `exists_compact_surjective_zorn_subset`, attributed there to A. M. Gleason,
*Projective topological spaces*, Lemma 2.4. Only the fibers need be compact here. The classical
notion is recalled by M. I. Cortez and T. Hauser, [*A note on the structural stability of
almost one-to-one maps*](https://arxiv.org/pdf/2509.23015v1), §1, p. 2. -/
theorem minimal_restriction (hf : ∀ y, IsCompact (f ⁻¹' {y})) {C : Set X} (hC : IsClosed C)
    (ho : f '' C = univ) : ∃ K ⊆ C, IsClosed K ∧ Irreducible (K.domRestrict f) := by
  let A := {K : Set X | IsClosed K ∧ f '' K = univ}
  have bound : ∀ c ⊆ A, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ K ∈ A, ∀ F ∈ c, K ⊆ F := by
    intro c hca chain hn
    let := hn.to_subtype
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun F hF ↦ (hca hF).1, eq_univ_of_forall fun y ↦ ?_⟩,
      fun F hF ↦ sInter_subset_of_mem hF⟩
    by_contra hy
    have dis : Disjoint (f ⁻¹' {y}) (⋂ i : c, i.val) := by
      apply disjoint_left.mpr; intro x hx hm
      exact hy ⟨x, fun F hF ↦ mem_iInter.mp hm ⟨F,hF⟩,hx⟩
    obtain ⟨F, hF⟩ := (hf y).elim_directed_family_closed (fun i : c ↦ i.val)
      (fun i ↦ (hca i.prop).1) dis (fun i j ↦ by
        rcases chain.total i.prop j.prop with hij | hji
        · exact ⟨i,Subset.rfl,hij⟩
        · exact ⟨j,hji,Subset.rfl⟩)
    obtain ⟨x,hx,he⟩ := (hca F.prop).2.ge (mem_univ y)
    exact disjoint_left.mp hF he hx
  obtain ⟨K,hKC,hmin⟩ := zorn_superset_nonempty A bound C ⟨hC,ho⟩
  obtain ⟨hc,hs⟩ := hmin.prop
  refine ⟨K,hKC,hc,?_,?_⟩
  · intro y; obtain ⟨x,hx,he⟩ := hs.ge (mem_univ y); exact ⟨⟨x,hx⟩,he⟩
  · intro F hF hsur
    have h₁ : IsClosed (Subtype.val '' F) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ hF
    have h₂ : f '' (Subtype.val '' F) = univ := (image_image ..).trans hsur
    have eq := hmin.eq_of_subset (show Subtype.val '' F ∈ A from ⟨h₁,h₂⟩)
      (show Subtype.val '' F ⊆ K from fun _ ⟨x,_,hx⟩ ↦ hx ▸ x.prop)
    apply eq_univ_of_forall; intro x; obtain ⟨z,hz,he⟩ := eq.ge x.prop
    exact Subtype.ext he ▸ hz

variable [TopologicalSpace Y]

/-- **Restriction to the singleton values is a homeomorphism.**

For a continuous closed map $f$, restrict the base to the set of values whose fiber
has exactly one point and the source to its entire inverse image. The resulting map is a
homeomorphism, with no separation, density or metrizability assumptions.

Source: Derived here for the injectivity locus in M. I. Cortez and T. Hauser,
[*A note on the structural stability of almost one-to-one maps*](https://arxiv.org/pdf/2509.23015v1),
§1, pp. 1–2. -/
theorem singleton_homeomorph (hc : Continuous f) (hcl : IsClosedMap f) :
    IsHomeomorph ((singletonValues f).restrictPreimage f) := by
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  refine ⟨hc.restrictPreimage, hcl.restrictPreimage _, ?_, ?_⟩
  · intro x z he
    obtain ⟨a, ha⟩ := x.prop
    apply Subtype.ext
    apply (subsingleton_of_subset_singleton ha.le)
    · exact rfl
    · exact (congrArg Subtype.val he).symm
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := hy
    have he : f a = y := ha.ge (mem_singleton a)
    exact ⟨⟨a, show f a ∈ singletonValues f by rw [he]; exact ⟨a,ha⟩⟩, Subtype.ext he⟩

omit [TopologicalSpace Y] in
private lemma of_dense (hs : Surjective f) (hd : Dense (f ⁻¹' singletonValues f)) :
    Irreducible f := by
  refine ⟨hs, fun F hc ho ↦ ?_⟩; apply eq_univ_of_forall; intro x
  apply (closure_minimal _ hc) (hd x)
  intro z hz; obtain ⟨w,hw,he⟩ := ho.ge (mem_univ (f z))
  exact ((single_iff hs _).mp hz (show w ∈ f ⁻¹' {f z} from he) rfl) ▸ hw

private noncomputable def small {M : Type*} [MetricSpace M] (f : X → Y)
    (g : X → M) (n : ℕ) : Set Y :=
  ⋃ m : M, kernImage f (g ⁻¹' ball m (1 / (n+1 : ℝ)))

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma small_eq {M : Type*} [MetricSpace M] (g : X → M) (hs : Surjective f)
    (sep : ∀ x z, f x = f z → g x = g z → x = z) : singletonValues f = ⋂ n, small f g n := by
  ext y; rw [mem_iInter, single_iff hs]; constructor
  · intro h n; obtain ⟨x,rfl⟩ := hs y
    apply mem_iUnion.mpr; refine ⟨g x,?_⟩
    intro z hz; rw [mem_preimage, h hz (show x ∈ f ⁻¹' {f x} from rfl)]
    exact mem_ball_self (by positivity)
  · intro h x hx z hz; apply sep _ _ ((show f x = y from hx).trans (show f z = y from hz).symm)
    apply eq_of_forall_dist_le; intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos he)
    obtain ⟨m,hm⟩ := mem_iUnion.mp (h n)
    have h₁ := mem_ball.mp (hm hx)
    have h₂ := mem_ball.mp (hm hz)
    exact (dist_triangle_right (g x) (g z) m).trans (by linarith)

/-- **Singleton fibers of a closed map with a metric coordinate.**

Let $f:X\to Y$ be a continuous closed surjection. Suppose a continuous map from $X$ to a
metric space separates any two different points of the same fiber. Then the singleton values
form a $G_\delta$ in $Y$, as does their inverse image in $X$. If $Y$ is Baire,
irreducibility is equivalent to the inverse image of the singleton values being dense in $X$;
in this case the singleton values are dense in $Y$ as well. No metric on $X$ or $Y$ is assumed.

Source: Relative metric-coordinate extension derived here. M. I. Cortez and T. Hauser,
[*A note on the structural stability of almost one-to-one maps*](https://arxiv.org/pdf/2509.23015v1),
§1, pp. 1–2, state the classical compact metric-source equivalence, citing [AG01, Lemma 1.1]. -/
theorem metric_coordinate {M : Type*} [MetricSpace M] (hs : Surjective f) (hc : Continuous f)
    (hcl : IsClosedMap f) (g : C(X, M)) (sep : ∀ x z, f x = f z → g x = g z → x = z) :
    IsGδ (singletonValues f) ∧ IsGδ (f ⁻¹' singletonValues f) ∧
    (BaireSpace Y → (Irreducible f ↔ Dense (f ⁻¹' singletonValues f)) ∧
      (Irreducible f → Dense (singletonValues f))) := by
  have op (n : ℕ) : IsOpen (small f g n) := isOpen_iUnion fun m ↦
    isClosedMap_iff_kernImage.mp hcl (isOpen_ball.preimage g.continuous)
  have eq := small_eq g hs sep
  have hg : IsGδ (singletonValues f) := eq ▸ IsGδ.iInter_of_isOpen op
  refine ⟨hg, hg.preimage hc, fun _ ↦ ?_⟩
  have downstairs (hi : Irreducible f) : Dense (singletonValues f) := by
    rw [eq]; apply dense_iInter_of_isOpen_nat op; intro n
    apply dense_iff_inter_open.mpr; intro W hW hn
    obtain ⟨y,hy⟩ := hn; obtain ⟨x,rfl⟩ := hs y
    let U := f ⁻¹' W ∩ g ⁻¹' ball (g x) (1/(n+1 : ℝ))
    have hu : IsOpen U := (hW.preimage hc).inter (isOpen_ball.preimage g.continuous)
    have hnU : U.Nonempty := ⟨x,hy,mem_ball_self (by positivity)⟩
    obtain ⟨z,hz⟩ := ((open_fiber_iff hs).1.mp hi) U hu hnU
    obtain ⟨w,hw⟩ := hs z
    exact ⟨z, hw ▸ (hz (show w ∈ f ⁻¹' {z} from hw)).1,
      mem_iUnion.mpr ⟨g x,fun {_} ht ↦ (hz ht).2⟩⟩
  refine ⟨⟨fun hi ↦ dense_iff_inter_open.mpr fun U hu hn ↦ ?_,of_dense hs⟩,downstairs⟩
  obtain ⟨V,hV,hnV,hsub⟩ := (((open_fiber_iff hs).2 hcl).mp hi) U hu hn
  obtain ⟨y,hy,hys⟩ := (downstairs hi).inter_open_nonempty V hV hnV
  obtain ⟨x,rfl⟩ := hs y; exact ⟨x,hsub hy,hys⟩

end IrreducibleSurjection
