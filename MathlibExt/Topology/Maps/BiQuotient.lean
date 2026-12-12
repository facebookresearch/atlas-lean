/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Ultrafilter
import Mathlib.Order.Filter.Cofinite

/-!
# Bi-quotient maps and cartesian products

Reference: E. Michael, *Bi-quotient maps and cartesian products of quotient maps*, Ann. Inst.
Fourier 18 (1968), no. 2, pp. 287–302 (https://doi.org/10.5802/aif.301).
-/

public section
open Set Function Filter Topology
variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] {f : X → Y}

/-- **Bi-quotient maps.** A continuous surjection is bi-quotient if for every open
cover of a fiber some finite collection of its members has images whose union contains
a neighborhood of the base point. Equivalently one may specify an open neighborhood
for each point of the fiber and choose finitely many of those neighborhoods.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Definition 1.1, p. 287. The fiber-indexed presentation is used here. -/
structure IsBiQuotientMap (f : X → Y) : Prop where
  continuous : Continuous f
  surjective : Surjective f
  finite_images : ∀ (y : Y) (V : (f ⁻¹' {y}) → Set X), (∀ i, IsOpen (V i)) →
    (∀ i, i.val ∈ V i) → ∃ t : Finset (f ⁻¹' {y}), (⋃ i ∈ t, f '' V i) ∈ 𝓝 y

namespace IsBiQuotientMap

-- The complements of finite unions of images, together with the base
-- neighborhoods, form a proper filter precisely in the failure case.
private lemma bad_ultra {I : Type*} {V : I → Set Y} {y : Y}
    (h : ∀ t : Finset I, (⋃ i ∈ t, V i) ∉ 𝓝 y) :
    ∃ U : Ultrafilter Y, ↑U ≤ 𝓝 y ∧ ∀ i, V i ∉ U := by
  classical
  let F (t : Finset I) := 𝓝 y ⊓ 𝓟 (⋃ i ∈ t, V i)ᶜ
  have anti : Antitone F := by
    intro s t hst; apply inf_le_inf_left; apply principal_mono.mpr; apply compl_subset_compl.mpr
    exact biUnion_mono (show (s : Set I) ⊆ t from hst) (fun _ _ ↦ Subset.rfl)
  have ne : NeBot (⨅ t, F t) := iInf_neBot_of_directed' anti.directed_ge fun t ↦
    ⟨fun eq ↦ h t (by simpa only [F, inf_principal_eq_bot, compl_compl] using eq)⟩
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr ne
  have leF (t : Finset I) := hU.trans (iInf_le F t)
  refine ⟨U, (leF ∅).trans inf_le_left, fun i ↦ ?_⟩
  have hc := le_principal_iff.mp ((leF {i}).trans inf_le_right)
  apply U.compl_mem_iff_notMem.mp; simpa using hc

/-- **An ultrafilter test for bi-quotient maps.** For a continuous surjection,
bi-quotientness is equivalent to the following: each convergent ultrafilter downstairs
contains the image of every neighborhood of some point lying over its specified limit.
The point can depend on both the limit and the ultrafilter.

Source: The ultrafilter version is derived here from E. Michael, [*Bi-quotient maps and cartesian
products of
quotient maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Proposition 2.2, p. 290, and the proof of Theorem 1.2, p. 294. -/
theorem iff_ultrafilter (hf : Continuous f) (hs : Surjective f) : IsBiQuotientMap f ↔
    ∀ (y : Y) (U : Ultrafilter Y), ↑U ≤ 𝓝 y → ∃ x, f x = y ∧ ↑U ≤ map f (𝓝 x) := by
  classical
  constructor
  · intro h y U hU; by_contra hn
    have bad (x : f ⁻¹' {y}) : ∃ s ∈ 𝓝 x.val, f '' s ∉ U := by
      by_contra! H; exact hn ⟨x.val, x.2, le_map_iff.mpr H⟩
    choose V hv hv' using bad
    obtain ⟨t, ht⟩ := h.finite_images y (fun i ↦ interior (V i)) (fun _ ↦ isOpen_interior)
      (fun i ↦ mem_interior_iff_mem_nhds.mpr (hv i))
    obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).mp (hU ht)
    exact hv' i (mem_of_superset hi (image_mono interior_subset))
  · intro H; refine ⟨hf, hs, ?_⟩; intro y V hV hm; by_contra! hn
    obtain ⟨U, hU, hno⟩ := bad_ultra hn
    obtain ⟨x, hx, hl⟩ := H y U hU
    let i : f ⁻¹' {y} := ⟨x, hx⟩
    exact hno i (le_map_iff.mp hl _ ((hV i).mem_nhds (hm i)))

private lemma points (h : IsBiQuotientMap f) :
    ∀ (y : Y) (U : Ultrafilter Y), ↑U ≤ 𝓝 y → ∃ x, f x = y ∧ ↑U ≤ map f (𝓝 x) :=
  (iff_ultrafilter h.continuous h.surjective).mp h

/-- **Arbitrary products of bi-quotient maps.** For an arbitrary family of bi-quotient
maps, applying the maps coordinatewise gives a bi-quotient map between the products
with their ordinary product topologies. No separation or local compactness is needed.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.2, p. 288; proof on pp. 293–294. -/
theorem piMap {I : Type*} {A B : I → Type*} [∀ i, TopologicalSpace (A i)]
    [∀ i, TopologicalSpace (B i)] {q : ∀ i, A i → B i} (h : ∀ i, IsBiQuotientMap (q i)) :
    IsBiQuotientMap (Pi.map q) := by
  have hs := fun i ↦ (h i).surjective
  apply (iff_ultrafilter (.piMap fun i ↦ (h i).continuous) (.piMap hs)).mpr
  intro y U hu
  have H (i : I) := (h i).points (y i) (U.map (eval i))
    (show map (eval i) (U : Filter _) ≤ 𝓝 (y i) from
      (continuous_apply i).continuousAt.tendsto.mono_left hu)
  choose x hx hxl using H
  refine ⟨x, funext hx, ?_⟩
  rw [nhds_pi, map_piMap_pi (.of_forall hs), le_pi]; exact hxl

theorem prodMap {g : Z → W} (h : IsBiQuotientMap f) (k : IsBiQuotientMap g) :
    IsBiQuotientMap (Prod.map f g) := by
  apply (iff_ultrafilter (h.continuous.prodMap k.continuous)
    (h.surjective.prodMap k.surjective)).mpr
  intro ⟨y, w⟩ U hu
  obtain ⟨x, hx, hl⟩ := h.points y (U.map Prod.fst) ((continuous_fst.tendsto _).mono_left hu)
  obtain ⟨z, hz, hr⟩ := k.points w (U.map Prod.snd) ((continuous_snd.tendsto _).mono_left hu)
  refine ⟨(x, z), Prod.ext hx hz, ?_⟩
  rw [nhds_prod_eq, ← prod_map_map_eq', le_prod]; exact ⟨hl, hr⟩


/-- **Lifting adherence along a bi-quotient map.** A continuous surjection is bi-quotient
if and only if every filter with a cluster point downstairs has a cluster point of its
inverse-image filter in the fiber over that point. The specified cluster point is not
required to be the limit of the original filter.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Proposition 2.2, p. 290, expressed here using the filter generated by a filter base. -/
theorem iff_cluster (hf : Continuous f) (hs : Surjective f) : IsBiQuotientMap f ↔
    ∀ (F : Filter Y) (y : Y), ClusterPt y F → ∃ x, f x = y ∧ ClusterPt x (comap f F) := by
  constructor
  · intro h F y hy; obtain ⟨U, hF, hU⟩ := clusterPt_iff_ultrafilter.mp hy
    obtain ⟨x, hx, hl⟩ := h.points y U hU
    refine ⟨x, hx, clusterPt_iff_nonempty.mpr ?_⟩
    intro A hA S hS; obtain ⟨B, hB, hBS⟩ := hS
    obtain ⟨_, ⟨a, ha, rfl⟩, hb⟩ :=
      Filter.nonempty_of_mem (inter_mem (le_map_iff.mp hl _ hA) (hF hB))
    exact ⟨a, ha, hBS hb⟩
  · intro H; apply (iff_ultrafilter hf hs).mpr; intro y U hu
    obtain ⟨x, hx, hl⟩ := H U y (ClusterPt.of_le_nhds hu)
    refine ⟨x, hx, le_map_iff.mpr ?_⟩
    intro A hA; by_contra hn
    have hc := preimage_mem_comap (m := f) (U.compl_mem_iff_notMem.mpr hn)
    obtain ⟨a, ha, hn⟩ := clusterPt_iff_nonempty.mp hl hA hc
    exact hn (mem_image_of_mem _ ha)

theorem quotient (h : IsBiQuotientMap f) : IsQuotientMap f := by
  refine ⟨.of_isOpen_preimage_iff_isOpen (fun s ↦ ⟨?_, fun ho ↦ ho.preimage h.continuous⟩),
    h.surjective⟩
  intro ho; apply isOpen_iff_ultrafilter.mpr; intro y hy U hu
  obtain ⟨x, hx, hl⟩ := h.points y U hu
  exact hl (ho.mem_nhds (show f x ∈ s from hx.symm ▸ hy))

theorem of_open (h : IsOpenQuotientMap f) : IsBiQuotientMap f := by
  apply (iff_ultrafilter h.continuous h.surjective).mpr; intro y U hu
  obtain ⟨x, rfl⟩ := h.surjective y; exact ⟨x, rfl, hu.trans (h.isOpenMap.nhds_le x)⟩

theorem of_proper (h : IsProperMap f) (hs : Surjective f) : IsBiQuotientMap f := by
  apply (iff_ultrafilter h.continuous hs).mpr; intro y U hu
  let V := U.map (surjInv hs)
  have eq : map f (V : Filter X) = U := by
    rw [show (V : Filter X) = map (surjInv hs) (U : Filter Y) from rfl, Filter.map_map,
      comp_surjInv, Filter.map_id]
  obtain ⟨x, hx, hV⟩ := h.ultrafilter_le_nhds_of_tendsto (𝒰 := V) (eq ▸ hu)
  exact ⟨x, hx, eq ▸ map_mono hV⟩

theorem comp {g : Y → Z} (hg : IsBiQuotientMap g) (hf : IsBiQuotientMap f) :
    IsBiQuotientMap (g ∘ f) := by
  apply (iff_cluster (hg.continuous.comp hf.continuous) (hg.surjective.comp hf.surjective)).mpr
  intro F z hz
  obtain ⟨y, hy, hm⟩ := (iff_cluster hg.continuous hg.surjective).mp hg F z hz
  obtain ⟨x, hx, h⟩ := (iff_cluster hf.continuous hf.surjective).mp hf _ y hm
  exact ⟨x, (congrArg g hx).trans hy, by rwa [← comap_comap]⟩

/-- **Cancellation of a bi-quotient composite.** If two continuous maps have a
bi-quotient composite, then the second map is bi-quotient. The first map need not
be onto: it suffices that the composite is onto.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Proposition 3.6(b), p. 293, for surjections.
Dropping surjectivity of the first factor is derived here. -/
theorem of_comp {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (h : IsBiQuotientMap (g ∘ f)) : IsBiQuotientMap g := by
  apply (iff_ultrafilter hg (Surjective.of_comp h.surjective)).mpr
  intro z U hz; obtain ⟨x, hx, hl⟩ := h.points z U hz
  rw [← Filter.map_map] at hl
  exact ⟨f x, hx, hl.trans (map_mono (hf.tendsto x))⟩

/-- **Image neighborhoods from an arbitrary fiber cover.** Given any family of open
sets covering the fiber of a bi-quotient map at $y$, a finite subfamily has images
whose union is a neighborhood of $y$. The index set of the open cover need not have
the cardinality of the fiber.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Definition 1.1, p. 287. -/
theorem finite_subfamily {I : Type*} (h : IsBiQuotientMap f) (y : Y) (V : I → Set X)
    (ho : ∀ i, IsOpen (V i)) (hc : f ⁻¹' {y} ⊆ ⋃ i, V i) :
    ∃ s : Finset I, (⋃ i ∈ s, f '' V i) ∈ 𝓝 y := by
  classical
  choose j hj using fun x : f ⁻¹' {y} ↦ mem_iUnion.mp (hc x.property)
  obtain ⟨s, hs⟩ := h.finite_images y (fun i ↦ V (j i)) (fun i ↦ ho _) hj
  refine ⟨s.image j, mem_of_superset hs ?_⟩
  intro a ha; obtain ⟨i, hi⟩ := mem_iUnion.mp ha; obtain ⟨his, hh⟩ := mem_iUnion.mp hi
  exact mem_iUnion₂.mpr ⟨j i, Finset.mem_image_of_mem j his, hh⟩


section Probe
open TopologicalSpace
universe v
variable {B : Type v}

-- An open partition refines every cover: keep one open set about the distinguished
-- point and take singletons outside it. No countability of the fiber is required.
private lemma one_point_paracompact {D : Type v} [TopologicalSpace D] (a : D)
    (iso : ∀ z ≠ a, IsOpen ({z} : Set D)) : ParacompactSpace D := by
  classical
  constructor; intro I C hC hcover
  have chooseC := iUnion_eq_univ_iff.mp hcover
  obtain ⟨i, hi⟩ := chooseC a
  let outside (d : D) : Set D := if d ∈ C i then ∅ else {d}
  have ho (d : D) : IsOpen (outside d) := by
    dsimp [outside]; split_ifs with h
    · exact isOpen_empty
    · exact iso d (by rintro rfl; exact h hi)
  let pieces : Option D → Set D := Option.elim' (C i) outside
  refine ⟨Option D, pieces, ?_, iUnion_eq_univ_iff.mpr ?_, ?_, ?_⟩
  · rintro (_ | d); exacts [hC i, ho d]
  · intro d; by_cases hd : d ∈ C i
    · exact ⟨none, hd⟩
    · exact ⟨some d, by simp [pieces, outside, hd]⟩
  · intro d; by_cases hd : d ∈ C i
    · refine ⟨C i, (hC i).mem_nhds hd, (finite_singleton none).subset ?_⟩
      rintro (_ | p) hh
      · rfl
      · obtain ⟨z, hz, hzi⟩ := hh
        change z ∈ (if p ∈ C i then ∅ else {p} : Set D) at hz
        split_ifs at hz with h
        · exact False.elim hz
        · exact False.elim (h (hz ▸ hzi))
    · refine ⟨{d}, (iso d (by rintro rfl; exact hd hi)).mem_nhds rfl,
        (finite_singleton (some d)).subset ?_⟩
      rintro (_ | p) ⟨z, hz, rfl : z = d⟩
      · exact False.elim (hd hz)
      · change z ∈ (if p ∈ C i then ∅ else {p} : Set D) at hz
        split_ifs at hz with h
        · exact False.elim hz
        · exact congrArg some (show z = p from hz).symm
  · rintro (_ | d)
    · exact ⟨i, Subset.rfl⟩
    · obtain ⟨j, hj⟩ := chooseC d
      refine ⟨j, ?_⟩; change (if d ∈ C i then ∅ else {d} : Set D) ⊆ C j
      split_ifs <;> simp_all

-- The probe is the discrete underlying set plus one extra point, whose
-- neighborhoods are specified by the offending ultrafilter on the range.
private def Probe (_ : Ultrafilter B) := Option B
private def tip (U : Ultrafilter B) : Probe U := none
private def pt (U : Ultrafilter B) (b : B) : Probe U := some b
private instance probeTop (U : Ultrafilter B) : TopologicalSpace (Probe U) :=
  nhdsAdjoint (tip U) (map (pt U) U)
private lemma iso_pt (U : Ultrafilter B) (b : B) : IsOpen ({pt U b} : Set (Probe U)) :=
  isOpen_singleton_nhdsAdjoint _ (by exact Option.some_ne_none b)
private instance probePara (U : Ultrafilter B) : ParacompactSpace (Probe U) :=
  one_point_paracompact (tip U) (by rintro (_ | b) h; exacts [(h rfl).elim, iso_pt U b])
private lemma tends_tip (U : Ultrafilter B) : Tendsto (pt U) U (𝓝 (tip U)) := by
  rw [Tendsto, nhds_nhdsAdjoint_same]; exact le_sup_right

private lemma probeHaus (U : Ultrafilter B) (hu : (U : Filter B) ≤ cofinite) :
    T2Space (Probe U) := by
  have closed (b : B) : IsClosed ({pt U b} : Set (Probe U)) := by
    apply isOpen_compl_iff.mp; intro _
    change (fun a : B ↦ some a) ⁻¹' ({some b} : Set (Option B))ᶜ ∈ U
    apply hu; simp only [Filter.mem_cofinite, ← preimage_compl, compl_compl]
    exact (finite_singleton (some b)).preimage (Option.some_injective _).injOn
  apply t2Space_iff_nhds.mpr
  rintro (_ | a) (_ | b) hn
  · exact (hn rfl).elim
  · exact ⟨_, (closed b).isOpen_compl.mem_nhds (Option.some_ne_none _).symm,
      _, (iso_pt U b).mem_nhds rfl, disjoint_compl_left⟩
  · exact ⟨_, (iso_pt U a).mem_nhds rfl, _, (closed a).isOpen_compl.mem_nhds
      (Option.some_ne_none _).symm, disjoint_compl_right⟩
  · exact ⟨_, (iso_pt U a).mem_nhds rfl, _, (iso_pt U b).mem_nhds rfl,
      Set.disjoint_singleton.mpr hn⟩

private lemma bad_probe [TopologicalSpace B] [T2Space B] {q : X → B} (hq : Continuous q)
    {U : Ultrafilter B} {b : B} (hb : ↑U ≤ 𝓝 b) (bad : ¬ ∃ x, q x = b ∧ ↑U ≤ map q (𝓝 x)) :
    ¬ IsQuotientMap (Prod.map q (id : Probe U → Probe U)) := by
  classical
  have miss (x : X) : ∃ A ∈ 𝓝 x, q '' A ∉ U := by
    by_contra! H
    have hl := le_map_iff.mpr H
    exact bad ⟨x, eq_of_nhds_neBot (neBot_of_le (le_inf (hl.trans (hq.tendsto x)) hb)), hl⟩
  let S : Set (B × Probe U) := {z | z.2 = pt U z.1}
  have nc : ¬ IsClosed S := by
    intro h; have eq : (b, tip U) ∈ S := h.mem_of_tendsto
      (tendsto_id'.mpr hb |>.prodMk_nhds (tends_tip U)) (.of_forall fun _ ↦ rfl)
    exact (Option.some_ne_none b) (show none = some b from eq).symm
  intro H; apply nc; apply (H.isClosed_preimage).mp
  apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x, (_ | c)⟩ hx
  · obtain ⟨A, hA, hU⟩ := miss x
    let N : Set (Probe U) := (pt U '' (q '' A))ᶜ
    have hn : N ∈ 𝓝 (tip U) := by
      rw [nhds_nhdsAdjoint_same]; constructor
      · exact fun ⟨v, _, hv⟩ ↦ Option.some_ne_none v hv
      · change (pt U ⁻¹' (pt U '' (q '' A)))ᶜ ∈ U
        rw [Set.preimage_image_eq _ (show Injective (pt U) from Option.some_injective _)]
        exact U.compl_mem_iff_notMem.mpr hU
    refine mem_of_superset (prod_mem_nhds hA hn) ?_
    rintro ⟨a, t⟩ ⟨ha, ht⟩ (eq : t = pt U (q a))
    exact ht (eq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha))
  · have he : q x ≠ c := by rintro h; exact hx (congrArg (pt U) h.symm)
    have ho := (isClosed_singleton (X := B) (x := c)).isOpen_compl.preimage hq
    refine mem_of_superset (prod_mem_nhds (ho.mem_nhds he) ((iso_pt U c).mem_nhds rfl)) ?_
    rintro ⟨a, t⟩ ⟨ha, ht⟩ (eq : t = pt U (q a))
    exact ha (Option.some_injective _ (eq.symm.trans ht))

/-- **A one-point obstruction to preserving quotients under products.** If a continuous
surjection to a Hausdorff space is not bi-quotient, there is a Hausdorff paracompact
space with a distinguished point, all other points isolated, whose identity map
multiplied with the given map fails to be quotient.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
proof of Theorem 1.3, p. 295. The extra-point ultrafilter realization is derived here. -/
theorem exists_bad_factor {B : Type v} [TopologicalSpace B] [T2Space B] {q : X → B}
    (hc : Continuous q) (hs : Surjective q) (h : ¬ IsBiQuotientMap q) :
    ∃ (T : Type v) (_ : TopologicalSpace T) (_ : T2Space T) (_ : ParacompactSpace T) (a : T),
      (∀ z ≠ a, IsOpen ({z} : Set T)) ∧ ¬ IsQuotientMap (Prod.map q (@id T)) := by
  classical
  obtain ⟨y, U, hu, bad⟩ : ∃ (y : B) (U : Ultrafilter B), ↑U ≤ 𝓝 y ∧
      ¬ ∃ x, q x = y ∧ ↑U ≤ map q (𝓝 x) := by
    by_contra! n; exact h ((iff_ultrafilter hc hs).mpr n)
  rcases U.le_cofinite_or_eq_pure with hl | ⟨b, rfl⟩
  · refine ⟨Probe U, _, probeHaus U hl, probePara U, tip U, ?_, bad_probe hc hu bad⟩
    rintro (_ | b) hn; exacts [(hn rfl).elim, iso_pt U b]
  · have eq : b = y := eq_of_nhds_neBot (neBot_of_le (le_inf (pure_le_nhds b) hu))
    obtain ⟨x, hx⟩ := hs b; apply (bad ⟨x, hx.trans eq, le_map_iff.mpr ?_⟩).elim
    intro A ha; exact ⟨x, mem_of_mem_nhds ha, hx⟩

/-- **The universal product test for bi-quotient maps.** A continuous surjection onto a
Hausdorff space is bi-quotient exactly when its product with the identity of every
space is quotient. It suffices to test Hausdorff paracompact spaces: failure produces
one with at most one nonisolated point. The test spaces may be taken in the universe
of the range.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.3, p. 288, proof on pp. 294–295. The ultrafilter probe is derived here. -/
theorem iff_prod_id {B : Type v} [TopologicalSpace B] [T2Space B] {q : X → B}
    (hc : Continuous q) (hs : Surjective q) :
    (IsBiQuotientMap q ↔ ∀ (T : Type v) [TopologicalSpace T], IsQuotientMap (Prod.map q (@id T))) ∧
    (IsBiQuotientMap q ↔ ∀ (T : Type v) [TopologicalSpace T] [T2Space T] [ParacompactSpace T],
      IsQuotientMap (Prod.map q (@id T))) := by
  have pos (h : IsBiQuotientMap q) (T : Type v) [TopologicalSpace T] :=
    (h.prodMap (of_open (IsOpenQuotientMap.id (X := T)))).quotient
  have neg (H : ∀ (T : Type v) [TopologicalSpace T] [T2Space T] [ParacompactSpace T],
      IsQuotientMap (Prod.map q (@id T))) : IsBiQuotientMap q := by
    by_contra hn
    obtain ⟨T, t, hT, hp, _, _, bad⟩ := exists_bad_factor hc hs hn
    exact bad (H T)
  exact ⟨⟨pos, fun H ↦ neg fun T _ _ _ ↦ H T⟩, ⟨fun h T _ _ _ ↦ pos h T, neg⟩⟩
end Probe
end IsBiQuotientMap
