/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Induced subnetworks of phylogenetic networks

We record a finite rooted DAG by its root-to-leaf paths in topological coordinates.
The root is `0`, the taxon is the last vertex, and the remaining vertices are listed in
increasing order. Thus a finite set records the internal vertices of **one** path, not
just the ancestors of its leaf. Different paths to a reticulate leaf are kept separate.
When rerooting, the new root always takes coordinate `0`. Using sets for both paths and
arcs coalesces parallel arcs when a degree-two vertex is suppressed.

The primary source is Huber, van Iersel, Moulton and Wu, *How much information is needed to
infer reticulate evolutionary histories?*, Syst. Biol. 64 (2015), 102–111, Mathematical
Definitions, <https://doi.org/10.1093/sysbio/syu076>.
-/

@[expose] public section

namespace Phylogenetics.InducedSubnetwork

/-- A root-to-leaf path in topological coordinates has a positive terminal taxon `tip` and
an ordered set of internal vertices, all strictly between the root `0` and `tip`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
@[ext] structure Route where
  /-- The leaf at the end of the path.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  tip : ℕ
  /-- Internal vertices, in increasing topological order.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  inside : Finset ℕ
  /-- The root is not a leaf.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  positive : 0 < tip
  /-- Internal vertices lie strictly between the endpoints.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  bounds : ∀ v ∈ inside, 0 < v ∧ v < tip
  deriving DecidableEq

/-- The vertices of a path include both its root and its terminal taxon.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
def Route.vertices (p : Route) : Finset ℕ := insert 0 (insert p.tip p.inside)

/-- On a path `p`, `a → b` is an arc exactly when `a < b` are consecutive vertices of `p`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
def Route.Arc (p : Route) (a b : ℕ) : Prop :=
  a ∈ p.vertices ∧ b ∈ p.vertices ∧ a < b ∧ ∀ t ∈ p.vertices, a < t → t < b → False

private def Route.keep (p : Route) (s : ℕ → Bool) : Route where
  tip := p.tip
  inside := p.inside.filter (fun v => s v)
  positive := p.positive
  bounds v h := p.bounds v (Finset.mem_filter.mp h).1

private abbrev Family := Finset Route

private def project (F : Family) (s : ℕ → Bool) : Family := F.image (·.keep s)

private def omitVertex (F : Family) (v : ℕ) := project F (fun t => decide (t ≠ v))

private def cut (F : Family) (v : ℕ) := project F (fun t => decide (v < t))

private def Present (F : Family) (v : ℕ) := ∃ p ∈ F, v ∈ p.inside

private def Common (F : Family) (v : ℕ) := ∀ p ∈ F, v ∈ p.inside

private def Unary (F : Family) (v : ℕ) :=
  0 < v ∧ (∀ p ∈ F, v ≠ p.tip) ∧
    ∃ a b, ∀ p ∈ F, v ∈ p.inside → p.Arc a v ∧ p.Arc v b

private theorem keep_keep (p : Route) (s t : ℕ → Bool) :
    (p.keep s).keep t = p.keep (fun v => s v && t v) := by
  ext v <;> simp [Route.keep, and_assoc, and_comm, and_left_comm]

private theorem project_project (F : Family) (s t : ℕ → Bool) :
    project (project F s) t = project F (fun v => s v && t v) := by
  simp only [project, Finset.image_image, Function.comp_def, keep_keep]

private theorem projects_commute (F : Family) (s t : ℕ → Bool) :
    project (project F s) t = project (project F t) s := by
  simp only [project_project, Bool.and_comm]

private theorem project_congr (F : Family) (s t : ℕ → Bool)
    (h : ∀ p ∈ F, ∀ v ∈ p.inside, s v = t v) : project F s = project F t := by
  apply Finset.image_congr
  intro p hp
  ext v <;> simp +contextual [Route.keep, h p hp]

private theorem present_project {F : Family} {s : ℕ → Bool} {v : ℕ} :
    Present (project F s) v ↔ Present F v ∧ s v := by
  simp only [Present, project, Finset.mem_image, Route.keep]
  grind

private theorem common_project {F : Family} {s : ℕ → Bool} {v : ℕ}
    (h : Common F v) (hv : s v) : Common (project F s) v := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨h q hq, hv⟩

private theorem keep_vertices (p : Route) (s : ℕ → Bool) (v : ℕ) :
    v ∈ (p.keep s).vertices ↔ v ∈ p.vertices ∧ (v = 0 ∨ v = p.tip ∨ s v) := by
  simp only [Route.vertices, Route.keep, Finset.mem_insert, Finset.mem_filter]
  tauto

private theorem arc_keep {p : Route} {s : ℕ → Bool} {a b : ℕ} (h : p.Arc a b)
    (ha : a = 0 ∨ a = p.tip ∨ s a) (hb : b = 0 ∨ b = p.tip ∨ s b) :
    (p.keep s).Arc a b :=
  ⟨(keep_vertices ..).2 ⟨h.1, ha⟩, (keep_vertices ..).2 ⟨h.2.1, hb⟩, h.2.2.1,
    fun t ht => h.2.2.2 t ((keep_vertices ..).1 ht).1⟩

private theorem arc_skip {p : Route} {a v b : ℕ} (h : p.Arc a v) (k : p.Arc v b)
    (hv : v ∈ p.inside) : (p.keep (fun t => decide (t ≠ v))).Arc a b := by
  have hbound := p.bounds v hv
  refine ⟨(keep_vertices ..).2 ⟨h.1, Or.inr (Or.inr (by simpa using h.2.2.1.ne))⟩,
    (keep_vertices ..).2 ⟨k.2.1, Or.inr (Or.inr (by simpa using k.2.2.1.ne'))⟩,
    h.2.2.1.trans k.2.2.1, ?_⟩
  intro t ht hat htb
  obtain ⟨ht, ht'⟩ := (keep_vertices ..).1 ht
  rcases lt_trichotomy t v with hl | rfl | hr
  · exact h.2.2.2 _ ht hat hl
  · rcases ht' with hz | he | hn
    · omega
    · omega
    · exact (of_decide_eq_true hn) rfl
  · exact k.2.2.2 _ ht hr htb

private theorem interior_of_between {p : Route} {v t : ℕ} (ht : t ∈ p.vertices)
    (hv : v ∈ p.inside) (hpos : 0 < t) (hle : t ≤ v) : t ∈ p.inside := by
  have := p.bounds v hv
  simp only [Route.vertices, Finset.mem_insert] at ht
  rcases ht with h | h | h
  · omega
  · omega
  · exact h

private theorem tips_project {F : Family} {v : ℕ} (h : ∀ p ∈ F, v ≠ p.tip) (s : ℕ → Bool) :
    ∀ q ∈ project F s, v ≠ q.tip := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact h p hp

private theorem unary_omit {F : Family} {u v : ℕ} (hu : Unary F u) (hv : Unary F v)
    (hne : u ≠ v) : Unary (omitVertex F v) u := by
  obtain ⟨hu0, htips, a, b, hab⟩ := hu
  obtain ⟨hv0, hvt, c, d, hcd⟩ := hv
  refine ⟨hu0, tips_project htips _, if a = v then c else a, if b = v then d else b, ?_⟩
  intro q hq hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hpu := (Finset.mem_filter.mp hu).1
  obtain ⟨h₁, h₂⟩ := hab p hp hpu
  have hi : v ∈ p.vertices → v ∈ p.inside := by simp [Route.vertices, hv0.ne', hvt p hp]
  constructor
  · split_ifs with ha
    · subst a
      exact arc_skip (hcd p hp (hi h₁.1)).1 h₁ (hi h₁.1)
    · exact arc_keep h₁ (Or.inr (Or.inr (by simpa))) (Or.inr (Or.inr (by simpa)))
  · split_ifs with hb
    · subst b
      exact arc_skip h₂ (hcd p hp (hi h₂.2.1)).2 (hi h₂.2.1)
    · exact arc_keep h₂ (Or.inr (Or.inr (by simpa))) (Or.inr (Or.inr (by simpa)))

private theorem unary_cut {F : Family} {v c : ℕ} (hu : Unary F v) (hc : Common F c)
    (hcv : c < v) : Unary (cut F c) v := by
  obtain ⟨hv0, htips, a, b, hab⟩ := hu
  refine ⟨hv0, tips_project htips _, if c < a then a else 0, b, ?_⟩
  intro q hq hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hpu := (Finset.mem_filter.mp hv).1
  obtain ⟨h₁, h₂⟩ := hab p hp hpu
  have hpc := hc p hp
  have hpb := p.bounds v hpu
  constructor
  · split_ifs with ha
    · exact arc_keep h₁ (Or.inr (Or.inr (by simpa))) (Or.inr (Or.inr (by simpa)))
    · have hac : a = c := by
        by_contra hn
        exact h₁.2.2.2 c (by simp [Route.vertices, hpc]) (by omega) hcv
      subst a
      refine ⟨by simp [Route.vertices], (keep_vertices ..).2 ⟨h₁.2.1, Or.inr (Or.inr (by simpa))⟩,
        hv0, ?_⟩
      intro t ht h0 htv
      obtain ⟨ht, ht'⟩ := (keep_vertices ..).1 ht
      rcases ht' with rfl | htip | ht'
      · omega
      · omega
      · exact h₁.2.2.2 t ht (by simpa using ht') htv
  · exact arc_keep h₂ (Or.inr (Or.inr (by simpa)))
      (Or.inr (Or.inr (by simpa using hcv.trans h₂.2.2.1)))

private inductive Step : Family → Family → Prop
  | suppress {F v} : Present F v → Unary F v → Step F (omitVertex F v)
  | reroot {F c} : Present F c → Common F c → Step F (cut F c)

private abbrev Steps := Relation.ReflTransGen Step

private def support (F : Family) : Finset ℕ := F.biUnion Route.inside

private theorem mem_support {v : ℕ} {F : Family} : v ∈ support F ↔ Present F v :=
  Finset.mem_biUnion

private theorem shrink {F : Family} {v : ℕ} {s : ℕ → Bool} (hp : Present F v) (hs : s v = false) :
    (support (project F s)).card < (support F).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun t ht => mem_support.mpr (present_project.mp (mem_support.mp ht)).1, ?_⟩
  intro heq
  have hh := mem_support.mpr hp
  rw [← heq] at hh
  simpa [hs] using (present_project.mp (mem_support.mp hh)).2

private theorem decreases {F G : Family} (h : Step F G) :
    (support G).card < (support F).card := by
  cases h with
  | suppress hp _ => exact shrink hp (by simp)
  | reroot hp _ => exact shrink hp (by simp)

private theorem cut_absorb (F : Family) {u v : ℕ} (h : u ≤ v) : cut (cut F u) v = cut F v := by
  unfold cut
  rw [project_project]
  apply project_congr
  intro p hp t ht
  by_cases hv : v < t
  · simp [hv, h.trans_lt hv]
  · simp [hv]

private theorem cut_omit (F : Family) {u c : ℕ} (h : u ≤ c) :
    cut (omitVertex F u) c = cut F c := by
  unfold cut omitVertex
  rw [project_project]
  apply project_congr
  intro p hp t ht
  by_cases hct : c < t
  · simp [hct, (lt_of_le_of_lt h hct).ne']
  · simp [hct]

private theorem project_eq_self (F : Family) (s : ℕ → Bool)
    (h : ∀ p ∈ F, ∀ v ∈ p.inside, s v) : project F s = F := by
  calc
    _ = F.image id := by
      apply Finset.image_congr
      intro p hp
      ext t <;> simp +contextual [Route.keep, h p hp]
    _ = F := Finset.image_id

private theorem reroot_suppressed_common {F : Family} {v : ℕ} (hp : Present F v)
    (hv : Unary F v) (hc : Common F v) :
    Relation.ReflGen Step (omitVertex F v) (cut F v) := by
  obtain ⟨_, _, a, b, hab⟩ := hv
  obtain ⟨p₀, hp₀, hv₀⟩ := hp
  have hav := (hab p₀ hp₀ hv₀).1.2.2.1
  have hsame : cut (omitVertex F v) a = cut F v := by
    unfold cut omitVertex
    rw [project_project]
    apply project_congr
    intro p hp t ht
    have h₁ := (hab p hp (hc p hp)).1
    have gap : ¬ (a < t ∧ t < v) := fun h =>
      h₁.2.2.2 t (by simp [Route.vertices, ht]) h.1 h.2
    by_cases h : v < t
    · simp [h, h.ne', hav.trans h]
    · by_cases ht' : t = v <;> simp_all; omega
  by_cases ha : a = 0
  · subst a
    have hz (G : Family) : cut G 0 = G :=
      project_eq_self G _ fun p _ v hv => by simpa using (p.bounds v hv).1
    rw [← hsame, hz]
  · have hca : Common F a := fun p hp =>
      interior_of_between (hab p hp (hc p hp)).1.1 (hc p hp) (Nat.pos_of_ne_zero ha) hav.le
    have hkeep : decide (a ≠ v) = true := by simp [hav.ne]
    rw [← hsame]
    exact .single (.reroot (present_project.mpr ⟨⟨p₀, hp₀, hca p₀ hp₀⟩, hkeep⟩)
      (common_project hca hkeep))

private theorem diamond {F A B : Family} (hA : Step F A) (hB : Step F B) :
    ∃ C, Relation.ReflGen Step A C ∧ Relation.ReflGen Step B C := by
  have cross {G : Family} {u c : ℕ} (pu : Present G u) (hu : Unary G u)
      (pc : Present G c) (hc : Common G c) :
      ∃ C, Relation.ReflGen Step (omitVertex G u) C ∧ Relation.ReflGen Step (cut G c) C := by
    rcases lt_trichotomy u c with h | rfl | h
    · refine ⟨cut G c, ?_, .refl⟩
      rw [← cut_omit G h.le]
      exact .single (.reroot (present_project.mpr ⟨pc, by simp [h.ne']⟩)
        (common_project hc (by simp [h.ne'])))
    · exact ⟨cut G u, reroot_suppressed_common pu hu hc, .refl⟩
    · refine ⟨cut (omitVertex G u) c,
        .single (.reroot (present_project.mpr ⟨pc, by simp [h.ne]⟩)
          (common_project hc (by simp [h.ne]))), ?_⟩
      rw [show cut (omitVertex G u) c = omitVertex (cut G c) u from projects_commute ..]
      exact .single (.suppress (present_project.mpr ⟨pu, by simpa⟩) (unary_cut hu hc h))
  cases hA with
  | @suppress u pu hu =>
    cases hB with
    | @suppress v pv hv =>
      by_cases h : u = v
      · subst v; exact ⟨_, .refl, .refl⟩
      · refine ⟨omitVertex (omitVertex F u) v,
          .single (.suppress (present_project.mpr ⟨pv, by simp [Ne.symm h]⟩)
            (unary_omit hv hu (Ne.symm h))), ?_⟩
        rw [show omitVertex (omitVertex F u) v = omitVertex (omitVertex F v) u from
          projects_commute ..]
        exact .single (.suppress (present_project.mpr ⟨pu, by simp [h]⟩) (unary_omit hu hv h))
    | reroot pc hc => exact cross pu hu pc hc
  | @reroot u pu hu =>
    cases hB with
    | suppress pv hv => obtain ⟨C, h₁, h₂⟩ := cross pv hv pu hu; exact ⟨C, h₂, h₁⟩
    | @reroot v pv hv =>
      have go {a b : ℕ} (h : a < b) (pb : Present F b) (hb : Common F b) :
          Relation.ReflGen Step (cut F a) (cut F b) := by
        rw [← cut_absorb F h.le]
        exact .single (.reroot (present_project.mpr ⟨pb, by simpa⟩) (common_project hb (by simpa)))
      rcases lt_trichotomy u v with h | rfl | h
      · exact ⟨_, go h pv hv, .refl⟩
      · exact ⟨_, .refl, .refl⟩
      · exact ⟨_, .refl, go h pu hu⟩

private def Normal (F : Family) : Prop := ∀ G, ¬ Step F G

private theorem exists_normal (F : Family) : ∃ G, Steps F G ∧ Normal G := by
  by_cases h : Normal F
  · exact ⟨F, .refl, h⟩
  · obtain ⟨G, hG⟩ : ∃ G, Step F G := by simpa [Normal] using h
    obtain ⟨H, hGH, hH⟩ := exists_normal G
    exact ⟨H, hGH.head hG, hH⟩
termination_by (support F).card
decreasing_by exact decreases hG

private noncomputable def nf (F : Family) : Family := (exists_normal F).choose

private theorem nf_spec (F : Family) : Steps F (nf F) ∧ Normal (nf F) :=
  (exists_normal F).choose_spec

private theorem stopped {A B : Family} (h : Steps A B) (ha : Normal A) : A = B := by
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h
  · exact (ha c hc).elim

private theorem nf_unique {F G : Family} (h : Steps F G) (hg : Normal G) : nf F = G := by
  obtain ⟨d, h₁, h₂⟩ := Relation.church_rosser
    (fun _ _ _ hab hac => by
      obtain ⟨d, hb, hc⟩ := diamond hab hac
      exact ⟨d, hb, hc.to_reflTransGen⟩) (nf_spec F).1 h
  exact (stopped h₁ (nf_spec F).2).trans (stopped h₂ hg).symm

/-- Selecting a taxon set `Y` keeps exactly the root-to-leaf paths ending in `Y`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def select (F : Finset Route) (Y : Finset ℕ) : Finset Route := F.filter (fun p => p.tip ∈ Y)

private theorem select_project (F : Family) (Y : Finset ℕ) (s : ℕ → Bool) :
    select (project F s) Y = project (select F Y) s := by
  ext q
  simp only [select, project, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ht⟩; exact ⟨p, ⟨hp, ht⟩, rfl⟩
  · rintro ⟨p, ⟨hp, ht⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, ht⟩

private theorem select_step {F G : Family} (Y : Finset ℕ) (h : Step F G) :
    Steps (select F Y) (select G Y) := by
  cases h with
  | @suppress v _ hu =>
    change Steps _ (select (project F _) Y)
    rw [select_project]
    by_cases hp : Present (select F Y) v
    · obtain ⟨h0, ht, a, b, hab⟩ := hu
      exact .single (.suppress hp ⟨h0, fun p h => ht p (Finset.mem_filter.mp h).1,
        a, b, fun p h => hab p (Finset.mem_filter.mp h).1⟩)
    · rw [project_eq_self _ _ (fun p h v' hv' => by
        simp only [decide_eq_true_eq]; rintro rfl; exact hp ⟨p, h, hv'⟩)]
  | @reroot c _ hc =>
    change Steps _ (select (project F _) Y)
    rw [select_project]
    by_cases hs : (select F Y).Nonempty
    · obtain ⟨p, hp⟩ := hs
      have h : Common (select F Y) c := fun q hq => hc q (Finset.mem_filter.mp hq).1
      exact .single (.reroot ⟨p, hp, h p hp⟩ h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; exact .refl

private theorem select_steps {F G : Family} (Y : Finset ℕ) (h : Steps F G) :
    Steps (select F Y) (select G Y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (select_step Y h)

/-- **Induced subnetwork.** For a finite phylogenetic network represented by all its ordered
root-to-leaf paths `F`, and a nonempty subset `Y` of its taxa, keep the paths ending in `Y`,
reroot at their lowest common **non-leaf** vertex, and suppress vertices with one incoming
and one outgoing arc, coalescing parallel arcs. The root has coordinate `0` also after
rerooting. The empty selection is totalized to the empty path family.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Phylogenetic
Trees and Networks, doi:10.1093/sysbio/syu076. -/
@[no_expose] noncomputable def restrict (F : Finset Route) (Y : Finset ℕ) : Finset Route :=
  nf (select F Y)

/-- **Transitivity of restriction.** For a finite family of ordered root-to-leaf paths `F`
and taxon sets `Z ⊆ Y`, restricting first to `Y` and then to `Z` gives the same paths as
restricting directly to `Z`, with the same root coordinate and unchanged taxon labels.
Sources: derived here from Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem restrict_restrict (F : Finset Route) {Y Z : Finset ℕ} (hZY : Z ⊆ Y) :
    restrict (restrict F Y) Z = restrict F Z := by
  have h := select_steps Z (nf_spec (select F Y)).1
  have hs : select (select F Y) Z = select F Z := by
    ext p; simp only [select, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, hZY h.2⟩, h.2⟩⟩
  rw [hs] at h
  exact (nf_unique (h.trans (nf_spec _).1) (nf_spec _).2).symm

/-- The taxon set of a finite path family consists of its terminal vertices.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def taxa (F : Finset Route) : Finset ℕ := F.image Route.tip

private theorem taxa_project (F : Family) (s : ℕ → Bool) : taxa (project F s) = taxa F := by
  simp only [taxa, project, Finset.image_image, Function.comp_def, Route.keep]

private theorem taxa_steps {F G : Family} (h : Steps F G) : taxa G = taxa F := by
  induction h with
  | refl => rfl
  | tail _ hs ih => cases hs <;> exact (taxa_project ..).trans ih

private theorem taxa_select (F : Family) (Y : Finset ℕ) : taxa (select F Y) = taxa F ∩ Y := by
  ext x
  simp only [taxa, select, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  grind

/-- The taxa surviving restriction of any finite path family `F` to `Y` are exactly the
original taxa lying in `Y`, including when the selection is empty.
Sources: derived here from Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem taxa_restrict (F : Finset Route) (Y : Finset ℕ) : taxa (restrict F Y) = taxa F ∩ Y :=
  (taxa_steps (nf_spec (select F Y)).1).trans (taxa_select F Y)

private noncomputable def stableSet (F : Family) : Finset ℕ := by
  classical exact insert 0 ((support F).filter (Common F))

private theorem stable_mem {F : Family} {v : ℕ} :
    v ∈ stableSet F ↔ v = 0 ∨ Present F v ∧ Common F v := by
  classical simp [stableSet, mem_support]

/-- The **lowest stable ancestor** of a nonempty selection of taxa `Y` in a finite rooted
network represented by `F` is the last **non-leaf** vertex common to every selected path.
In topological coordinates this is the largest such coordinate, counting the root `0`.
A selected leaf is never a candidate, even for a singleton. Empty selections return `0`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Phylogenetic
Trees and Networks. -/
@[no_expose] noncomputable def lowestStableAncestor (F : Finset Route) (Y : Finset ℕ) : ℕ :=
  (stableSet (select F Y)).max' ⟨0, stable_mem.mpr (Or.inl rfl)⟩

/-- For a finite nonempty family of selected paths, a vertex is the lowest stable ancestor
if and only if it is the root or internal to every path, and every common internal vertex
lies at or above it in topological order.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem lowestStableAncestor_eq_iff (F : Finset Route) (Y : Finset ℕ) (v : ℕ)
    (hne : (select F Y).Nonempty) : lowestStableAncestor F Y = v ↔
      (v = 0 ∨ ∀ p ∈ select F Y, v ∈ p.inside) ∧
      ∀ w, (∀ p ∈ select F Y, w ∈ p.inside) → w ≤ v := by
  obtain ⟨p, hp⟩ := hne
  have h (w : ℕ) : w ∈ stableSet (select F Y) ↔ w = 0 ∨ Common (select F Y) w := by
    rw [stable_mem]; exact or_congr_right ⟨And.right, fun h => ⟨⟨p, hp, h p hp⟩, h⟩⟩
  apply (Finset.max'_eq_iff (stableSet (select F Y)) _ v).trans
  rw [h v]
  constructor
  · exact fun ⟨hv, hm⟩ => ⟨hv, fun w hw => hm w ((h w).2 (Or.inr hw))⟩
  · refine fun ⟨hv, hm⟩ => ⟨hv, fun w hw => ?_⟩
    rcases (h w).1 hw with rfl | hs
    · exact Nat.zero_le _
    · exact hm w hs

/-- A finite network is **recoverable** when its root is the lowest stable ancestor of its
whole taxon set: no internal (non-root, non-leaf) vertex lies on all its root-to-leaf paths.
The empty family satisfies this convention vacuously.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def Recoverable (F : Finset Route) : Prop :=
  ∀ p ∈ F, ∀ v ∈ p.inside, ¬ ∀ q ∈ F, v ∈ q.inside

private theorem normal_recoverable {F : Family} (h : Normal F) : Recoverable F :=
  fun p hp _ hv hc => h _ (.reroot ⟨p, hp, hv⟩ hc)

/-- The restriction of any finite path family to any taxon set is recoverable, even for a
single selected taxon; the terminal vertex itself does not count as a stable ancestor.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem recoverable_restrict (F : Finset Route) (Y : Finset ℕ) : Recoverable (restrict F Y) :=
  normal_recoverable (nf_spec _).2

private theorem select_taxa (F : Family) : select F (taxa F) = F :=
  Finset.filter_eq_self.mpr fun _ hp => Finset.mem_image_of_mem _ hp

/-- A finite path family is recoverable if and only if the lowest stable ancestor of its
full set of terminal taxa is the root, including the empty-family convention.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem recoverable_iff_lsa_eq_root (F : Finset Route) :
    Recoverable F ↔ lowestStableAncestor F (taxa F) = 0 := by
  apply Iff.trans _ (Finset.max'_eq_iff (stableSet (select F (taxa F))) _ 0).symm
  rw [select_taxa]
  constructor
  · refine fun h => ⟨stable_mem.mpr (Or.inl rfl), fun w hw => ?_⟩
    rcases stable_mem.mp hw with rfl | ⟨⟨p, hp, hw⟩, hc⟩
    · exact le_rfl
    · exact (h p hp w hw hc).elim
  · intro ⟨_, hm⟩ p hp w hw hc
    exact (p.bounds w hw).1.not_ge (hm w (stable_mem.mpr (Or.inr ⟨⟨p, hp, hw⟩, hc⟩)))

/-- A finite path family describes a rooted DAG if its taxa never occur internally and it is
closed under joining the prefix of one path to the suffix of any other path at a shared
internal vertex. Arcs join consecutive coordinates on the paths; the root and endpoints
are already part of every `Route`. The splice condition prevents a family from omitting a
path created by recombining arcs at a reticulation.
Sources: path representation of directed acyclic graphs, derived here from Huber, van Iersel,
Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
structure PathClosed (F : Finset Route) : Prop where
  /-- A taxon labels only terminal vertices.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  terminal : ∀ p ∈ F, ∀ q ∈ F, p.tip ∉ q.inside
  /-- All recombinations of a prefix and a suffix at a shared internal vertex are present.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  splice : ∀ p ∈ F, ∀ q ∈ F, ∀ v ∈ p.inside, v ∈ q.inside →
    ∃ r ∈ F, r.tip = q.tip ∧ ∀ t, t ∈ r.inside ↔
      (t ∈ p.inside ∧ t ≤ v) ∨ (t ∈ q.inside ∧ v < t)

private theorem closed_project {F : Family} (h : PathClosed F) (s : ℕ → Bool) :
    PathClosed (project F s) := by
  constructor
  · intro p hp q hq ht
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    exact h.terminal p₀ hp₀ q₀ hq₀ (Finset.mem_filter.mp ht).1
  · intro p hp q hq v hv hw
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r, hr, htip, hmem⟩ := h.splice p₀ hp₀ q₀ hq₀ v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hw).1
    refine ⟨r.keep s, Finset.mem_image_of_mem _ hr, htip, fun t => ?_⟩
    simp only [Route.keep, Finset.mem_filter, hmem]; tauto

private theorem closed_select {F : Family} (h : PathClosed F) (Y : Finset ℕ) :
    PathClosed (select F Y) := by
  constructor
  · exact fun p hp q hq => h.terminal p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
  · intro p hp q hq v hv hw
    obtain ⟨r, hr, ht, hs⟩ := h.splice p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      v hv hw
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, ht ▸ (Finset.mem_filter.mp hq).2⟩, ht, hs⟩

private theorem closed_steps {F G : Family} (h : Steps F G) (hf : PathClosed F) : PathClosed G := by
  induction h with
  | refl => exact hf
  | tail _ h ih => cases h <;> exact closed_project ih _

/-- A finite phylogenetic network on a nonempty taxon set `X`, in ordered path coordinates:
its paths are closed under splicing, its terminal labels are exactly `X`, no internal vertex
has a unique parent and a unique child, and the root has no unique internal child. The last
condition allows the two-vertex network consisting of the root and its one leaf. Leaves
may have more than one parent. Acyclicity follows from increasing coordinates, and each
vertex belongs to a root-to-leaf path by construction.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Phylogenetic
Trees and Networks. -/
structure NetworkOn (F : Finset Route) (X : Finset ℕ) : Prop extends PathClosed F where
  /-- At least one taxon occurs.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  nonempty : X.Nonempty
  /-- Exactly the terminal labels form the given taxon set.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  labels : taxa F = X
  /-- An occurring internal vertex cannot have just one predecessor and one successor.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  branching : ∀ p ∈ F, ∀ v ∈ p.inside, ¬ ∃ a b, ∀ q ∈ F, v ∈ q.inside → q.Arc a v ∧ q.Arc v b
  /-- A sole child of the root cannot be an internal vertex.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  root : ¬ ∃ v, (∃ p ∈ F, v ∈ p.inside) ∧ ∀ q ∈ F, q.Arc 0 v

private theorem reduced_of_normal {F : Family} (h : Normal F) (hc : PathClosed F)
    {X : Finset ℕ} (hx : X.Nonempty) (he : taxa F = X) : NetworkOn F X where
  toPathClosed := hc
  nonempty := hx
  labels := he
  branching p hp v hv hab := h _ (.suppress ⟨p, hp, hv⟩ ⟨(p.bounds v hv).1,
    fun q hq htip => hc.terminal q hq p hp (htip ▸ hv), hab⟩)
  root := by
    rintro ⟨v, ⟨p, hp, hv⟩, hall⟩
    apply h _ (.reroot ⟨p, hp, hv⟩ ?_)
    intro q hq
    have hn : v ≠ q.tip := fun heq => hc.terminal q hq p hp (heq ▸ hv)
    simpa [Route.vertices, (p.bounds v hv).1.ne', hn] using (hall q hq).2.1

/-- If `F` represents a finite phylogenetic network on `X` and `Y` is a nonempty subset of
`X`, its restriction represents a phylogenetic network on exactly `Y`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem NetworkOn.of_restrict {F : Finset Route} {X Y : Finset ℕ} (h : NetworkOn F X)
    (hY : Y.Nonempty) (hYX : Y ⊆ X) : NetworkOn (restrict F Y) Y := by
  exact reduced_of_normal (nf_spec _).2
    (closed_steps (nf_spec _).1 (closed_select h.toPathClosed Y)) hY
    ((taxa_restrict F Y).trans (by rw [h.labels, Finset.inter_eq_right.mpr hYX]))

/-- For a finite phylogenetic network `F` on `X`, restricting to all of `X` gives back `F`
if and only if `F` is recoverable. Equality uses topological coordinates with root `0`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem NetworkOn.restrict_self_iff {F : Finset Route} {X : Finset ℕ} (h : NetworkOn F X) :
    restrict F X = F ↔ Recoverable F := by
  constructor
  · intro he; exact he ▸ recoverable_restrict F X
  · intro hr
    have hn : Normal F := by
      intro G hs
      cases hs with
      | suppress hp hu => obtain ⟨p, hp, hv⟩ := hp; exact h.branching p hp _ hv hu.2.2
      | reroot hp hc => obtain ⟨p, hp, hv⟩ := hp; exact hr p hp _ hv hc
    unfold restrict
    rw [← h.labels, select_taxa]
    exact nf_unique .refl hn

/-- A **trinet** is a finite phylogenetic network whose set of terminal taxa has cardinality
three. The root is not one of those taxa.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions and Introduction. -/
def IsTrinet (F : Finset Route) : Prop := NetworkOn F (taxa F) ∧ (taxa F).card = 3

/-- Restricting a phylogenetic network on `X` to any three-element subset `Y ⊆ X` produces
a trinet on those taxa, including when `Y = X`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Introduction and Mathematical Definitions. -/
theorem NetworkOn.isTrinet_restrict {F : Finset Route} {X Y : Finset ℕ} (h : NetworkOn F X)
    (hYX : Y ⊆ X) (h3 : Y.card = 3) : IsTrinet (restrict F Y) := by
  have hY := h.of_restrict (Finset.card_pos.mp (by omega)) hYX
  unfold IsTrinet
  rw [hY.labels]
  exact ⟨hY, h3⟩

/-- **Paths below the lowest stable ancestor.** Select the paths ending in `Y`, discard their
prefixes through the lowest stable ancestor, and give that ancestor the new root coordinate
`0`. The terminal taxon remains even for a singleton selection. This is the first stage of
restriction, before suppressing vertices or identifying parallel arcs.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
@[no_expose] noncomputable def belowLSA (F : Finset Route) (Y : Finset ℕ) : Finset Route :=
  cut (select F Y) (lowestStableAncestor F Y)

/-- For a finite path family `F`, `q` is a retained path below the lowest stable ancestor of
`Y` exactly when its terminal taxon is that of an original selected path and its internal
vertices are precisely that path's vertices strictly below the ancestor.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
theorem mem_belowLSA {F : Finset Route} {Y : Finset ℕ} {q : Route} : q ∈ belowLSA F Y ↔
    ∃ p ∈ F, p.tip ∈ Y ∧ q.tip = p.tip ∧
      q.inside = p.inside.filter (lowestStableAncestor F Y < ·) := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp₀, ht⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hp₀, ht, rfl, by simp [Route.keep]⟩
  · rintro ⟨p, hp, hY, ht, hi⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hY⟩, ?_⟩
    apply Route.ext
    · exact ht.symm
    · simp [Route.keep, hi]

/-- A **single suppression** on finite path families removes an occurring internal vertex
`v` that is not a taxon and has the same predecessor `a` and successor `b` on every path
through it. Erasing `v` joins `a` to `b`; taking a set of the resulting routes identifies
coincident paths and hence parallel arcs. The root and terminal taxa never disappear.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def Suppresses (F G : Finset Route) : Prop :=
  ∃ v, (∃ p ∈ F, v ∈ p.inside) ∧ (∀ p ∈ F, v ≠ p.tip) ∧
    (∃ a b, ∀ p ∈ F, v ∈ p.inside → p.Arc a v ∧ p.Arc v b) ∧
    ∀ q, q ∈ G ↔ ∃ p ∈ F, q.tip = p.tip ∧ q.inside = p.inside.erase v

private theorem suppresses_iff {F G : Family} : Suppresses F G ↔
    ∃ v, Present F v ∧ Unary F v ∧ G = omitVertex F v := by
  have mem (v : ℕ) (q : Route) : q ∈ omitVertex F v ↔
      ∃ p ∈ F, q.tip = p.tip ∧ q.inside = p.inside.erase v := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact ⟨p, hp, rfl, by ext t; simp [Route.keep, and_comm]⟩
    · rintro ⟨p, hp, ht, hi⟩
      refine Finset.mem_image.mpr ⟨p, hp, Route.ext ht.symm ?_⟩
      ext t; simp [Route.keep, hi, and_comm]
  constructor
  · rintro ⟨v, ⟨p, hp, hv⟩, ht, hab, hh⟩
    exact ⟨v, ⟨p, hp, hv⟩, ⟨(p.bounds v hv).1, ht, hab⟩,
      Finset.ext fun q => (hh q).trans (mem v q).symm⟩
  · rintro ⟨v, hp, hu, rfl⟩
    exact ⟨v, hp, hu.2.1, hu.2.2, mem v⟩

private theorem cut_lowest {F : Family} {Y : Finset ℕ} :
    Steps (select F Y) (belowLSA F Y) ∧ Recoverable (belowLSA F Y) := by
  let S := select F Y
  let c := lowestStableAncestor F Y
  have hm : c ∈ stableSet S := Finset.max'_mem _ _
  have hle (v : ℕ) (hv : v ∈ stableSet S) : v ≤ c := Finset.le_max' _ _ hv
  change Steps S (cut S c) ∧ Recoverable (cut S c)
  constructor
  · rcases stable_mem.mp hm with h | ⟨hp, hc⟩
    · have h' : cut S c = S :=
        project_eq_self S _ fun p _ v hv => by simpa [h] using (p.bounds v hv).1
      rw [h']
    · exact .single (.reroot hp hc)
  · intro p hp v hv hall
    have hc := present_project.mp (show Present (cut S c) v from ⟨p, hp, hv⟩)
    have hvS : Common S v := fun q hq =>
      (Finset.mem_filter.mp (hall (q.keep _) (Finset.mem_image_of_mem _ hq))).1
    exact (not_lt_of_ge (hle v (stable_mem.mpr (Or.inr ⟨hc.1, hvS⟩))))
      (of_decide_eq_true hc.2)

private theorem recoverable_project {F : Family} (h : Recoverable F) (s : ℕ → Bool) :
    Recoverable (project F s) := by
  intro p hp v hv hh
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  apply h q hq v (Finset.mem_filter.mp hv).1
  exact fun r hr => (Finset.mem_filter.mp (hh (r.keep s) (Finset.mem_image_of_mem _ hr))).1

private theorem suppressions_of_steps {F G : Family} (h : Steps F G) (hr : Recoverable F) :
    Relation.ReflTransGen Suppresses F G ∧ Recoverable G := by
  induction h with
  | refl => exact ⟨.refl, hr⟩
  | tail _ hs ih =>
    cases hs with
    | suppress hp hu =>
      exact ⟨ih.1.tail (suppresses_iff.mpr ⟨_, hp, hu, rfl⟩), recoverable_project ih.2 _⟩
    | reroot hp hc => obtain ⟨p, hy, hv⟩ := hp; exact (ih.2 p hy _ hv hc).elim

/-- **Two-stage specification and order independence.** For any finite path family and taxon
selection, restriction is the unique terminal result of repeated single-vertex suppressions
after deleting everything outside the selected paths below their lowest stable ancestor.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions; uniqueness
of the result is derived here. -/
theorem restrict_eq_iff {F G : Finset Route} {Y : Finset ℕ} : restrict F Y = G ↔
    Relation.ReflTransGen Suppresses (belowLSA F Y) G ∧ (∀ H, ¬ Suppresses G H) := by
  obtain ⟨hS, hR⟩ := cut_lowest (F := F) (Y := Y)
  have hthin {A B : Family} (h : Suppresses A B) : Step A B := by
    obtain ⟨v, hp, hu, rfl⟩ := suppresses_iff.mp h; exact .suppress hp hu
  constructor
  · rintro rfl
    have hu := nf_unique (hS.trans (nf_spec _).1) (nf_spec _).2
    change Relation.ReflTransGen Suppresses _ (nf (select F Y)) ∧ _
    rw [hu]
    exact ⟨(suppressions_of_steps (nf_spec _).1 hR).1, fun H hh =>
      (nf_spec _).2 H (hthin hh)⟩
  · rintro ⟨hs, hstop⟩
    have hsteps : Steps (belowLSA F Y) G := Relation.ReflTransGen.mono (fun _ _ h => hthin h) _ _ hs
    have hr := (suppressions_of_steps hsteps hR).2
    apply nf_unique (hS.trans hsteps)
    intro H h
    cases h with
    | suppress hp hu => exact hstop _ (suppresses_iff.mpr ⟨_, hp, hu, rfl⟩)
    | reroot hp hc => obtain ⟨p, hy, hv⟩ := hp; exact hr p hy _ hv hc

/-- A vertex bijection `e` matches two root-to-leaf paths when it fixes the root `0`, sends the
tip and interior of the first onto those of the second, and preserves their order. No ordering
of vertices on different branches is part of a network isomorphism.
Sources: path formulation of digraph isomorphism in Huber, van Iersel, Moulton and Wu
(2015), Mathematical Definitions. -/
structure Route.Matches (e : ℕ ≃ ℕ) (p q : Route) : Prop where
  /-- The root of the source path maps to the root of the target path.
Sources: Huber et al. (2015), Mathematical Definitions, Digraphs. -/
  root : e 0 = 0
  /-- The terminal coordinate is carried to the terminal coordinate.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  tip : q.tip = e p.tip
  /-- Precisely corresponding vertices occur internally.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  inside : ∀ v, e v ∈ q.inside ↔ v ∈ p.inside
  /-- The orientation of the path is preserved.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  order : ∀ a ∈ p.vertices, ∀ b ∈ p.vertices, e a < e b ↔ a < b

private theorem matches_vertices {e : ℕ ≃ ℕ} {p q : Route} (h : p.Matches e q)
    (v : ℕ) : e v ∈ q.vertices ↔ v ∈ p.vertices := by
  simp only [Route.vertices, Finset.mem_insert, h.inside, h.tip, e.injective.eq_iff]
  rw [show e v = 0 ↔ v = 0 from
    ⟨fun hv => e.injective (hv.trans h.root.symm), fun hv => hv ▸ h.root⟩]

private theorem matches_symm {e : ℕ ≃ ℕ} {p q : Route} (h : p.Matches e q) :
    q.Matches e.symm p := by
  refine ⟨by simpa only [h.root] using e.symm_apply_apply 0, by simp [h.tip], ?_, ?_⟩
  · intro v; obtain ⟨t, rfl⟩ := e.surjective v; simpa using (h.inside t).symm
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    simpa using (h.order a ((matches_vertices h _).1 ha) b ((matches_vertices h _).1 hb)).symm

private theorem matches_arc {e : ℕ ≃ ℕ} {p q : Route} (h : p.Matches e q)
    {a b : ℕ} (ha : p.Arc a b) : q.Arc (e a) (e b) := by
  refine ⟨(matches_vertices h _).2 ha.1, (matches_vertices h _).2 ha.2.1,
    (h.order _ ha.1 _ ha.2.1).2 ha.2.2.1, ?_⟩
  intro t ht hat htb
  obtain ⟨t, rfl⟩ := e.surjective t
  have ht' := (matches_vertices h _).1 ht
  exact ha.2.2.2 _ ht' ((h.order _ ha.1 _ ht').1 hat) ((h.order _ ht' _ ha.2.1).1 htb)

private theorem matches_keep {e : ℕ ≃ ℕ} {p q : Route} (h : p.Matches e q) {s t : ℕ → Bool}
    (hs : ∀ v ∈ p.inside, s v = t (e v)) : (p.keep s).Matches e (q.keep t) := by
  refine ⟨h.root, h.tip, ?_, ?_⟩
  · intro v; simp +contextual [Route.keep, h.inside, hs]
  · intro a ha b hb; exact h.order a ((keep_vertices ..).1 ha).1 b ((keep_vertices ..).1 hb).1

private structure Tracks (e : ℕ ≃ ℕ) (F G : Family) : Prop where
  root : e 0 = 0
  forth : ∀ p ∈ F, ∃ q ∈ G, p.Matches e q
  back : ∀ q ∈ G, ∃ p ∈ F, p.Matches e q

private theorem Tracks.reverse {F G : Family} {e : ℕ ≃ ℕ} (h : Tracks e F G) :
    Tracks e.symm G F := by
  refine ⟨by simpa only [h.root] using e.symm_apply_apply 0, ?_, ?_⟩
  · intro q hq; obtain ⟨p, hp, hm⟩ := h.back q hq; exact ⟨p, hp, matches_symm hm⟩
  · intro p hp; obtain ⟨q, hq, hm⟩ := h.forth p hp; exact ⟨q, hq, matches_symm hm⟩

private theorem Tracks.project {F G : Family} {e : ℕ ≃ ℕ} (h : Tracks e F G) (s t : ℕ → Bool)
    (hm : ∀ p ∈ F, ∀ v ∈ p.inside, s v = t (e v)) : Tracks e (project F s) (project G t) := by
  refine ⟨h.root, ?_, ?_⟩
  · intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hh⟩ := h.forth p₀ hp₀
    exact ⟨q.keep t, Finset.mem_image_of_mem _ hq, matches_keep hh (hm p₀ hp₀)⟩
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p, hp, hh⟩ := h.back q₀ hq₀
    exact ⟨p.keep s, Finset.mem_image_of_mem _ hp, matches_keep hh (hm p hp)⟩

private theorem Tracks.step {F F' G : Family} {e : ℕ ≃ ℕ} (h : Tracks e F G) (hs : Step F F') :
    ∃ G', Step G G' ∧ Tracks e F' G' := by
  have present {v : ℕ} (hp : Present F v) : Present G (e v) := by
    obtain ⟨p, hy, hv⟩ := hp
    obtain ⟨q, hq, hh⟩ := h.forth p hy
    exact ⟨q, hq, (hh.inside v).2 hv⟩
  cases hs with
  | @suppress v hp hu =>
    obtain ⟨hv0, ht, a, b, hab⟩ := hu
    have he0 : 0 < e v := Nat.pos_of_ne_zero fun he => hv0.ne' (e.injective (he.trans h.root.symm))
    refine ⟨_, .suppress (present hp) ⟨he0, ?_, e a, e b, ?_⟩, ?_⟩
    · intro q hq; obtain ⟨p, hy, hh⟩ := h.back q hq
      rw [hh.tip]; exact fun he => ht p hy (e.injective he)
    · intro q hq hv
      obtain ⟨p, hy, hh⟩ := h.back q hq
      obtain ⟨ha, hb⟩ := hab p hy ((hh.inside _).1 hv)
      exact ⟨matches_arc hh ha, matches_arc hh hb⟩
    · exact h.project _ _ (fun _ _ _ _ => by simp)
  | @reroot c pc hc =>
    refine ⟨_, .reroot (present pc) ?_, ?_⟩
    · intro q hq; obtain ⟨p, hy, hh⟩ := h.back q hq; exact (hh.inside _).2 (hc p hy)
    · apply h.project
      intro p hp v hv
      obtain ⟨q, _, hh⟩ := h.forth p hp
      simp only [decide_eq_decide]
      exact (hh.order c (by simp [Route.vertices, hc p hp]) v (by simp [Route.vertices, hv])).symm

private theorem Tracks.steps {F F' G : Family} {e : ℕ ≃ ℕ} (h : Tracks e F G)
    (hs : Steps F F') :
    ∃ G', Steps G G' ∧ Tracks e F' G' := by
  induction hs with
  | refl => exact ⟨G, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨H, hGH, hh⟩ := ih
    obtain ⟨H', hH, hh'⟩ := hh.step hstep
    exact ⟨H', hGH.tail hH, hh'⟩

private theorem Tracks.restrict {F G : Family} {e : ℕ ≃ ℕ} (i : Tracks e F G)
    {Y Z : Finset ℕ} (hYZ : ∀ v, v ∈ Y ↔ e v ∈ Z) : Tracks e (restrict F Y) (restrict G Z) := by
  have h : Tracks e (select F Y) (select G Z) := by
    refine ⟨i.root, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp₀, ht⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, hq, hh⟩ := i.forth p hp₀
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hh.tip.symm ▸ (hYZ _).mp ht⟩, hh⟩
    · intro q hq
      obtain ⟨hq₀, ht⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, hh⟩ := i.back q hq₀
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, (hYZ _).mpr (hh.tip ▸ ht)⟩, hh⟩
  obtain ⟨H, hs, hi⟩ := h.steps (nf_spec _).1
  have hnorm : Normal H := by
    intro K hK
    obtain ⟨_, hh, _⟩ := hi.reverse.step hK
    exact (nf_spec _).2 _ hh
  exact (nf_unique hs hnorm).symm ▸ hi

/-- The directed graph of a finite path presentation has as vertices exactly the coordinates
occurring on a path (including root and tips), and as arcs the consecutive pairs on paths.
Adjacency is a relation, so repeated occurrences of an arc give a single arc.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
def digraph (F : Finset Route) : Digraph ↥(F.biUnion Route.vertices) where
  Adj u v := ∃ p ∈ F, p.Arc u.val v.val

/-- For every finite path presentation `F`, the resulting digraph is acyclic: each arc
strictly increases the topological coordinate.
Sources: derived here from Huber, van Iersel, Moulton and Wu (2015), Digraphs. -/
theorem digraph_isAcyclic (F : Finset Route) : (digraph F).IsAcyclic := by
  have inc {u v} (h : Relation.TransGen (digraph F).Adj u v) : u.val < v.val := by
    induction h with
    | single h => obtain ⟨_, _, hp⟩ := h; exact hp.2.2.1
    | tail _ h ih => obtain ⟨_, _, hp⟩ := h; exact ih.trans hp.2.2.1
  exact fun v h => (lt_irrefl v.val) (inc h)

/-- A vertex of a finite path presentation is a **reticulation** if two distinct parents
have arcs into it. This does not exclude leaves.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
def IsReticulation (F : Finset Route) (v : ↥(F.biUnion Route.vertices)) : Prop :=
  ∃ a b, a ≠ b ∧ (digraph F).Adj a v ∧ (digraph F).Adj b v

/-- A **phylogenetic tree** on `X` is a phylogenetic network on `X` with no reticulations.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def IsPhylogeneticTree (F : Finset Route) (X : Finset ℕ) : Prop :=
  NetworkOn F X ∧ ∀ v, ¬ IsReticulation F v

/-- A phylogenetic network on `X` is **binary** if its root has outdegree two and at each
interior vertex the sum of indegree and outdegree is three. No degree condition is imposed
on leaves by this binary convention.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
def IsBinary (F : Finset Route) (X : Finset ℕ) : Prop :=
  NetworkOn F X ∧ ∀ v : ↥(F.biUnion Route.vertices),
    (v.val = 0 → Nat.card {w // (digraph F).Adj v w} = 2) ∧
    (v.val ≠ 0 → v.val ∉ X →
      Nat.card {u // (digraph F).Adj u v} + Nat.card {w // (digraph F).Adj v w} = 3)

/-- A phylogenetic network on an arbitrary taxon type `X` consists of a finite network in
topological coordinates and a bijection from `X` to its terminal coordinates. In particular
taxa need not be natural numbers or carry an order.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
structure LabelledNetwork (X : Type*) where
  /-- All root-to-leaf paths in topological coordinates.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  paths : Finset Route
  /-- The path presentation satisfies the phylogenetic network conditions.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  network : NetworkOn paths (taxa paths)
  /-- Each taxon names exactly one leaf and every leaf has a name.
Sources: Huber et al. (2015), Mathematical Definitions (path coordinates as above). -/
  label : X ≃ ↥(taxa paths)

/-- On arbitrary taxon names, an induced subnetwork on a nonempty selection `Y` is the
restriction to the corresponding terminal coordinates, with the inherited labels on `Y`.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
noncomputable def LabelledNetwork.induce {X : Type*} (N : LabelledNetwork X) (Y : Finset X)
    (hne : Y.Nonempty) : LabelledNetwork ↥Y := by
  let f (x : X) := (N.label x).val
  let S := Y.image f
  have hS : S ⊆ taxa N.paths := by
    intro t ht; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact (N.label x).property
  have hn := N.network.of_restrict (hne.image f) hS
  let g (x : ↥Y) : ↥(taxa (restrict N.paths S)) :=
    ⟨f x.val, by rw [hn.labels]; exact Finset.mem_image_of_mem f x.property⟩
  refine ⟨restrict N.paths S, hn.labels.symm ▸ hn, Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro x y h
    have he : f x.val = f y.val := congrArg (fun z : ↥(taxa (restrict N.paths S)) => z.val) h
    exact Subtype.ext (N.label.injective (Subtype.ext he))
  · intro t
    have ht : t.val ∈ S := (congrArg (fun A : Finset ℕ => t.val ∈ A) hn.labels).mp t.property
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ht
    exact ⟨⟨x, hx⟩, Subtype.ext heq⟩

/-- A **leaf-fixing isomorphism** between networks `N` and `M` on the same taxon type `X`
fixes the root, maps the two families of ordered paths onto one another, and sends the leaf
of each taxon `x` to the leaf of that same `x`. The two leaf coordinates need not be equal.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Digraphs. -/
structure LeafIsomorphism {X : Type*} (N M : LabelledNetwork X) where
  /-- A bijection of vertex coordinates, with unused coordinates immaterial.
Sources: Huber et al. (2015), Mathematical Definitions. -/
  vertex : ℕ ≃ ℕ
  /-- The vertex bijection fixes the root coordinate.
Sources: Huber et al. (2015), Mathematical Definitions. -/
  root : vertex 0 = 0
  /-- Each taxon is fixed as a label, not necessarily as a coordinate.
Sources: Huber et al. (2015), Mathematical Definitions. -/
  leaves : ∀ x, vertex (N.label x).val = (M.label x).val
  /-- Every path in the first network has an image in the second.
Sources: Huber et al. (2015), Mathematical Definitions. -/
  forth : ∀ p ∈ N.paths, ∃ q ∈ M.paths, p.Matches vertex q
  /-- Every path in the second network is such an image.
Sources: Huber et al. (2015), Mathematical Definitions. -/
  back : ∀ q ∈ M.paths, ∃ p ∈ N.paths, p.Matches vertex q

/-- For any nonempty finite selection `Y` of taxon names, a leaf-fixing isomorphism of
networks on `X` induces a leaf-fixing isomorphism of the restrictions on `Y`. The vertex
bijection transports the two coordinate selections while preserving each common taxon name.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Lemma 1. -/
@[no_expose] noncomputable def LeafIsomorphism.restrictTo {X : Type*} {N M : LabelledNetwork X}
    (i : LeafIsomorphism N M) (Y : Finset X) (hY : Y.Nonempty) :
    LeafIsomorphism (N.induce Y hY) (M.induce Y hY) := by
  let A := Y.image (fun x => (N.label x).val)
  let B := Y.image (fun x => (M.label x).val)
  have hAB (v : ℕ) : v ∈ A ↔ i.vertex v ∈ B := by
    constructor
    · intro hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨x, hx, (i.leaves x).symm⟩
    · intro hv; obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨x, hx, i.vertex.injective ((i.leaves x).trans he)⟩
  have tr : Tracks i.vertex N.paths M.paths := ⟨i.root, i.forth, i.back⟩
  have hr := tr.restrict hAB
  exact ⟨i.vertex, i.root, fun x => i.leaves x.val, hr.forth, hr.back⟩

/-- Two networks on the same taxon type are network-equivalent when their restrictions to
every nonempty proper selection of those taxa are isomorphic by a label-preserving map.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions. -/
def NetworkEquivalent {X : Type*} (N M : LabelledNetwork X) : Prop :=
  ∀ (Y : Finset X) (hY : Y.Nonempty), (∃ x, x ∉ Y) →
    Nonempty (LeafIsomorphism (N.induce Y hY) (M.induce Y hY))

/-- Label-preserving isomorphic networks on a common taxon type are network-equivalent.
This also covers the recoverable networks of Lemma 1: path transport needs no recoverability.
Sources: Huber, van Iersel, Moulton and Wu (2015), Mathematical Definitions, Lemma 1. -/
theorem LeafIsomorphism.networkEquivalent {X : Type*} {N M : LabelledNetwork X}
    (i : LeafIsomorphism N M) : NetworkEquivalent N M := fun Y hY _ => ⟨i.restrictTo Y hY⟩

end Phylogenetics.InducedSubnetwork
