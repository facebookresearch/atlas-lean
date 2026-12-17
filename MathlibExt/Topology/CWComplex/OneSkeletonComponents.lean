/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Graph
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Components of the one-skeleton of a CW complex

Paths between vertices in a classical Hausdorff CW complex detect precisely the finite walks
of its one-skeleton graph. Higher cells neither merge components nor create new ones.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  pp. 5–7 and Appendix, Exercise 3, p. 529. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Metric Topology

namespace Topology.CWComplex.OneSkeletonGraph

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
local notation:max "Sk " n:max => (skeleton C ((n : ℕ) : ℕ∞) : Set X)

private abbrev point (v : cell C 0) : X := map 0 v ![]

omit [T2Space X] in
private theorem disk_connected (n : ℕ) (j : cell C n) : IsPathConnected (closedCell n j) :=
  ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one⟩).image' (RelCWComplex.continuousOn n j)

omit [T2Space X] in
private theorem sphere_connected (n : ℕ) (hn : 1 < n) (j : cell C n) :
    IsPreconnected (cellFrontier n j) :=
  ((isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simpa using hn))
    (0 : Fin n → ℝ) zero_le_one).image' ((RelCWComplex.continuousOn n j).mono
      sphere_subset_closedBall)).isConnected.isPreconnected

-- The weak topology tests a cellwise constant two-colouring without any local finiteness.
private theorem continuous_colour (f : X → Bool)
    (h : ∀ n (j : cell C n), ∃ b, ∀ x ∈ closedCell n j, f x = b) : ContinuousOn f C := by
  rw [continuousOn_iff_continuous_domRestrict]; apply continuous_iff_isClosed.mpr; intro U _
  let T := C ∩ f ⁻¹' U
  have hc : IsClosed T := by
    apply (CWComplex.closed C T inter_subset_left).mpr
    intro n j; obtain ⟨b, hb⟩ := h n j
    by_cases hu : b ∈ U
    · have sub : closedCell n j ⊆ T := fun x hx ↦
        ⟨closedCell_subset_complex n j hx, show f x ∈ U by rwa [hb x hx]⟩
      rw [inter_eq_right.mpr sub]
      exact isClosed_closedCell
    · rw [show T ∩ closedCell n j = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx ↦ hu ((hb x hx.2) ▸ hx.1.2))]; exact isClosed_empty
  convert hc.preimage (continuous_subtype_val (p := (· ∈ C))) using 1
  ext x; exact ⟨fun hx ↦ ⟨x.2, hx⟩, And.right⟩

private structure Layer (v : cell C 0 → Bool) (n : ℕ) where
  colour : X → Bool
  vertex : ∀ j, colour (point C j) = v j
  constant : ∀ m ≤ n, ∀ j : cell C m, ∃ b, ∀ x ∈ closedCell m j, colour x = b

private def first (v : cell C 0 → Bool) : Layer C v 0 := by
  classical
  let f (x : X) := if h : ∃ j, point C j = x then v h.choose else false
  have he (j) : f (point C j) = v j := by
    have h : ∃ k, point C k = point C j := ⟨j, rfl⟩
    exact (dite_eq_left h).trans (congrArg v (RelCWComplex.injective_map_zero C h.choose_spec))
  refine ⟨f, he, ?_⟩
  rintro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
  intro j; refine ⟨v j, fun x hx ↦ ?_⟩; rw [closedCell_zero_eq_singleton] at hx; exact hx ▸ he j

private theorem extend {v : cell C 0 → Bool} (hv : ∀ a b, (OneSkeletonGraph C).Adj a b → v a = v b)
    {n : ℕ} (F : Layer C v n) : ∃ G : Layer C v (n + 1), EqOn G.colour F.colour (Sk n) := by
  classical
  have hc : ContinuousOn F.colour (Sk n) := by
    apply continuous_colour (Sk n) F.colour
    intro m j; rw [RelCWComplex.Subcomplex.closedCell_eq]
    obtain ⟨i, hi⟩ := j
    have hm : (m : ℕ∞) < (n : ℕ∞) + 1 := by simpa [skeleton, RelCWComplex.skeletonLT_I] using hi
    exact F.constant m (Nat.lt_succ_iff.mp (by exact_mod_cast hm)) i
  have hf (i : cell C (n + 1)) : ∃ b, ∀ x ∈ cellFrontier (n + 1) i, F.colour x = b := by
    cases n with
    | zero =>
      obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq i
      have he := hv a b ⟨i, hab⟩
      refine ⟨v a, ?_⟩; rw [hab, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
      rintro x (h | h)
      · exact h ▸ F.vertex a
      · exact h ▸ (F.vertex b).trans he.symm
    | succ n =>
      have h := (sphere_connected C _ (by omega) i).image F.colour
        (hc.mono (cellFrontier_subset_skeleton _ i))
      obtain ⟨z, hz⟩ := RelCWComplex.nonempty_cellFrontier (by omega) i
      exact ⟨F.colour z, fun x hx ↦ h.subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)⟩
  choose b hb using hf
  let g (x : X) := if x ∈ Sk n then F.colour x else
    if h : ∃ j : cell C (n + 1), x ∈ openCell _ j then b h.choose else false
  have hg (x) (hx : x ∈ Sk n) : g x = F.colour x := by dsimp only [g]; rw [ite_eq_left hx]
  refine ⟨⟨g, fun j ↦ (hg _ (closedCell_subset_skeleton 0 j |>.trans (skeleton_mono (C := C) bot_le)
    (by rw [closedCell_zero_eq_singleton]; rfl))).trans (F.vertex j), ?_⟩, fun _ hx ↦ hg _ hx⟩
  intro m hm j
  rcases Nat.lt_or_eq_of_le hm with h | rfl
  · have hl : m ≤ n := by omega
    obtain ⟨t, ht⟩ := F.constant m hl j
    have hs := (closedCell_subset_skeleton m j).trans
      (skeleton_mono (C := C) (show (m : ℕ∞) ≤ n by exact_mod_cast hl))
    exact ⟨t, fun x hx ↦ (hg _ (hs hx)).trans (ht x hx)⟩
  · refine ⟨b j, ?_⟩; intro x hx
    rw [← cellFrontier_union_openCell_eq_closedCell] at hx
    rcases hx with hs | ho
    · exact (hg x (cellFrontier_subset_skeleton n j hs)).trans (hb j x hs)
    · have lt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast n.lt_succ_self
      have hn : x ∉ Sk n := (disjoint_skeleton_openCell (j := j) lt).notMem_of_mem_right ho
      have he : ∃ k : cell C (n + 1), x ∈ openCell _ k := ⟨j, ho⟩
      have ej : he.choose = j := by
        by_contra ne
        exact (disjoint_openCell_of_ne (fun e ↦ ne (sigma_mk_injective e))).notMem_of_mem_left
          he.choose_spec ho
      dsimp only [g]; rw [ite_eq_right hn, dite_eq_left he, ej]

-- Compatible colours at the finite stages define a continuous colour on the full carrier.
private theorem vertex_separation (v : cell C 0 → Bool)
    (hv : ∀ a b, (OneSkeletonGraph C).Adj a b → v a = v b) :
    ∃ f : X → Bool, ContinuousOn f C ∧ ∀ j, f (point C j) = v j := by
  classical
  let F : (n : ℕ) → Layer C v n := Nat.rec (first C v) (fun _ L ↦ (extend C hv L).choose)
  have step (n : ℕ) : EqOn (F (n + 1)).colour (F n).colour (Sk n) := (extend C hv (F n)).choose_spec
  have stable (n m : ℕ) (hle : n ≤ m) : EqOn (F m).colour (F n).colour (Sk n) := by
    induction m, hle using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ m hm ih =>
      exact fun x hx ↦ (step m (skeleton_mono (by exact_mod_cast hm) hx)).trans (ih hx)
  let f (x : X) := if h : ∃ n : ℕ, x ∈ Sk n then (F h.choose).colour x else false
  have agree (n : ℕ) (x : X) (hx : x ∈ Sk n) : f x = (F n).colour x := by
    have h : ∃ k : ℕ, x ∈ Sk k := ⟨n, hx⟩
    dsimp only [f]; rw [dite_eq_left h]
    exact (stable h.choose (max h.choose n) (le_max_left ..) h.choose_spec).symm.trans
      (stable n _ (le_max_right ..) hx)
  refine ⟨f, continuous_colour C f ?_, fun j ↦ (agree 0 _ (closedCell_subset_skeleton 0 j
    (by rw [closedCell_zero_eq_singleton]; rfl))).trans ((F 0).vertex j)⟩
  intro n j; obtain ⟨b, hb⟩ := (F n).constant n le_rfl j
  exact ⟨b, fun x hx ↦ (agree n x (closedCell_subset_skeleton n j hx)).trans (hb x hx)⟩

-- Every point in a skeleton can reach a vertex without leaving that same skeleton.
private theorem anchor (n : ℕ) {x : X} (hx : x ∈ Sk n) :
    ∃ v : cell C 0, JoinedIn (Sk n) x (point C v) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeleton_iff.mp hx
    obtain rfl : m = 0 := by exact_mod_cast (show (m : ℕ∞) = 0 from le_antisymm hm bot_le)
    rw [openCell_zero_eq_singleton] at hi
    obtain rfl := mem_singleton_iff.mp hi
    exact ⟨i, JoinedIn.refl hx⟩
  | succ n ih =>
    have sub : Sk n ⊆ Sk (n + 1) := skeleton_mono (by exact_mod_cast n.le_succ)
    simp only [Nat.cast_add, Nat.cast_one] at hx
    rw [← RelCWComplex.skeleton_union_iUnion_closedCell_eq_skeleton_succ] at hx
    rcases hx with ho | he
    · obtain ⟨v, hv⟩ := ih ho; exact ⟨v, hv.mono sub⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp he
      obtain ⟨z, hz⟩ := RelCWComplex.nonempty_cellFrontier (by omega) i
      obtain ⟨v, hv⟩ := ih (cellFrontier_subset_skeleton n i hz)
      have path := (disk_connected C _ i).joinedIn x hi z (cellFrontier_subset_closedCell _ i hz)
      exact ⟨v, (path.mono (closedCell_subset_skeleton _ i)).trans (hv.mono sub)⟩

private theorem vertex_mem (v : cell C 0) : point C v ∈ Sk 1 := by
  apply skeleton_mono (C := C) (show (0 : ℕ∞) ≤ 1 from bot_le)
  apply closedCell_subset_skeleton 0 v; rw [closedCell_zero_eq_singleton]; rfl

-- Regard a zero-cell as a point of the carrier.
def vertexPoint (v : cell C 0) : C := ⟨point C v, (skeleton C 1).subset_complex (vertex_mem C v)⟩

@[simp] theorem vertexPoint_val (v : cell C 0) : (vertexPoint C v).val = map 0 v ![] := by
  unfold vertexPoint; rfl

private abbrev G := (OneSkeletonGraph C).toSimpleGraph
private abbrev vertex (v : cell C 0) : (OneSkeletonGraph C).vertexSet := ⟨v, trivial⟩

private theorem edge_path {u v : cell C 0} (h : (OneSkeletonGraph C).Adj u v) :
    JoinedIn (Sk 1) (point C u) (point C v) := by
  obtain ⟨e, he⟩ := h
  have ends := (isLink_iff_pair e u v).mp he
  have hit (p : X) (hp : p ∈ ({point C u, point C v} : Set X)) : p ∈ closedCell 1 e :=
    cellFrontier_subset_closedCell _ e (ends ▸ hp)
  exact ((disk_connected C 1 e).joinedIn _ (hit _ (by simp)) _ (hit _ (by simp))).mono
    (closedCell_subset_skeleton 1 e)

private theorem walk_path {a b : (OneSkeletonGraph C).vertexSet} (p : (G C).Reachable a b) :
    JoinedIn (Sk 1) (point C a.val) (point C b.val) := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact JoinedIn.refl (vertex_mem C _)
  | cons h _ ih => exact (edge_path C h.2).trans ih

/-- **Vertex paths are detected by finite edge walks.** In a classical CW complex $C$ in a
Hausdorff space, two vertices can be joined by a path in $C$ if and only if they are connected
by a finite walk in the one-skeleton graph. Forgetting loops and parallel edges does not
change reachability.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Example 0.1, p. 6 (the one-skeleton as a graph), and Appendix,
Exercise 3, p. 529 (path-connectedness of the one-skeleton). The vertexwise criterion is
derived here. -/
theorem joined_iff_reachable (a b : (OneSkeletonGraph C).vertexSet) :
    Joined (vertexPoint C a.val) (vertexPoint C b.val) ↔
      (OneSkeletonGraph C).toSimpleGraph.Reachable a b := by
  classical
  constructor
  · intro hj
    let c (v : cell C 0) := decide ((G C).Reachable a (vertex C v))
    have stable (u v : cell C 0) (hadj : (OneSkeletonGraph C).Adj u v) : c u = c v := by
      by_cases h : u = v
      · rw [h]
      · have e : (G C).Adj (vertex C u) (vertex C v) := ⟨fun he ↦ h (congrArg Subtype.val he), hadj⟩
        exact congrArg (fun q : Prop ↦ @decide q (Classical.propDecidable q))
          (propext ⟨fun r ↦ r.trans e.reachable, fun r ↦ r.trans e.reachable.symm⟩)
    obtain ⟨f, hf, hv⟩ := vertex_separation C c stable
    obtain ⟨p⟩ := hj.map (continuousOn_iff_continuous_domRestrict.mp hf)
    have ep := (isPreconnected_range p.continuous).subsingleton
      (Set.mem_range_self (f := ⇑p) 0) (Set.mem_range_self (f := ⇑p) 1)
    have eq : f (point C a.val) = f (point C b.val) := p.source.symm.trans (ep.trans p.target)
    rw [hv, hv] at eq
    have ha : c a.val = true := decide_eq_true (SimpleGraph.Reachable.refl a)
    exact of_decide_eq_true (eq ▸ ha : c b.val = true)
  · intro h; exact ((walk_path C h).mono (skeleton C 1).subset_complex).joined_subtype

/-- **Graph components classify the path components of a CW complex.** For a classical CW
complex $C$ in a Hausdorff space, sending each vertex to its path component gives a bijection
from connected components of its one-skeleton graph to path components of $C$. This includes
the empty complex and permits arbitrary numbers of cells in every dimension.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529, for the path-connectedness criterion. This is
the componentwise form, using the graph description of Chapter 0, Example 0.1, p. 6. -/
def componentEquiv : (OneSkeletonGraph C).toSimpleGraph.ConnectedComponent ≃ ZerothHomotopy C := by
  let f : (G C).ConnectedComponent → ZerothHomotopy C :=
    Quot.lift (fun v ↦ ZerothHomotopy.mk (vertexPoint C v.val)) (fun a b p ↦
      Quotient.sound ((joined_iff_reachable C a b).mpr p))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b; induction a using SimpleGraph.ConnectedComponent.ind with | _ u => ?_
    induction b using SimpleGraph.ConnectedComponent.ind with | _ v => ?_
    intro h
    exact SimpleGraph.ConnectedComponent.sound ((joined_iff_reachable C u v).mp (Quotient.exact h))
  · intro c; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    have h := RelCWComplex.iUnion_skeleton_eq_complex (C := C)
    have mem : x.val ∈ ⋃ n : ℕ, Sk n := h.ge x.2
    obtain ⟨n, hn⟩ := mem_iUnion.mp mem
    obtain ⟨v, hv⟩ := anchor C n hn
    exact ⟨(G C).connectedComponentMk (vertex C v), Quotient.sound
      ((hv.mono (skeleton C n).subset_complex).symm.joined_subtype)⟩

@[simp] theorem componentEquiv_mk (v : (OneSkeletonGraph C).vertexSet) :
    componentEquiv C ((OneSkeletonGraph C).toSimpleGraph.connectedComponentMk v) =
      ZerothHomotopy.mk (vertexPoint C v.val) := by rfl

private theorem vertex_in_component {x : X} (hx : x ∈ C) :
    ∃ v : cell C 0, JoinedIn C x (point C v) := by
  have h : x ∈ ⋃ n : ℕ, Sk n := (RelCWComplex.iUnion_skeleton_eq_complex (C := C)).ge hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  obtain ⟨v, hv⟩ := anchor C n hn; exact ⟨v, hv.mono (skeleton C n).subset_complex⟩

private theorem within {x y : X} (hx : x ∈ Sk 1) (hy : y ∈ Sk 1) (p : JoinedIn C x y) :
    JoinedIn (Sk 1) x y := by
  obtain ⟨u, hu⟩ := anchor C 1 hx; obtain ⟨v, hv⟩ := anchor C 1 hy
  have h := ((hu.mono (skeleton C 1).subset_complex).symm.trans p).trans
    (hv.mono (skeleton C 1).subset_complex)
  have walk := (joined_iff_reachable C (vertex C u) (vertex C v)).mp h.joined_subtype
  exact (hu.trans (walk_path C walk)).trans hv.symm

/-- **The one-skeleton inclusion is bijective on path components.** For a classical CW complex
$C$ in a Hausdorff space, the inclusion $C^1\hookrightarrow C$ induces a bijection on path
components. Its value on the class of a point of $C^1$ is the class of that same point in $C$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529, for the path-connectedness criterion; the
bijection here is its componentwise refinement. -/
theorem bijective_oneSkeleton_components : Function.Bijective (TopCat.zerothHomotopyMap
    (TopCat.ofHom (⟨Set.inclusion (skeleton C 1).subset_complex, continuous_inclusion _⟩ :
      C((skeleton C 1 : Set X), C)))) := by
  constructor
  · intro a b; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    intro h; apply Quotient.sound
    apply (within C x.2 y.2 _).joined_subtype
    exact (joinedIn_iff_joined ((skeleton C 1).subset_complex x.2)
      ((skeleton C 1).subset_complex y.2)).mpr (Quotient.exact h)
  · intro b; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨v, hv⟩ := vertex_in_component C x.2
    exact ⟨ZerothHomotopy.mk (⟨point C v, vertex_mem C v⟩ : Sk 1),
      Quotient.sound hv.symm.joined_subtype⟩

/-- **A CW complex is path-connected exactly when its one-skeleton is.** For a classical CW
complex in a Hausdorff space, path-connectedness of its carrier is equivalent to
path-connectedness of the one-skeleton with its subspace topology. Both sides require a
nonempty space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529. -/
theorem isPathConnected_iff_oneSkeleton :
    IsPathConnected C ↔ IsPathConnected (skeleton C 1 : Set X) := by
  constructor
  · intro h; obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨v, _⟩ := vertex_in_component C hx
    exact isPathConnected_iff.mpr ⟨⟨_, vertex_mem C v⟩, fun a ha b hb ↦ within C ha hb
      (h.joinedIn _ ((skeleton C 1).subset_complex ha) _ ((skeleton C 1).subset_complex hb))⟩
  · intro h; refine isPathConnected_iff.mpr ⟨h.nonempty.mono (skeleton C 1).subset_complex, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu⟩ := vertex_in_component C hx; obtain ⟨v, hv⟩ := vertex_in_component C hy
    exact (hu.trans ((h.joinedIn _ (vertex_mem C u) _ (vertex_mem C v)).mono
      (skeleton C 1).subset_complex)).trans hv.symm

end Topology.CWComplex.OneSkeletonGraph
