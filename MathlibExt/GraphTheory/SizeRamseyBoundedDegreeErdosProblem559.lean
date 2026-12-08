/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Lattice.Nat
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Size Ramsey numbers of bounded-degree graphs (Erdős Problem 559)

Erdős Problem 559 (Beck): let `R̂(G)` be the size Ramsey number, the minimal number of edges `m`
such that there is a graph `H` with `m` edges that is Ramsey for `G`. If `G` has `n` vertices and
maximum degree `d`, is `R̂(G) ≪_d n`?

This module defines `IsRamseyFor` (`H` is Ramsey for `G`), the size Ramsey number `sizeRamsey`
(hosts are finite graphs on `Fin N`) and the proposition `sizeRamseyLinearBoundedDegree`
(`∀ d, ∃ C, R̂(G) ≤ C n` for every graph `G` on `Fin n` of maximum degree at most `d`), and proves
`sizeRamseyLinearBoundedDegree_refuted`: the proposition is false, already for `d = 4`. A copy of
`G` is a subgraph, not necessarily induced: every red/blue colouring of the edges of `H` (red
`R ≤ H`, blue `H \ R`) has a monochromatic copy of `G`. Compared with the formal-conjectures
statement `ErdosProblems/559.lean` (equivalent; no code imported).

Source: T. F. Bloom, Erdős Problems, Problem #559, https://www.erdosproblems.com/559 (status
DISPROVED). UnsolvedMath record UM-30006933 (`EP-559`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
Resolution: V. Rödl and E. Szemerédi, On size Ramsey numbers of graphs with bounded degree,
Combinatorica (2000), 257-262; improved by Tikhomirov (arXiv:2210.05818).

## Proof

The proof is a self-contained counting argument for `d = 4`.
The gadget of a permutation `σ` of `Fin (m + 1)` is the path `0 - 1 - ⋯ - m` together with the
edges `a - σ a`; it has maximum degree at most `4`. Given `C`, take a natural number `c ≥ C` with
`c > 0`, `D = 16 c`, `m ≥ 2` large, `K = (2 (D + 1)) ^ (m + 1)`, `r = 2 K²` and `h = 16 c r`, and
let `G` be the disjoint union of the gadgets of `h` permutations, a graph on `h (m + 1)` vertices.

* A copy of a gadget in a graph of maximum degree at most `D`, with `0` mapped to a root `w`, stays
  on the walks of length `m` from `w`, which visit at most `D ^ m (m + 1) ≤ K` vertices, so it
  transfers to a graph on `Fin K` of maximum degree at most `D`. In a fixed graph on `Fin K` with a
  fixed root at most `D ^ m (D + 1) ^ (m + 1)` of the `(m + 1)! ` permutations have such a copy:
  the walk along the path has at most `D ^ m` choices and then every `σ a` is one of at most
  `D + 1` vertices. A union bound over the at most `2 ^ (K²)` graphs on `Fin K`, the roots and the
  `r`-sets of indices gives `h` permutations such that in every graph of maximum degree at most
  `D`, for every root, fewer than `r` of the gadgets have a copy at that root.
* Let `H` be a graph on `Fin N` with at most `c h (m + 1)` edges, and `F` the graph of its edges
  between vertices of degree at most `D`. Double counting gives a gadget `i₀` with at most
  `2 e(H) r / h` possible roots in `F`. Colour red the edges of `H` meeting the set `Q` of these
  roots and of the vertices of degree more than `D`, and blue the other edges. A blue copy of `G`
  contains a copy of the gadget `i₀` in `F` with root outside `Q`, which is impossible. A red copy
  maps the `h ⌊(m + 1) / 2⌋` disjoint path edges `2 j - 2 j + 1` to edges meeting `Q`, which is
  impossible since `|Q| ≤ h (m + 1) / 4`.
* Hence no graph with at most `C h (m + 1)` edges is Ramsey for `G`, while a complete graph on a
  Ramsey number of vertices is (`exists_classicalRamsey`), so `R̂(G) > C h (m + 1)`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559Wanted

/-- `H` is Ramsey for `G`: for every red/blue colouring of the edges of `H` (red edges `R ≤ H`,
blue edges `H \ R`) the graph `G` is a subgraph of the red graph or of the blue graph. -/
def IsRamseyFor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∀ R ≤ H, G.IsContained R ∨ G.IsContained (H \ R)

/-- The size Ramsey number `R̂(G)`: the least number of edges of a finite graph that is Ramsey for
`G` (for finite `G` a large complete graph is Ramsey for `G`, so the set is nonempty). -/
noncomputable def sizeRamsey {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ (N : ℕ) (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m ∧ IsRamseyFor H G}

open Classical in
/-- Erdős Problem 559 (Beck): for every `d` there is `C_d` such that every graph `G` on `n`
vertices with maximum degree at most `d` has `R̂(G) ≤ C_d n`. -/
def sizeRamseyLinearBoundedDegree : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.maxDegree ≤ d →
    (sizeRamsey G : ℝ) ≤ C * n

open Finset

/-! ### The gadgets -/

/-- The gadget of a permutation `σ` of `Fin (m + 1)`: the path `0 - 1 - ⋯ - m` together with the
edges `a - σ a` for `σ a ≠ a`. -/
private def gadget {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.fromRel fun a b => b.val = a.val + 1 ∨ b = σ a

private lemma gadget_adj {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} {a b : Fin (m + 1)} :
    (gadget σ).Adj a b ↔
      a ≠ b ∧ ((b.val = a.val + 1 ∨ b = σ a) ∨ (a.val = b.val + 1 ∨ a = σ b)) :=
  SimpleGraph.fromRel_adj _ _ _

private lemma gadget_adj_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (t : Fin m) :
    (gadget σ).Adj t.castSucc t.succ :=
  gadget_adj.2 ⟨by simp [Fin.ext_iff], Or.inl (Or.inl (by simp))⟩

private lemma gadget_adj_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {a : Fin (m + 1)}
    (h : a ≠ σ a) : (gadget σ).Adj a (σ a) :=
  gadget_adj.2 ⟨h, Or.inl (Or.inr rfl)⟩

private lemma gadget_adj_zero_one {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hm : 1 ≤ m) :
    (gadget σ).Adj 0 ⟨1, by omega⟩ :=
  gadget_adj.2 ⟨by simp [Fin.ext_iff], Or.inl (Or.inl rfl)⟩

/-- The disjoint union of the gadgets of `s i`, `i : Fin h`. -/
private def gadgets {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1))) :
    SimpleGraph (Fin h × Fin (m + 1)) :=
  SimpleGraph.fromRel fun p q => p.1 = q.1 ∧ (gadget (s p.1)).Adj p.2 q.2

private lemma gadgets_adj {h m : ℕ} {s : Fin h → Equiv.Perm (Fin (m + 1))} {i j : Fin h}
    {a b : Fin (m + 1)} : (gadgets s).Adj (i, a) (j, b) ↔ i = j ∧ (gadget (s i)).Adj a b := by
  simp only [gadgets, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨rfl, hab⟩ | ⟨rfl, hba⟩⟩
    · exact ⟨rfl, hab⟩
    · exact ⟨rfl, hba.symm⟩
  · rintro ⟨rfl, hab⟩
    exact ⟨fun he => hab.ne (Prod.ext_iff.1 he).2, Or.inl ⟨rfl, hab⟩⟩

/-- The disjoint union of the gadgets, on `Fin (h * (m + 1))`. -/
private def target {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1))) :
    SimpleGraph (Fin (h * (m + 1))) :=
  (gadgets s).comap finProdFinEquiv.symm

private def copyGadgetsTarget {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1))) :
    (gadgets s).Copy (target s) :=
  SimpleGraph.Hom.toCopy ⟨finProdFinEquiv, fun {p q} hpq => by simpa [target] using hpq⟩
    finProdFinEquiv.injective

private def copyTargetGadgets {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1))) :
    (target s).Copy (gadgets s) :=
  SimpleGraph.Hom.toCopy ⟨finProdFinEquiv.symm, fun hpq => hpq⟩ finProdFinEquiv.symm.injective

private def copyGadget {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1))) (i : Fin h) :
    (gadget (s i)).Copy (gadgets s) :=
  SimpleGraph.Hom.toCopy ⟨fun a => (i, a), fun hab => gadgets_adj.2 ⟨rfl, hab⟩⟩
    fun _ _ hab => (Prod.ext_iff.1 hab).2

private lemma gadgets_degree_le {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1)))
    (p : Fin h × Fin (m + 1)) [Fintype ((gadgets s).neighborSet p)] :
    (gadgets s).degree p ≤ 4 := by
  classical
  obtain ⟨i, a⟩ := p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card (t := {(i, a + 1), (i, a - 1), (i, s i a), (i, (s i).symm a)}) ?_).trans
    card_le_four
  rintro ⟨j, b⟩ hq
  rw [SimpleGraph.mem_neighborFinset, gadgets_adj, gadget_adj] at hq
  obtain ⟨rfl, -, (h1 | h2) | (h3 | h4)⟩ := hq
  · have : b = a + 1 := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact h1)
    simp [this]
  · simp [h2]
  · have : b = a - 1 := by
      rw [eq_sub_iff_add_eq]
      exact Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact h3.symm)
    simp [this]
  · simp [h4]

private lemma target_maxDegree_le {h m : ℕ} (s : Fin h → Equiv.Perm (Fin (m + 1)))
    {_ : DecidableRel (target s).Adj} : (target s).maxDegree ≤ 4 := by
  classical
  exact (copyTargetGadgets s).maxDegree_mono.trans
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p => gadgets_degree_le s p)

/-! ### Counting rooted copies of a gadget -/

/-- Every vertex of `F` has at most `D` neighbours. -/
private def DegLE {W : Type*} (F : SimpleGraph W) (D : ℕ) : Prop :=
  ∀ x (t : Finset W), (∀ y ∈ t, F.Adj x y) → t.card ≤ D

private lemma exists_injOn_fin {W : Type*} (t : Finset W) {n : ℕ} (hn : 0 < n)
    (ht : t.card ≤ n) : ∃ f : W → Fin n, Set.InjOn f t := by
  classical
  refine ⟨fun y => if hy : y ∈ t then Fin.castLE ht (t.equivFin ⟨y, hy⟩) else ⟨0, hn⟩, ?_⟩
  intro y hy z hz hyz
  simp only [mem_coe] at hy hz
  simp only [hy, hz, ↓reduceDIte] at hyz
  exact congrArg Subtype.val (t.equivFin.injective (Fin.castLE_injective ht hyz))

open scoped Classical in
/-- The walks `ψ 0 - ψ 1 - ⋯ - ψ m` of `F` starting at `w`. -/
private noncomputable def pathHoms {W : Type*} [Fintype W] (F : SimpleGraph W) (m : ℕ) (w : W) :
    Finset (Fin (m + 1) → W) :=
  univ.filter fun ψ => ψ 0 = w ∧ ∀ t : Fin m, F.Adj (ψ t.castSucc) (ψ t.succ)

private lemma mem_pathHoms {W : Type*} [Fintype W] {F : SimpleGraph W} {m : ℕ} {w : W}
    {ψ : Fin (m + 1) → W} :
    ψ ∈ pathHoms F m w ↔ ψ 0 = w ∧ ∀ t : Fin m, F.Adj (ψ t.castSucc) (ψ t.succ) := by
  simp [pathHoms]

private lemma card_pathHoms_le {W : Type*} [Fintype W] {F : SimpleGraph W} {D : ℕ} (hD : 0 < D)
    (hF : DegLE F D) (m : ℕ) (w : W) : (pathHoms F m w).card ≤ D ^ m := by
  classical
  have hι : ∀ x : W, ∃ f : W → Fin D, Set.InjOn f (univ.filter (F.Adj x) : Finset W) :=
    fun x => exists_injOn_fin _ hD (hF x _ fun y hy => (mem_filter.1 hy).2)
  choose ι hι using hι
  calc (pathHoms F m w).card ≤ (univ : Finset (Fin m → Fin D)).card := by
        refine card_le_card_of_injOn (fun ψ t => ι (ψ t.castSucc) (ψ t.succ))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro ψ hψ ψ' hψ' heq
        rw [mem_coe, mem_pathHoms] at hψ hψ'
        funext a
        induction a using Fin.induction with
        | zero => rw [hψ.1, hψ'.1]
        | succ t ih =>
          have h := congrFun heq t
          simp only at h
          rw [ih] at h
          refine hι _ ?_ ?_ h
          · simpa [ih] using hψ.2 t
          · simpa using hψ'.2 t
    _ = D ^ m := by simp

open scoped Classical in
/-- The permutations `σ` whose extra edges `a - σ a` are mapped by `ψ` to edges of `F`. -/
private noncomputable def compat {W : Type*} (F : SimpleGraph W) {m : ℕ}
    (ψ : Fin (m + 1) → W) : Finset (Equiv.Perm (Fin (m + 1))) :=
  univ.filter fun σ => ∀ a, a ≠ σ a → F.Adj (ψ a) (ψ (σ a))

private lemma card_compat_le {W : Type*} {F : SimpleGraph W} {D : ℕ} (hF : DegLE F D) {m : ℕ}
    {ψ : Fin (m + 1) → W} (hψ : Function.Injective ψ) :
    (compat F ψ).card ≤ (D + 1) ^ (m + 1) := by
  classical
  let T : Fin (m + 1) → Finset (Fin (m + 1)) := fun a =>
    univ.filter fun b => b = a ∨ F.Adj (ψ a) (ψ b)
  have hT : ∀ a, (T a).card ≤ D + 1 := by
    intro a
    calc (T a).card ≤ (insert a (univ.filter fun b => F.Adj (ψ a) (ψ b))).card := by
          apply card_le_card
          intro b hb
          simp only [T, mem_filter, mem_univ, true_and] at hb
          simp only [mem_insert, mem_filter, mem_univ, true_and]
          exact hb
      _ ≤ (univ.filter fun b => F.Adj (ψ a) (ψ b)).card + 1 := card_insert_le _ _
      _ ≤ D + 1 := by
          gcongr
          rw [← card_image_of_injective _ hψ]
          exact hF (ψ a) _ (by simp)
  calc (compat F ψ).card ≤ (Fintype.piFinset T).card := by
        refine card_le_card_of_injOn (fun σ => ⇑σ) ?_ (fun σ _ τ _ h => Equiv.ext (congrFun h))
        intro σ hσ
        simp only [compat, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        rw [mem_coe, Fintype.mem_piFinset]
        intro a
        simp only [T, mem_filter, mem_univ, true_and]
        by_cases h : a = σ a
        · exact Or.inl h.symm
        · exact Or.inr (hσ a h)
    _ = ∏ a, (T a).card := Fintype.card_piFinset T
    _ ≤ (D + 1) ^ (m + 1) := by
        simpa using Finset.prod_le_pow_card univ (fun a => (T a).card) (D + 1) fun a _ => hT a

/-- The gadget of `σ` has a copy in `F` with the vertex `0` mapped to `w`. -/
private def Emb {W : Type*} {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (F : SimpleGraph W) (w : W) :
    Prop :=
  ∃ φ : (gadget σ).Copy F, φ 0 = w

private lemma mem_pathHoms_of_copy {W : Type*} [Fintype W] {F : SimpleGraph W} {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} (φ : (gadget σ).Copy F) : ⇑φ ∈ pathHoms F m (φ 0) :=
  mem_pathHoms.2 ⟨rfl, fun t => φ.toHom.map_adj (gadget_adj_succ σ t)⟩

open scoped Classical in
private lemma card_emb_le {W : Type*} [Finite W] {F : SimpleGraph W} {D : ℕ} (hD : 0 < D)
    (hF : DegLE F D) (m : ℕ) (w : W) :
    (univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => Emb σ F w).card ≤
      D ^ m * (D + 1) ^ (m + 1) := by
  have := Fintype.ofFinite W
  calc _ ≤ (((pathHoms F m w).filter Function.Injective).biUnion (compat F)).card := by
        apply card_le_card
        intro σ hσ
        obtain ⟨φ, rfl⟩ := (mem_filter.1 hσ).2
        rw [mem_biUnion]
        refine ⟨φ, mem_filter.2 ⟨mem_pathHoms_of_copy φ, φ.injective⟩, ?_⟩
        simp only [compat, mem_filter, mem_univ, true_and]
        exact fun a ha => φ.toHom.map_adj (gadget_adj_perm σ ha)
    _ ≤ ((pathHoms F m w).filter Function.Injective).card * (D + 1) ^ (m + 1) :=
        card_biUnion_le_card_mul _ _ _ fun ψ hψ => card_compat_le hF (mem_filter.1 hψ).2
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_pathHoms_le hD hF m w))

open scoped Classical in
/-- The vertices of `F` on the walks of length `m` from `w`, that is, the images of the walks in
`pathHoms F m w`. -/
private noncomputable def reach {W : Type*} [Fintype W] (F : SimpleGraph W) (m : ℕ) (w : W) :
    Finset W :=
  (pathHoms F m w).biUnion fun ψ => univ.image ψ

private lemma card_reach_le {W : Type*} [Fintype W] {F : SimpleGraph W} {D : ℕ} (hD : 0 < D)
    (hF : DegLE F D) (m : ℕ) (w : W) : (reach F m w).card ≤ D ^ m * (m + 1) := by
  classical
  refine (card_biUnion_le_card_mul _ _ (m + 1) fun ψ _ => ?_).trans
    (Nat.mul_le_mul_right _ (card_pathHoms_le hD hF m w))
  exact card_image_le.trans (by simp)

/-- Let `0 < D` and `D ^ m (m + 1) ≤ K`, and let every vertex of the finite graph `F` have at most
`D` neighbours. Then for every root `w` there are a graph `F'` on `Fin K` in which every vertex has
at most `D` neighbours and a root `w'` such that every gadget with a copy in `F` rooted at `w` has
a copy in `F'` rooted at `w'`: such copies stay on the walks of length `m` from `w`, which visit at
most `D ^ m (m + 1)` vertices. -/
private lemma transfer {W : Type*} [Finite W] {F : SimpleGraph W} {D : ℕ} (hD : 0 < D)
    (hF : DegLE F D) (m : ℕ) (w : W) {K : ℕ} (hK : D ^ m * (m + 1) ≤ K) :
    ∃ F' : SimpleGraph (Fin K), DegLE F' D ∧ ∃ w' : Fin K,
      ∀ σ : Equiv.Perm (Fin (m + 1)), Emb σ F w → Emb σ F' w' := by
  classical
  have := Fintype.ofFinite W
  have hRK : (reach F m w).card ≤ K := (card_reach_le hD hF m w).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  obtain ⟨f, hf⟩ := exists_injOn_fin (reach F m w) hK0 hRK
  let F' : SimpleGraph (Fin K) := SimpleGraph.fromRel fun a b =>
    ∃ x ∈ reach F m w, ∃ y ∈ reach F m w, f x = a ∧ f y = b ∧ F.Adj x y
  refine ⟨F', ?_, f w, ?_⟩
  · intro a t ht
    by_cases hex : ∃ x ∈ reach F m w, f x = a
    · obtain ⟨x, hxR, rfl⟩ := hex
      have key : ∀ b ∈ t, ∃ y ∈ reach F m w, f y = b ∧ F.Adj x y := by
        intro b hb
        obtain ⟨-, ⟨x', hx', y, hy, hx'x, rfl, hadj⟩ | ⟨y, hy, x', hx', rfl, hx'x, hadj⟩⟩ :=
          (SimpleGraph.fromRel_adj _ _ _).1 (ht b hb)
        · rw [hf hx' hxR hx'x] at hadj
          exact ⟨y, hy, rfl, hadj⟩
        · rw [hf hx' hxR hx'x] at hadj
          exact ⟨y, hy, rfl, hadj.symm⟩
      calc t.card ≤ (((reach F m w).filter fun y => F.Adj x y).image f).card := by
            apply card_le_card
            intro b hb
            obtain ⟨y, hy, rfl, hadj⟩ := key b hb
            exact mem_image_of_mem f (mem_filter.2 ⟨hy, hadj⟩)
        _ ≤ ((reach F m w).filter fun y => F.Adj x y).card := card_image_le
        _ ≤ D := hF x _ fun y hy => (mem_filter.1 hy).2
    · have : t = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => ?_
        obtain ⟨-, ⟨x', hx', y, -, hx'x, -, -⟩ | ⟨y, -, x', hx', -, hx'x, -⟩⟩ :=
          (SimpleGraph.fromRel_adj _ _ _).1 (ht b hb)
        · exact hex ⟨x', hx', hx'x⟩
        · exact hex ⟨x', hx', hx'x⟩
      simp [this]
  · rintro σ ⟨φ, hφ⟩
    have hmem : ∀ a, φ a ∈ reach F m w := fun a =>
      mem_biUnion.2 ⟨φ, hφ ▸ mem_pathHoms_of_copy φ, mem_image_of_mem _ (mem_univ a)⟩
    refine ⟨SimpleGraph.Hom.toCopy ⟨fun a => f (φ a), fun {a b} hab => ?_⟩ ?_, congrArg f hφ⟩
    · have h := φ.toHom.map_adj hab
      exact (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun he => h.ne (hf (hmem a) (hmem b) he),
          Or.inl ⟨φ a, hmem a, φ b, hmem b, rfl, rfl, h⟩⟩
    · intro a b hab
      exact φ.injective (hf (hmem a) (hmem b) hab)

/-! ### Choosing the permutations -/

private lemma card_simpleGraph_le (K : ℕ) :
    Fintype.card (SimpleGraph (Fin K)) ≤ 2 ^ (K * K) := by
  classical
  calc Fintype.card (SimpleGraph (Fin K)) ≤ Fintype.card (Fin K → Fin K → Bool) :=
        Fintype.card_le_of_injective (fun G x y => decide (G.Adj x y)) (by
          intro G G' h
          ext x y
          simpa using congrFun (congrFun h x) y)
    _ = 2 ^ (K * K) := by simp [pow_mul]

open scoped Classical in
/-- A union bound: let `0 < D`, `0 < h`, `r ≤ h`, `K * 2 ^ (K * K) < 2 ^ r` and
`2 * h * (D ^ m * (D + 1) ^ (m + 1)) ≤ (m + 1)!`. Then some choice of `h` permutations of
`Fin (m + 1)` has, for every graph on `Fin K` in which every vertex has at most `D` neighbours and
every root, fewer than `r` gadgets with a copy at that root. -/
private lemma exists_good (m D K r h : ℕ) (hD : 0 < D) (hh : 0 < h) (hrh : r ≤ h)
    (hr : K * 2 ^ (K * K) < 2 ^ r)
    (hfac : 2 * h * (D ^ m * (D + 1) ^ (m + 1)) ≤ (m + 1).factorial) :
    ∃ s : Fin h → Equiv.Perm (Fin (m + 1)), ∀ F : SimpleGraph (Fin K), DegLE F D →
      ∀ w : Fin K, (univ.filter fun i => Emb (s i) F w).card < r := by
  by_contra hcon
  push Not at hcon
  set a := D ^ m * (D + 1) ^ (m + 1) with ha
  set n0 := (m + 1).factorial with hn0
  let A : SimpleGraph (Fin K) → Fin K → Finset (Equiv.Perm (Fin (m + 1))) := fun F w =>
    univ.filter fun σ => Emb σ F w
  let B : SimpleGraph (Fin K) → Fin K → Finset (Fin h) →
      Finset (Fin h → Equiv.Perm (Fin (m + 1))) :=
    fun F w S => Fintype.piFinset fun i => if i ∈ S then A F w else univ
  have hcover : (univ : Finset (Fin h → Equiv.Perm (Fin (m + 1)))) ⊆
      (univ.filter fun F => DegLE F D).biUnion fun F =>
        univ.biUnion fun w => (powersetCard r univ).biUnion (B F w) := by
    intro s _
    obtain ⟨F, hF, w, hw⟩ := hcon s
    obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq hw
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨F, hF, w, S, hScard, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · simpa [A] using (mem_filter.1 (hS hi)).2
    · exact mem_univ _
  have hB : ∀ F, DegLE F D → ∀ w, ∀ S ∈ powersetCard r (univ : Finset (Fin h)),
      (B F w S).card ≤ a ^ r * n0 ^ (h - r) := by
    intro F hF w S hS
    rw [mem_powersetCard] at hS
    simp only [B]
    rw [Fintype.card_piFinset]
    calc ∏ i, (if i ∈ S then A F w else univ).card ≤ ∏ i, (if i ∈ S then a else n0) := by
          apply prod_le_prod
          intro i _
          split_ifs
          · exact card_emb_le hD hF m w
          · simp [n0, Fintype.card_perm]
      _ = a ^ r * n0 ^ (h - r) := by
          rw [prod_ite, prod_const, prod_const]
          have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin h)))
            (fun i => i ∈ S)
          have h2 : (univ.filter fun i => i ∈ S).card = r := by
            rw [filter_mem_eq_inter, univ_inter, hS.2]
          rw [h2]
          congr 2
          simp only [card_univ, Fintype.card_fin] at h1
          omega
  have hcard := card_le_card hcover
  have hle : ((univ.filter fun F => DegLE F D).biUnion fun F =>
      univ.biUnion fun w => (powersetCard r univ).biUnion (B F w)).card ≤
      2 ^ (K * K) * (K * (h ^ r * (a ^ r * n0 ^ (h - r)))) := by
    refine (card_biUnion_le_card_mul _ _ (K * (h ^ r * (a ^ r * n0 ^ (h - r))))
      fun F hF => ?_).trans ?_
    · refine (card_biUnion_le_card_mul _ _ (h ^ r * (a ^ r * n0 ^ (h - r))) fun w _ => ?_).trans
        (by simp)
      refine (card_biUnion_le_card_mul _ _ _ fun S hS => hB F (mem_filter.1 hF).2 w S hS).trans ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    · exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
        ((card_univ (α := SimpleGraph (Fin K))).le.trans (card_simpleGraph_le K)))
  have hpos : 0 < (h * a) ^ r := pow_pos (Nat.mul_pos hh (by positivity)) r
  have key : 2 ^ (K * K) * (K * (h ^ r * (a ^ r * n0 ^ (h - r)))) < n0 ^ h := by
    have h1 : K * 2 ^ (K * K) * (h * a) ^ r < 2 ^ r * (h * a) ^ r :=
      Nat.mul_lt_mul_of_pos_right hr hpos
    have h2 : 2 ^ r * (h * a) ^ r ≤ n0 ^ r := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by rw [← mul_assoc]; exact hfac) r
    have h3 : n0 ^ h = n0 ^ r * n0 ^ (h - r) := by rw [← pow_add, Nat.add_sub_cancel' hrh]
    calc 2 ^ (K * K) * (K * (h ^ r * (a ^ r * n0 ^ (h - r)))) =
          K * 2 ^ (K * K) * (h * a) ^ r * n0 ^ (h - r) := by ring_nf
      _ < n0 ^ r * n0 ^ (h - r) :=
          Nat.mul_lt_mul_of_pos_right (h1.trans_le h2) (pow_pos (Nat.factorial_pos _) _)
      _ = n0 ^ h := h3.symm
  have hu : (univ : Finset (Fin h → Equiv.Perm (Fin (m + 1)))).card = n0 ^ h := by
    simp [n0, Fintype.card_perm]
  omega

/-! ### The colouring -/

open scoped Classical in
/-- Let `0 < c`, `2 ≤ m`, `0 < r` and `h = 16 c r`, and let `s` be `h` permutations of
`Fin (m + 1)` such that for every graph `F` on some `Fin N` in which every vertex has at most
`16 c` neighbours and every root of `F`, fewer than `r` of the gadgets of `s` have a copy at that
root. If a graph `H` on `Fin N` has at most `c h (m + 1)` edges, then `H` is not Ramsey for
`target s`: colouring red the edges of `H` that meet a vertex of degree more than `16 c` or a
possible root of a gadget with the fewest possible roots (in the graph of the edges of `H` between
vertices of degree at most `16 c`), and blue the other edges, gives no monochromatic copy of
`target s`. -/
private lemma not_isRamseyFor {c m r h : ℕ} (hc : 0 < c) (hm : 2 ≤ m) (hr : 0 < r)
    (hh : h = 16 * c * r) (s : Fin h → Equiv.Perm (Fin (m + 1)))
    (hs : ∀ (N : ℕ) (F : SimpleGraph (Fin N)), DegLE F (16 * c) → ∀ w,
      (univ.filter fun i => Emb (s i) F w).card < r)
    {N : ℕ} (H : SimpleGraph (Fin N)) (hH : H.edgeSet.ncard ≤ c * (h * (m + 1))) :
    ¬ IsRamseyFor H (target s) := by
  intro hRam
  have hpos : 0 < h := by rw [hh]; positivity
  set D := 16 * c with hD
  have hEH : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  set E := H.edgeFinset.card with hE
  have hsum : ∑ v, H.degree v = 2 * E := H.sum_degrees_eq_twice_card_edges
  let Hi : Finset (Fin N) := univ.filter fun v => D < H.degree v
  let NI : Finset (Fin N) := univ.filter fun v => 0 < H.degree v
  have hHi : (D + 1) * Hi.card ≤ 2 * E := by
    rw [← hsum]
    calc (D + 1) * Hi.card = ∑ _v ∈ Hi, (D + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Hi, H.degree v := sum_le_sum fun v hv => (mem_filter.1 hv).2
      _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset (subset_univ _)
  have hNI : NI.card ≤ 2 * E := by
    rw [← hsum]
    calc NI.card = ∑ _v ∈ NI, 1 := by simp
      _ ≤ ∑ v ∈ NI, H.degree v := sum_le_sum fun v hv => (mem_filter.1 hv).2
      _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset (subset_univ _)
  let F : SimpleGraph (Fin N) :=
    SimpleGraph.fromRel fun u v => H.Adj u v ∧ H.degree u ≤ D ∧ H.degree v ≤ D
  have hFadj : ∀ {u v}, F.Adj u v → H.Adj u v ∧ H.degree u ≤ D := by
    intro u v huv
    obtain ⟨-, h1 | h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
    · exact ⟨h1.1, h1.2.1⟩
    · exact ⟨h2.1.symm, h2.2.2⟩
  have hFD : DegLE F D := by
    intro x t ht
    rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · calc t.card ≤ (H.neighborFinset x).card :=
            card_le_card fun z hz => (SimpleGraph.mem_neighborFinset _ _ _).2 (hFadj (ht z hz)).1
        _ = H.degree x := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ D := (hFadj (ht y hy)).2
  let P : Fin h → Finset (Fin N) := fun i => univ.filter fun v => Emb (s i) F v
  have hPNI : ∀ i, P i ⊆ NI := by
    intro i v hv
    obtain ⟨φ, rfl⟩ := (mem_filter.1 hv).2
    have := hFadj (φ.toHom.map_adj (gadget_adj_zero_one (s i) (by omega)))
    exact mem_filter.2 ⟨mem_univ _, H.degree_pos_iff_exists_adj _ |>.2 ⟨_, this.1⟩⟩
  have hcount : ∑ i, (P i).card ≤ NI.card * r := by
    calc ∑ i, (P i).card = ∑ i, ∑ v ∈ NI, if v ∈ P i then 1 else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (hPNI i)]
          simp
      _ = ∑ v ∈ NI, ∑ i, if v ∈ P i then 1 else 0 := sum_comm
      _ ≤ ∑ _v ∈ NI, r := sum_le_sum fun v _ => by
          rw [sum_boole]
          simpa [P] using (hs N F hFD v).le
      _ = NI.card * r := by rw [sum_const, smul_eq_mul]
  obtain ⟨i0, -, hi0⟩ := exists_min_image univ (fun i => (P i).card)
    (univ_nonempty_iff.2 ⟨⟨0, hpos⟩⟩)
  have hP : h * (P i0).card ≤ NI.card * r := by
    calc h * (P i0).card = ∑ _i : Fin h, (P i0).card := by simp
      _ ≤ ∑ i, (P i).card := sum_le_sum fun i _ => hi0 i (mem_univ _)
      _ ≤ _ := hcount
  let Q : Finset (Fin N) := Hi ∪ P i0
  let R : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => H.Adj u v ∧ (u ∈ Q ∨ v ∈ Q)
  have hRadj : ∀ {u v}, R.Adj u v ↔ H.Adj u v ∧ (u ∈ Q ∨ v ∈ Q) := by
    intro u v
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h1 | h2⟩
      · exact h1
      · exact ⟨h2.1.symm, h2.2.symm⟩
    · intro huv
      exact ⟨huv.1.ne, Or.inl huv⟩
  rcases hRam R fun u v huv => (hRadj.1 huv).1 with hred | hblue'
  · -- a red copy would need a matching of size `h * ((m + 1) / 2)` covered by `Q`
    obtain ⟨φ⟩ := hred
    let ψ := φ.comp (copyGadgetsTarget s)
    let a : Fin ((m + 1) / 2) → Fin (m + 1) := fun j => ⟨2 * j, by omega⟩
    let b : Fin ((m + 1) / 2) → Fin (m + 1) := fun j => ⟨2 * j + 1, by omega⟩
    have hab : ∀ i j, ψ (i, a j) ∈ Q ∨ ψ (i, b j) ∈ Q := by
      intro i j
      have hadj : (gadgets s).Adj (i, a j) (i, b j) :=
        gadgets_adj.2 ⟨rfl, gadget_adj.2 ⟨by simp [a, b, Fin.ext_iff], Or.inl (Or.inl rfl)⟩⟩
      exact (hRadj.1 (ψ.toHom.map_adj hadj)).2
    let g : Fin h × Fin ((m + 1) / 2) → Fin N := fun p =>
      if ψ (p.1, a p.2) ∈ Q then ψ (p.1, a p.2) else ψ (p.1, b p.2)
    have hmatch : h * ((m + 1) / 2) ≤ Q.card := by
      calc h * ((m + 1) / 2) = (univ : Finset (Fin h × Fin ((m + 1) / 2))).card := by simp
        _ ≤ Q.card := by
          refine card_le_card_of_injOn g (fun p _ => ?_) ?_
          · simp only [g, mem_coe]
            split_ifs with h1
            · exact h1
            · exact (hab p.1 p.2).resolve_left h1
          · intro p _ q _ hpq
            simp only [g] at hpq
            split_ifs at hpq <;>
            · have := ψ.injective hpq
              simp only [Prod.ext_iff, Fin.ext_iff, a, b] at this
              exact Prod.ext (Fin.ext this.1) (Fin.ext (by omega))
    have hQ : Q.card ≤ Hi.card + (P i0).card := card_union_le _ _
    have hE' : E ≤ c * (h * (m + 1)) := hEH ▸ hH
    have h1 : 16 * c * (P i0).card ≤ 2 * E := by
      refine Nat.le_of_mul_le_mul_right ?_ hr
      calc 16 * c * (P i0).card * r = h * (P i0).card := by rw [hh]; ring
        _ ≤ NI.card * r := hP
        _ ≤ 2 * E * r := Nat.mul_le_mul_right _ hNI
    have h2 : c * (16 * Q.card) ≤ c * (4 * (h * (m + 1))) := by
      calc c * (16 * Q.card) = 16 * c * Q.card := by ring
        _ ≤ 16 * c * (Hi.card + (P i0).card) := Nat.mul_le_mul_left _ hQ
        _ = 16 * c * Hi.card + 16 * c * (P i0).card := by ring
        _ ≤ (D + 1) * Hi.card + 2 * E := by
            gcongr
            omega
        _ ≤ 2 * E + 2 * E := by omega
        _ ≤ c * (4 * (h * (m + 1))) := by nlinarith
    have h3 : 16 * Q.card ≤ 4 * (h * (m + 1)) := Nat.le_of_mul_le_mul_left h2 hc
    have h4 : h * (m + 1) < h * (4 * ((m + 1) / 2)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have h5 : h * (4 * ((m + 1) / 2)) ≤ 4 * Q.card := by
      calc h * (4 * ((m + 1) / 2)) = 4 * (h * ((m + 1) / 2)) := by ring
        _ ≤ 4 * Q.card := Nat.mul_le_mul_left _ hmatch
    omega
  · -- a blue copy of the gadget `i0` would be rooted outside `Q`, hence outside `P i0`
    obtain ⟨φ⟩ := hblue'
    let χ := (φ.comp (copyGadgetsTarget s)).comp (copyGadget s i0)
    have hblue : ∀ {u v}, (H \ R).Adj u v → H.Adj u v ∧ u ∉ Q ∧ v ∉ Q := by
      intro u v huv
      rw [SimpleGraph.sdiff_adj, hRadj] at huv
      tauto
    have hlow : ∀ {u}, u ∉ Q → H.degree u ≤ D := by
      intro u hu
      by_contra hlt
      exact hu (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩))
    have hemb : Emb (s i0) F (χ 0) := by
      refine ⟨SimpleGraph.Hom.toCopy ⟨χ, fun {a b} hab => ?_⟩ χ.injective, rfl⟩
      obtain ⟨hH', hu, hv⟩ := hblue (χ.toHom.map_adj hab)
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hH'.ne, Or.inl ⟨hH', hlow hu, hlow hv⟩⟩
    have hmemQ : χ 0 ∈ Q := mem_union_right _ (mem_filter.2 ⟨mem_univ _, hemb⟩)
    exact (hblue (χ.toHom.map_adj (gadget_adj_zero_one (s i0) (by omega)))).2.1 hmemQ

/-- Some finite graph is Ramsey for a graph on `Fin n`: a complete graph on a Ramsey number of
vertices. -/
private lemma exists_isRamseyFor {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), IsRamseyFor H G := by
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey n n
  refine ⟨N, ⊤, fun R _ => ?_⟩
  have hG : G.IsContained (⊤ : SimpleGraph (Fin n)) := SimpleGraph.IsContained.of_le le_top
  rcases hN R with h | h
  · exact Or.inl (hG.trans h)
  · refine Or.inr (hG.trans (h.mono_right fun u v huv => ?_))
    rw [SimpleGraph.compl_adj] at huv
    rw [SimpleGraph.sdiff_adj, SimpleGraph.top_adj]
    exact huv

/--
Resolved false: Rödl and Szemerédi constructed graphs `G` on `n` vertices with maximum degree `3`
and `R̂(G) ≫ n (log n)^c` for an absolute constant `c > 0`, so no linear bound holds for `d = 3`
(Tikhomirov improved the lower bound to `n exp(c √(log n))`); erdosproblems.com/559 lists the
problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem #559,
https://www.erdosproblems.com/559 (status DISPROVED); resolution: V. Rödl and E. Szemerédi, On size
Ramsey numbers of graphs with bounded degree, Combinatorica (2000), 257-262, erdosproblems.com/559:
disproved for d = 3 by graphs on n vertices with maximum degree 3 and R̂(G) ≫ n (log n)^c for an
absolute c > 0; improved to n exp(c √(log n)) by Tikhomirov (arXiv:2210.05818),
https://www.erdosproblems.com/559.
-/
public theorem sizeRamseyLinearBoundedDegree_refuted : ¬ sizeRamseyLinearBoundedDegree := by
  classical
  intro hyp
  obtain ⟨C, hC⟩ := hyp 4
  obtain ⟨c, hcC, hc⟩ : ∃ c : ℕ, C ≤ c ∧ 0 < c :=
    ⟨⌈C⌉₊ + 1, (Nat.le_ceil C).trans (by norm_cast; omega), by omega⟩
  obtain ⟨m, hm, hfac⟩ : ∃ m : ℕ, 2 ≤ m ∧ 64 * c * ((2 * (16 * c + 1)) * (2 * (16 * c + 1)) *
      (16 * c + 1) * (16 * c + 1)) ^ (m + 1) < (m + 1).factorial := by
    obtain ⟨n, hn⟩ := ((Nat.eventually_mul_pow_lt_factorial_sub (64 * c)
      ((2 * (16 * c + 1)) * (2 * (16 * c + 1)) * (16 * c + 1) * (16 * c + 1)) 0).and
      (Filter.eventually_ge_atTop 3)).exists
    exact ⟨n - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; simpa using hn.1⟩
  set D := 16 * c with hD
  have hDpow : D ^ m ≤ (D + 1) ^ (m + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ D) m).trans (Nat.pow_le_pow_right (Nat.succ_pos D)
      (Nat.le_succ m))
  set K := (2 * (D + 1)) ^ (m + 1) with hKdef
  set r := 2 * K * K with hrdef
  set h := 16 * c * r with hhdef
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hK : D ^ m * (m + 1) ≤ K := by
    calc D ^ m * (m + 1) ≤ (D + 1) ^ (m + 1) * 2 ^ (m + 1) :=
          Nat.mul_le_mul hDpow Nat.lt_two_pow_self.le
      _ = K := by rw [hKdef, mul_pow, mul_comm]
  have hr : K * 2 ^ (K * K) < 2 ^ r := by
    have h1 : K < 2 ^ (K * K) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_mul_self K))
    calc K * 2 ^ (K * K) < 2 ^ (K * K) * 2 ^ (K * K) :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ r := by rw [← pow_add, hrdef]; ring_nf
  have hring : ∀ Y Z : ℕ, 2 * (16 * c * (2 * Y ^ (m + 1) * Y ^ (m + 1))) *
      (Z ^ (m + 1) * Z ^ (m + 1)) = 64 * c * (Y * Y * Z * Z) ^ (m + 1) := by
    intro Y Z
    ring
  have hfac' : 2 * h * (D ^ m * (D + 1) ^ (m + 1)) ≤ (m + 1).factorial := by
    calc 2 * h * (D ^ m * (D + 1) ^ (m + 1)) ≤
          2 * h * ((D + 1) ^ (m + 1) * (D + 1) ^ (m + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hDpow)
      _ = 64 * c * ((2 * (D + 1)) * (2 * (D + 1)) * (D + 1) * (D + 1)) ^ (m + 1) := hring _ _
      _ ≤ (m + 1).factorial := hfac.le
  have hr0 : 0 < r := by positivity
  obtain ⟨s, hs⟩ := exists_good m D K r h (by omega) (by positivity) (by nlinarith) hr hfac'
  have hs' : ∀ (N : ℕ) (F : SimpleGraph (Fin N)), DegLE F (16 * c) → ∀ w,
      (univ.filter fun i => Emb (s i) F w).card < r := by
    intro N F hF w
    obtain ⟨F', hF', w', hw'⟩ := transfer (by omega) hF m w hK
    refine lt_of_le_of_lt (card_le_card fun i hi => ?_) (hs F' hF' w')
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hw' _ hi
  have hbound := hC (h * (m + 1)) (target s) (target_maxDegree_le s)
  have hne : {m' | ∃ (N : ℕ) (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m' ∧
      IsRamseyFor H (target s)}.Nonempty := by
    obtain ⟨N, H, hR⟩ := exists_isRamseyFor (target s)
    exact ⟨_, N, H, rfl, hR⟩
  obtain ⟨N, H, hHcard, hHRam⟩ := Nat.sInf_mem hne
  have hle : H.edgeSet.ncard ≤ c * (h * (m + 1)) := by
    have : (H.edgeSet.ncard : ℝ) ≤ c * ((h * (m + 1) : ℕ) : ℝ) := by
      rw [hHcard]
      exact hbound.trans (mul_le_mul_of_nonneg_right hcC (Nat.cast_nonneg _))
    exact_mod_cast this
  exact not_isRamseyFor hc hm hr0 rfl s hs' H hle hHRam

end MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559Wanted
