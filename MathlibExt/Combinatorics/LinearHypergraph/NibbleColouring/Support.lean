/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools

/-!
# Corollary 4.3 on a vertex subset

Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618, asks every vertex of the
vertex type to have degree $(1 \pm \kappa) D$. Auxiliary hypergraphs are most easily built on a
larger type of which only a finite set $Y$ of vertices is used. This file transfers the
corollary to that setting by restricting to the subtype of $Y$.

## Main results

* `cor43_on_support`: Corollary 4.3 for a hypergraph whose edges lie in a set $Y$ of $n$
  vertices, with the degree condition only on $Y$ and the test sets contained in $Y$.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

section Support

variable {X : Type} [DecidableEq X] (Y : Finset X)

-- Trace on a subtype. The vertices of `e` lying in `Y`, as a set of elements of the
-- subtype of `Y`.
def toSupport (e : Finset X) : Finset {x // x ∈ Y} :=
  e.subtype (· ∈ Y)

-- Lift from a subtype. A set of elements of the subtype of `Y`, as a set of vertices.
def ofSupport (t : Finset {x // x ∈ Y}) : Finset X :=
  t.map (Function.Embedding.subtype _)

variable {Y}

/-- Lifting the trace of a subset of `Y` gives the subset back. -/
private theorem ofSupport_toSupport {e : Finset X} (he : e ⊆ Y) :
    ofSupport Y (toSupport Y e) = e := by
  unfold ofSupport toSupport
  rw [Finset.subtype_map]
  exact Finset.filter_true_of_mem fun x hx => he hx

omit [DecidableEq X] in
/-- Lifting from the subtype of `Y` is injective. -/
private theorem ofSupport_injective : Function.Injective (ofSupport Y) :=
  Finset.map_injective _

omit [DecidableEq X] in
/-- Lifting from the subtype of `Y` preserves cardinality. -/
private theorem card_ofSupport (t : Finset {x // x ∈ Y}) : (ofSupport Y t).card = t.card :=
  Finset.card_map _

/-- Lifting from the subtype of `Y` commutes with intersection. -/
private theorem ofSupport_inter (s t : Finset {x // x ∈ Y}) :
    ofSupport Y (s ∩ t) = ofSupport Y s ∩ ofSupport Y t := by
  unfold ofSupport
  exact Finset.map_inter ..

/-- Lifting from the subtype of `Y` commutes with set difference. -/
private theorem ofSupport_sdiff (s t : Finset {x // x ∈ Y}) :
    ofSupport Y (s \ t) = ofSupport Y s \ ofSupport Y t := by
  unfold ofSupport
  exact Finset.map_sdiff ..

/-- An element of the subtype of `Y` lies in the trace of `e` iff its value lies in `e`. -/
private theorem mem_toSupport {e : Finset X} {z : {x // x ∈ Y}} : z ∈ toSupport Y e ↔ z.1 ∈ e := by
  simp [toSupport]

/-- The trace of a subset of `Y` has the same cardinality. -/
private theorem card_toSupport {e : Finset X} (he : e ⊆ Y) : (toSupport Y e).card = e.card := by
  rw [← card_ofSupport, ofSupport_toSupport he]

end Support

/-- **Corollary 4.3 on a vertex subset.** Assume Corollary 4.3 (in the form: for $r \ge 2$ and
$\kappa, \gamma \in (0, 1)$ and all sufficiently large $n$, every $r$-uniform linear hypergraph on
an $n$-element vertex set with all degrees in $[(1 - \kappa) D, (1 + \kappa) D]$ for a real
$D \ge n^{1/100}$ and every family $\mathcal F$ of vertex sets with $|\mathcal F| \le
n^{2 \log n}$ admit a matching $M$ with $\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le
4\kappa |S|$ for all $S \in \mathcal F$ with $|S| \ge D^{1/20}$).

Let $r \ge 2$ and $\kappa, \gamma \in (0, 1)$. Then for every sufficiently large $n$ the
following holds. Let $X$ be any set (with decidable equality), $Y \subseteq X$ a finite set with
$|Y| = n$, and $H$ a finite $r$-uniform linear hypergraph on $X$ (any two distinct edges share
at most one vertex) whose edges are all contained in $Y$. Let $D$ be a real number with
$D \ge n^{1/100}$ such that every vertex $v \in Y$ has degree $d_H(v)$, the number of edges
containing $v$, with $|d_H(v) - D| \le \kappa D$; vertices outside $Y$ are unconstrained. Let
$\mathcal F$ be a finite family of subsets of $Y$ with $|\mathcal F| \le n^{2 \log n}$, where
$\log$ is the natural logarithm. Then there is a matching $M \subseteq H$ (a set of pairwise
disjoint edges) such that, writing $V(M)$ for the union of its edges,
$$\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le 4 \kappa |S|$$
for every $S \in \mathcal F$ with $|S| \ge D^{1/20}$. This form is derived here from Corollary 4.3,
which asks the degree condition at every vertex of the vertex set; here only the vertices of $Y$
count.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Corollary 4.3. -/
theorem cor43_on_support (h43 : Cor43Statement) {r : ℕ} (hr : 2 ≤ r) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ (X : Type) [DecidableEq X] (Y : Finset X), Y.card = n →
    ∀ (H : Finset (Finset X)) (D : ℝ), IsLinear H → (∀ e ∈ H, e.card = r) →
      (∀ e ∈ H, e ⊆ Y) → (n : ℝ) ^ (1 / 100 : ℝ) ≤ D →
      (∀ v ∈ Y, |(degree H v : ℝ) - D| ≤ κ * D) →
    ∀ F : Finset (Finset X), (F.card : ℝ) ≤ (n : ℝ) ^ (2 * Real.log n) → (∀ S ∈ F, S ⊆ Y) →
    ∃ M ⊆ H, (M : Set (Finset X)).PairwiseDisjoint id ∧
      ∀ S ∈ F, D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
        |((S \ M.biUnion id).card : ℝ) - γ * S.card| ≤ 4 * κ * S.card := by
  filter_upwards [h43 r hr κ hκ γ hγ] with n hn X _ Y hY H D hlin hunif hsub hD hdeg F hF hFsub
  have hcardZ : Fintype.card {x // x ∈ Y} = n := by simpa using hY
  set H' : Finset (Finset {x // x ∈ Y}) := H.image (toSupport Y) with hH'
  have hinj : Set.InjOn (toSupport Y) (H : Set (Finset X)) := by
    intro e he f hf hef
    have := congrArg (ofSupport Y) hef
    rwa [ofSupport_toSupport (hsub e he), ofSupport_toSupport (hsub f hf)] at this
  have hlin' : IsLinear H' := by
    intro e' he' f' hf' hne
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
    have hef : e ≠ f := fun h => hne (h ▸ rfl)
    rw [← card_ofSupport, ofSupport_inter, ofSupport_toSupport (hsub e he),
      ofSupport_toSupport (hsub f hf)]
    exact hlin e he f hf hef
  have hunif' : ∀ e ∈ H', e.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    rw [card_toSupport (hsub e he), hunif e he]
  have hdeg' : ∀ z : {x // x ∈ Y}, |(degree H' z : ℝ) - D| ≤ κ * D := by
    intro z
    have : degree H' z = degree H z.1 := by
      unfold degree
      rw [hH', filter_image, card_image_of_injOn (hinj.mono fun x hx => (mem_filter.1 hx).1)]
      congr 1
      ext e
      simp [mem_toSupport]
    rw [this]
    exact hdeg z.1 z.2
  set F' : Finset (Finset {x // x ∈ Y}) := F.image (toSupport Y)
  have hF' : (F'.card : ℝ) ≤ (n : ℝ) ^ (2 * Real.log n) :=
    le_trans (by exact_mod_cast card_image_le) hF
  obtain ⟨M', hM'H, hM'disj, hM'⟩ :=
    hn {x // x ∈ Y} hcardZ H' D hlin' hunif' hD hdeg' F' hF'
  refine ⟨M'.image (ofSupport Y), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 (hM'H hm)
    rwa [ofSupport_toSupport (hsub e he)]
  · intro x hx y hy hxy
    obtain ⟨m, hm, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨m', hm', rfl⟩ := mem_image.1 (mem_coe.1 hy)
    have hne : m ≠ m' := fun h => hxy (h ▸ rfl)
    exact (Finset.disjoint_map _).2 (hM'disj hm hm' hne)
  · intro S hS hSc
    have hS' := hM' (toSupport Y S) (mem_image_of_mem _ hS)
      (by rwa [card_toSupport (hFsub S hS)])
    have hU : ofSupport Y (M'.biUnion id) = (M'.image (ofSupport Y)).biUnion id := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨m, hm, hzm⟩ := mem_biUnion.1 hz
        exact mem_biUnion.2 ⟨ofSupport Y m, mem_image_of_mem _ hm, Finset.mem_map_of_mem _ hzm⟩
      · intro hx
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.1 hx
        obtain ⟨m, hm, rfl⟩ := mem_image.1 ht
        obtain ⟨z, hzm, rfl⟩ := Finset.mem_map.1 hxt
        exact Finset.mem_map_of_mem _ (mem_biUnion.2 ⟨m, hm, hzm⟩)
    have hcardeq : ((toSupport Y S \ M'.biUnion id).card : ℝ) =
        ((S \ (M'.image (ofSupport Y)).biUnion id).card : ℝ) := by
      rw [← card_ofSupport, ofSupport_sdiff, ofSupport_toSupport (hFsub S hS), hU]
    rw [card_toSupport (hFsub S hS), hcardeq] at hS'
    exact hS'

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
