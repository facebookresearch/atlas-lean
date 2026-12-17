/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.LogRegimeReduction
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.PolynomialRegime

/-!
# Blow-up distance and the two inputs of the logarithmic regime

A `B`-blowup of a phylogeny removes `B` edges (and the internal vertices left isolated) and
adds `B` new weighted edges to form a phylogeny on the same leaves (Roch–Sly, Definition 5.1).
For two `UTree`s on `Fin n` with distinct labels, both with `2n - 3` edges, `T'` arises from
`T` by a `B`-blowup up to isomorphism exactly when `T` has `2n - 3 - B` edges whose graph maps
into `T'` injectively on vertices, fixing every leaf label and keeping every weight. This is
`BlowupLE T T' B`, and `blowupDist T T'` is the least such `B`.

The logarithmic regime then rests on three statements about the theorem's own model:

* `BlowupCount f g Δ C p`: at most `(C n^p)^D` distinct leaf laws come from regular
  phylogenies within blow-up distance `D` of a regular phylogeny (Roch–Sly, Claim 5.1, which
  gives `(12 g Δ⁻¹ n²)^D` phylogenies up to isomorphism);
* `BlowupPos f g Δ`: regular phylogenies with different split sets are at blow-up distance
  at least `1`;
* `BlowupTest f g Δ C₁ C₂`: two regular phylogenies with different split sets are told apart
  by an event with error sum at most `C₁ e^{-C₂ k D}` at blow-up distance `D` (Roch–Sly,
  Lemma 1 in test form, proved there for `g < g*` from Propositions 1 and 3).

`mlSeqLength_kestenStigum_of_blowup` derives the theorem from these three statements and the
polynomial regime.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {n : ℕ}

/-- **Vertices of the tree graph.** Vertices of the graph of a `UTree` on `Fin n`: leaves by label,
internal vertices by their path from the root edge. -/
abbrev BVert (n : ℕ) : Type := Fin n ⊕ List Bool

/-- **Root vertex of a rooted subtree.** The vertex at the root of a rooted subtree whose
position is `pre`. -/
def rootVert (pre : List Bool) : RTree (Fin n) → BVert n
  | .leaf i => .inl i
  | .node _ _ _ _ => .inr pre

/-- **Weighted edges of a rooted subtree.** The weighted edges `(parent, child, length)` of a
rooted subtree whose position is `pre`. -/
def rEdgesAt (pre : List Bool) : RTree (Fin n) → List (BVert n × BVert n × ℝ)
  | .leaf _ => []
  | .node a l b r =>
      (.inr pre, rootVert (pre ++ [false]) l, a) :: (.inr pre, rootVert (pre ++ [true]) r, b) ::
        (rEdgesAt (pre ++ [false]) l ++ rEdgesAt (pre ++ [true]) r)

/-- **Weighted edges of an unrooted tree.** The root edge and the edges of the two sides of a
`UTree`. This graph view is used only to define the blow-up distance; it is faithful to Roch–Sly's
Definition 5.1 because two `UTree`s on `Fin n` with distinct labels both have `2n - 3` edges, so
after keeping `2n - 3 - B` edges of one inside the other, exactly `B` edges of the other remain to
be added. -/
def uEdgesG (T : UTree (Fin n)) : List (BVert n × BVert n × ℝ) :=
  (rootVert [false] T.left, rootVert [true] T.right, T.len) ::
    (rEdgesAt [false] T.left ++ rEdgesAt [true] T.right)

/-- **Vertices of a list of edges.** The vertices met by a list of edges. -/
def edgeVerts (F : List (BVert n × BVert n × ℝ)) : Set (BVert n) :=
  {v | ∃ e ∈ F, v = e.1 ∨ v = e.2.1}

/-- **Blow-up relation.** `T'` arises from `T` by a `B`-blowup: `T` has `|E(T)| - B` edges (a
sublist `F` of its edges) whose graph maps into `T'` by a vertex map `φ` that fixes every leaf
label, is injective on the leaves and the vertices of `F`, and sends each kept edge to an edge of
`T'` of the same weight. -/
def BlowupLE (T T' : UTree (Fin n)) (B : ℕ) : Prop :=
  ∃ (F : List (BVert n × BVert n × ℝ)) (φ : BVert n → BVert n),
    F.Sublist (uEdgesG T) ∧ F.length + B = (uEdgesG T).length ∧
      (∀ i : Fin n, φ (.inl i) = .inl i) ∧
      Set.InjOn φ (Set.range Sum.inl ∪ edgeVerts F) ∧
      ∀ e ∈ F, (φ e.1, φ e.2.1, e.2.2) ∈ uEdgesG T' ∨ (φ e.2.1, φ e.1, e.2.2) ∈ uEdgesG T'

theorem blowupLE_length (T T' : UTree (Fin n)) : BlowupLE T T' (uEdgesG T).length := by
  refine ⟨[], id, List.nil_sublist _, by simp, fun _ => rfl, ?_, by simp⟩
  exact Set.injOn_id _

/-- **Blow-up distance** (Roch–Sly, Definition 5.1): the least `B` such that `T'` arises from
`T` by a `B`-blowup.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Definition 5.1)][roch2017phase]. -/
noncomputable def blowupDist (T T' : UTree (Fin n)) : ℕ :=
  sInf {B | BlowupLE T T' B}

theorem blowupLE_blowupDist (T T' : UTree (Fin n)) : BlowupLE T T' (blowupDist T T') :=
  Nat.sInf_mem (s := {B | BlowupLE T T' B}) ⟨_, blowupLE_length T T'⟩

/-- **Input 1, the neighbourhood count**: for every `n ≥ 2`, every regular phylogeny `T₀` on `n`
taxa and every `D`, at most `(C n^p)^D` distinct leaf laws come from regular phylogenies within
blow-up distance `D` of `T₀`. (Roch–Sly, Claim 5.1, count the phylogenies obtained by a
`D`-blowup, with `p = 2`.) -/
def BlowupCount (f g Δ : ℝ) (C p : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ D : ℕ,
    {ℓ : PMF (Fin n → Bool) | ∃ T ∈ regPhylo f g Δ n, leafLaw T = ℓ ∧
      blowupDist T₀ T ≤ D}.encard ≤ ((C * n ^ p) ^ D : ℕ)

/-- **Input 2, positivity**: regular phylogenies on `n ≥ 2` taxa with different split sets are at
blow-up distance at least `1`. -/
def BlowupPos (f g Δ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ T ∈ regPhylo f g Δ n,
    utreeSplitSet T ≠ utreeSplitSet T₀ → 1 ≤ blowupDist T₀ T

/-- **Input 3, the distance-dependent test**: for every `k`, two regular phylogenies `T₀`, `T` on
`n ≥ 2` taxa with different split sets are told apart by an event whose error sum under `k` sites
(the probability of the event under `T₀` plus that of its complement under `T`) is at most
`C₁ e^{-C₂ k D}`, `D` the blow-up distance from `T₀` to `T`. -/
def BlowupTest (f g Δ C₁ C₂ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ T ∈ regPhylo f g Δ n,
    utreeSplitSet T ≠ utreeSplitSet T₀ → ∀ k : ℕ,
      ∃ A : Set (Fin k → (Fin n → Bool)),
        (datasetLaw T₀ k).real A + (datasetLaw T k).real Aᶜ ≤
          C₁ * Real.exp (-C₂ * k * blowupDist T₀ T)

/-- **The phase transition from the three inputs.** Let `ΨML` be a maximum-likelihood estimator over
`𝕐_{f,g}[Δ]` with `0 < Δ < f ≤ g` and `0 < δ < 1`. If the neighbourhood count
(`BlowupCount f g Δ C p` for some `C` and `p`) and positivity (`BlowupPos f g Δ`) hold, and the
distance-dependent test (`BlowupTest f g Δ C₁ C₂` for some `C₁ ≥ 0` and `C₂ > 0`) holds whenever `g`
is below the Kesten–Stigum threshold, then: when `g` is below the threshold, some `κ` has
`⌈κ log n⌉₊` sites solve the reconstruction problem at every `n ≥ 2`; when `g` is at or above it,
some `K` has `n^K` sites do so. The logarithmic part is the source's union-bound argument, and the
polynomial regime its polynomial bound (§2.3), with a quartet test derived here.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (proof of Theorem 3, and §2.3)][roch2017phase]. -/
theorem mlSeqLength_kestenStigum_of_blowup
    (Δ f g δ : ℝ) (hΔ : 0 < Δ) (hf : Δ < f)
    (hfg : f ≤ g) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ΨML : ReconMethod) (hML : IsMaxLikelihood ΨML f g Δ)
    (hcount : ∃ C p : ℕ, BlowupCount f g Δ C p) (hpos : BlowupPos f g Δ)
    (htest : g < kestenStigumThreshold →
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 < C₂ ∧ BlowupTest f g Δ C₁ C₂) :
    (g < kestenStigumThreshold →
      ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊) ∧
    (kestenStigumThreshold ≤ g →
      ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n (n ^ K)) := by
  refine ⟨fun hg => ?_, fun _ => solvesWith_pow hΔ hf hfg hδ hML⟩
  obtain ⟨C, p, hC⟩ := hcount
  obtain ⟨C₁, C₂, hC₁, hC₂, hT⟩ := htest hg
  exact solvesWith_log_of_count_test (hΔ.trans hf) hΔ hδ hδ1 hML (fun _ => blowupDist) C p hC
    hpos hC₁ hC₂ hT

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
