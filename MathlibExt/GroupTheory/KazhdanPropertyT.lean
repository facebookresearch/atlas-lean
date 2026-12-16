/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Kazhdan's property (T) for locally compact groups

This file defines, for a representation of a group on a complex normed space, its
`(Q, ε)`-invariant vectors and, when the group carries a topology, what it means for the
representation to almost have invariant vectors. For a locally compact Hausdorff topological group
`G`, it defines Kazhdan pairs and Kazhdan's property (T): `G` has property (T) when it admits a
Kazhdan pair. It proves the two characterisations of property (T): it holds exactly when `G` admits
a Kazhdan pair, and exactly when every strongly continuous unitary representation of `G` on a
complex Hilbert space in the universe of `G` that almost has invariant vectors has a nonzero
invariant vector.

## Main definitions

* `HasPropertyT G`: the group `G` has Kazhdan's property (T).

## Main results

* `hasPropertyT_spec`: the two characterisations of property (T).

## Implementation notes

The declarations use the namespace `MathlibExt.GroupTheory.KazhdanPropertyTWanted`, so their full
names are unchanged. Property (T) is defined as the existence of a Kazhdan pair, so the first
characterisation holds by definition. For the second, suppose that no pair is a Kazhdan pair.
Choose, for each compact subset `Q` and each `ε > 0`, a strongly continuous unitary representation
with a `(Q, ε)`-invariant vector and no nonzero invariant vector, and take the Hilbert sum
(`lp _ 2`) of these representations over all such pairs `(Q, ε)`. The Hilbert sum is unitary and
strongly continuous, almost has invariant vectors, and has no nonzero invariant vector, since each
coordinate of an invariant vector is invariant.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press,
  2008, Introduction, p. 1, in the publisher's online excerpt: Kazhdan's definition of property
  (T). Chapter 1, §1.1, Definitions 1.1.1 and 1.1.3, which the docstrings cite (not read;
  unverified).
* M. E. B. Bekka, P.-A. Cherix and P. Jolissaint, *Kazhdan constants associated with Laplacian on
  connected Lie groups*, Journal of Lie Theory 8 (1998), 95–110, Definition 1.1, p. 95: property
  (T) through almost invariant vectors.
* D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
  subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, which the docstrings cite
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

set_option autoImplicit false

universe u

-- A `(Q, ε)`-invariant vector: a nonzero vector moved by less than `ε` times its norm by each
-- element of `Q`.
@[nolint docBlame]
def IsQEInvariantVector {G E : Type u} [Group G] [NormedAddCommGroup E] [Module ℂ E]
    (π : Representation ℂ G E) (Q : Set G) (ε : ℝ) (ξ : E) : Prop :=
  ξ ≠ 0 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε * ‖ξ‖

-- The representation admits a `(Q, ε)`-invariant vector for every compact `Q` and every `ε > 0`.
@[nolint docBlame]
def AlmostHasInvariantVectors {G E : Type u} [TopologicalSpace G] [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∀ (Q : Set G) (ε : ℝ), IsCompact Q → 0 < ε → ∃ ξ : E, IsQEInvariantVector π Q ε ξ

-- The representation fixes some nonzero vector.
@[nolint docBlame]
def HasNonzeroInvariantVector {G E : Type u} [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ ∀ g : G, π g ξ₀ = ξ₀

-- `(Q, ε)` is a Kazhdan pair: `Q` is compact, `ε > 0`, and every strongly continuous unitary
-- representation of `G` on a complex Hilbert space in the universe of `G` that has a
-- `(Q, ε)`-invariant vector has a nonzero invariant vector. The binders are kept as stated; the
-- body does not use the last three instance arguments.
@[nolint docBlame unusedArguments]
def IsKazhdanPair {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (Q : Set G) (ε : ℝ) : Prop :=
  IsCompact Q ∧ 0 < ε ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Representation ℂ G E),
      (∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖) →
      (∀ ξ : E, Continuous fun g => π g ξ) →
      (∃ ξ : E, IsQEInvariantVector π Q ε ξ) →
      HasNonzeroInvariantVector π

/-- **Kazhdan's property (T) for locally compact groups.** Let $G$ be a locally compact Hausdorff
topological group. For a compact subset $Q \subseteq G$ and $\varepsilon > 0$, a vector $\xi$ of a
strongly continuous unitary representation $(\pi, \mathcal{H})$ of $G$ on a complex Hilbert space
$\mathcal{H}$ is $(Q, \varepsilon)$-invariant if
$\sup_{g \in Q} \|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$, and $(Q, \varepsilon)$ is a Kazhdan pair
for $G$ if every such representation admitting a $(Q, \varepsilon)$-invariant vector admits a
nonzero invariant vector. Then $G$ has Kazhdan's property (T) if $G$ admits a Kazhdan pair
$(Q, \varepsilon)$. Two characterisations of this property are stated on the page *Characterisations
of Kazhdan's property (T) for locally compact groups*.

Source: Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press, 2008, Chapter 1, §1.1, Definitions 1.1.1 and 1.1.3, [DOI](https://doi.org/10.1017/CBO9780511542749). -/
public def HasPropertyT (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] : Prop :=
  ∃ (Q : Set G) (ε : ℝ), IsKazhdanPair Q ε

/-! ### The Hilbert sum of a family of unitary representations -/

section HilbertSum

variable {G : Type u} [Group G] {ι : Type u} {E : ι → Type u}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

-- The coordinatewise action of a family of unitary representations on their Hilbert sum.
private noncomputable def sumRep (π : ∀ i, Representation ℂ G (E i))
    (hπ : ∀ i (g : G) (ξ : E i), ‖π i g ξ‖ = ‖ξ‖) : Representation ℂ G (lp E 2) where
  toFun g :=
    { toFun := fun f => ⟨fun i => π i g (f i), by
        have h : (fun i => ‖π i g (f i)‖) = fun i => ‖f i‖ := funext fun i => hπ i g (f i)
        exact memℓp_norm_iff.1 (h ▸ memℓp_norm_iff.2 f.2)⟩
      map_add' := fun f f' => by ext i; simp; rfl
      map_smul' := fun c f => by ext i; simp }
  map_one' := by ext f i; simp
  map_mul' g h := by ext f i; simp

private theorem sumRep_apply (π : ∀ i, Representation ℂ G (E i))
    (hπ : ∀ i (g : G) (ξ : E i), ‖π i g ξ‖ = ‖ξ‖) (g : G) (f : lp E 2) (i : ι) :
    sumRep π hπ g f i = π i g (f i) := rfl

private theorem norm_sumRep (π : ∀ i, Representation ℂ G (E i))
    (hπ : ∀ i (g : G) (ξ : E i), ‖π i g ξ‖ = ‖ξ‖) (g : G) (f : lp E 2) :
    ‖sumRep π hπ g f‖ = ‖f‖ := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  simp only [sumRep_apply, hπ]

private theorem sumRep_single [DecidableEq ι] (π : ∀ i, Representation ℂ G (E i))
    (hπ : ∀ i (g : G) (ξ : E i), ‖π i g ξ‖ = ‖ξ‖) (g : G) (i : ι) (x : E i) :
    sumRep π hπ g (lp.single 2 i x) = lp.single 2 i (π i g x) := by
  ext j
  rw [sumRep_apply]
  by_cases h : j = i
  · subst h
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ h, map_zero]

private theorem continuous_sumRep (π : ∀ i, Representation ℂ G (E i))
    (hπ : ∀ i (g : G) (ξ : E i), ‖π i g ξ‖ = ‖ξ‖) [TopologicalSpace G]
    (hc : ∀ i (ξ : E i), Continuous fun g => π i g ξ) (f : lp E 2) :
    Continuous fun g => sumRep π hπ g f := by
  classical
  have hs : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, lp.single 2 i (f i))
      (SummationFilter.unconditional ι).filter (nhds f) := lp.hasSum_single (by norm_num) f
  refine TendstoUniformly.continuous
    (F := fun (s : Finset ι) g => sumRep π hπ g (∑ i ∈ s, lp.single 2 i (f i)))
    (p := (SummationFilter.unconditional ι).filter) ?_ (Filter.Frequently.of_forall fun s => ?_)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hs ε hε] with s hs' g
    rw [dist_eq_norm, ← map_sub, norm_sumRep, ← dist_eq_norm, dist_comm]
    exact hs'
  · simp only [map_sum, sumRep_single]
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (E := E) (p := 2) i).continuous.comp (hc i (f i))

end HilbertSum

-- A strongly continuous unitary representation with a `(Q, ε)`-invariant vector and no nonzero
-- invariant vector: a witness that `(Q, ε)` is not a Kazhdan pair.
private structure NotKazhdanWitness (G : Type u) [TopologicalSpace G] [Group G] (Q : Set G)
    (ε : ℝ) where
  E : Type u
  [instNormed : NormedAddCommGroup E]
  [instInner : InnerProductSpace ℂ E]
  [instComplete : CompleteSpace E]
  π : Representation ℂ G E
  unitary : ∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖
  continuous : ∀ ξ : E, Continuous fun g => π g ξ
  ξ : E
  isQEInvariant : IsQEInvariantVector π Q ε ξ
  noInvariant : ¬ HasNonzeroInvariantVector π

attribute [local instance] NotKazhdanWitness.instNormed NotKazhdanWitness.instInner
  NotKazhdanWitness.instComplete

/-- **Characterisations of Kazhdan's property (T) for locally compact groups.** A locally compact
topological group $G$ has Kazhdan's property (T) if every continuous unitary representation of $G$
on a Hilbert space that admits almost-invariant unit vectors over compact subsets already admits a
nonzero $G$-invariant vector.

Let $G$ be a locally compact Hausdorff topological group. For a compact subset $Q \subseteq G$ and
$\varepsilon > 0$, a vector $\xi$ of a strongly continuous unitary representation
$(\pi, \mathcal{H})$ of $G$ on a complex Hilbert space $\mathcal{H}$ is $(Q, \varepsilon)$-invariant
if $\xi \ne 0$ and $\|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$ for every $g \in Q$, equivalently
$\sup_{g \in Q} \|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$; the pair $(Q, \varepsilon)$ is a Kazhdan
pair if every such representation admitting a $(Q, \varepsilon)$-invariant vector admits a nonzero
invariant vector; and $(\pi, \mathcal{H})$ almost has invariant vectors if it admits a
$(Q, \varepsilon)$-invariant vector for every compact $Q \subseteq G$ and every $\varepsilon > 0$.
Then $G$ has Kazhdan's property (T) if and only if $G$ admits a Kazhdan pair, and $G$ has Kazhdan's
property (T) if and only if every such representation that almost has invariant vectors admits a
nonzero invariant vector. In both characterisations, the Hilbert spaces range over the same universe
as the group.

Source: Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press, 2008, Chapter 1, §1.1, Definitions 1.1.1 and 1.1.3, [DOI](https://doi.org/10.1017/CBO9780511542749).

Source: D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI](https://doi.org/10.1007/BF01075866) (historical credit).
-/
public theorem hasPropertyT_spec (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    (HasPropertyT G ↔ ∃ (Q : Set G) (ε : ℝ), IsKazhdanPair Q ε) ∧
    (HasPropertyT G ↔ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (π : Representation ℂ G E),
      (∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖) →
      (∀ ξ : E, Continuous fun g => π g ξ) →
      AlmostHasInvariantVectors π → HasNonzeroInvariantVector π) := by
  classical
  refine ⟨Iff.rfl, ⟨?_, fun H => ?_⟩⟩
  · rintro ⟨Q, ε, hQ, hε, hK⟩ E _ _ _ π hu hc ha
    exact hK E π hu hc (ha Q ε hQ hε)
  · by_contra hT
    -- For each compact `Q` and `ε > 0`, a representation showing that `(Q, ε)` is not a
    -- Kazhdan pair.
    let I := {p : Set G × ℝ // IsCompact p.1 ∧ 0 < p.2}
    have hw : ∀ i : I, Nonempty (NotKazhdanWitness G i.1.1 i.1.2) := by
      rintro ⟨⟨Q, ε⟩, hQ, hε⟩
      have hnot : ¬ IsKazhdanPair Q ε := fun h => hT ⟨Q, ε, h⟩
      simp only [IsKazhdanPair, hQ, hε, true_and, not_forall] at hnot
      obtain ⟨E, _, _, _, π, hu, hc, ⟨ξ, hξ⟩, hno⟩ := hnot
      exact ⟨⟨E, π, hu, hc, ξ, hξ, hno⟩⟩
    let w : ∀ i : I, NotKazhdanWitness G i.1.1 i.1.2 := fun i => (hw i).some
    let F : I → Type u := fun i => (w i).E
    let ρ := sumRep (E := F) (fun i => (w i).π) (fun i => (w i).unitary)
    have hρu : ∀ g : G, ∀ f : lp F 2, ‖ρ g f‖ = ‖f‖ := norm_sumRep _ _
    have hρc : ∀ f : lp F 2, Continuous fun g => ρ g f :=
      continuous_sumRep _ _ (fun i => (w i).continuous)
    -- The Hilbert sum almost has invariant vectors.
    have hρa : AlmostHasInvariantVectors ρ := by
      intro Q ε hQ hε
      let i : I := ⟨(Q, ε), hQ, hε⟩
      obtain ⟨hξ0, hξ⟩ := (w i).isQEInvariant
      have h2 : (0 : ENNReal) < 2 := by norm_num
      refine ⟨lp.single 2 i (w i).ξ, ?_⟩
      unfold IsQEInvariantVector
      refine ⟨?_, fun g hg => ?_⟩
      · rw [← norm_ne_zero_iff, lp.norm_single h2]
        exact norm_ne_zero_iff.2 hξ0
      · have hsingle : ρ g (lp.single 2 i (w i).ξ) - lp.single 2 i (w i).ξ =
            lp.single 2 i ((w i).π g (w i).ξ - (w i).ξ) := by
          rw [sumRep_single, lp.single_sub]
        rw [hsingle, lp.norm_single h2, lp.norm_single h2]
        exact hξ g hg
    -- It has no nonzero invariant vector, since each coordinate of an invariant vector is
    -- invariant.
    obtain ⟨v, hv0, hv⟩ := H (lp F 2) ρ hρu hρc hρa
    refine hv0 (lp.ext (funext fun i => ?_))
    by_contra hvi
    apply (w i).noInvariant
    unfold HasNonzeroInvariantVector
    refine ⟨v i, hvi, fun g => ?_⟩
    have := congrArg (fun f : lp F 2 => f i) (hv g)
    simpa [ρ, sumRep_apply] using this

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
