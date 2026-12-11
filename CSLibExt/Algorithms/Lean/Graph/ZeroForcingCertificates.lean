/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs
public import CSLibExt.Complexity.NPComplete.PowerDominatingSetDefs
public import MathlibExt.Combinatorics.SimpleGraph.FortKernelSupport
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exact certificates for forced vertices

A vertex is unforced if and only if it belongs to a fort disjoint from the seeds. The maximal
such obstruction is the whole unforced region. Forts are also the supports of possible
symmetric-matrix null vectors over sufficiently large fields. Starting the same process at
the closed neighborhood of the seeds gives power domination instead of ordinary zero forcing.
-/

namespace MetaMathlibExt.Combinatorics.ZeroForcing

open MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber (Forced)
open MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet (Observed)
open SimpleGraph Matrix Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))

private theorem outside {F : Set (Fin n)} (hf : G.IsForcingFort F) (miss : Disjoint (S : Set _) F)
    {v} (hv : Forced G S v) : v ∉ F := by
  induction hv with
  | init mem => exact fun h => Set.disjoint_left.mp miss mem h
  | @force u v _ edge _ iu others =>
    intro inside; obtain ⟨w, hw, ne, adj⟩ := hf.2 u iu v inside edge
    exact others w adj ne hw

private theorem unforced_fort {v} (hv : ¬Forced G S v) :
    G.IsForcingFort {i | ¬Forced G S i} := by
  classical
  refine ⟨⟨v, hv⟩, ?_⟩; intro i hi j hj edge; by_contra! no
  have fi : Forced G S i := not_not.mp hi
  apply hj; exact Forced.force fi edge (fun w adj ne => by by_contra h; exact no w h ne adj)

/-- **Local fort certificate for an unforced vertex.** A vertex $v$ remains white from a
seed set $S$ exactly when it lies in a fort disjoint from $S$. If anything remains white,
the set of all remaining white vertices is itself a fort containing every disjoint fort.
In particular the initial set forces the whole graph exactly when it meets every fort.

Source: Cameron, Hogben, Kenter, Mojallal and Schuerger, *Forts, (fractional) zero forcing,
and Cartesian products of graphs*, [Theorem 1.3, p. 2](https://arxiv.org/pdf/2310.17904#page=2),
and Brimkov, Fast and Hicks, *Computational Approaches for Zero Forcing and Related Problems*,
[§4.2, Theorem 4, p. 12](https://arxiv.org/pdf/1704.02065v2#page=12). The latter proof
identifies the complement of a stalled closure as the disjoint fort. The pointwise form, and the
fact that the remaining white region contains every fort disjoint from the seeds, are derived
here from that proof. -/
public theorem not_forced_iff_fort (v : Fin n) :
    ¬Forced G S v ↔ ∃ F : Set (Fin n), G.IsForcingFort F ∧ Disjoint (S : Set _) F ∧ v ∈ F := by
  classical
  constructor
  · intro hv; exact ⟨_, unforced_fort G S hv,
      Set.disjoint_left.mpr (fun i mem nf => nf (.init mem)), hv⟩
  · rintro ⟨F, hf, miss, hv⟩ f; exact outside G S hf miss f hv

/-- **Zero forcing sets are exactly the transversals of the forts.** For a finite simple
undirected graph, a seed set eventually colors every vertex exactly when it intersects
every fort. No choice of an order of individual forces is required.

Source: Brimkov, Fast and Hicks, *Computational Approaches for Zero Forcing and Related
Problems*, [§4.2, Theorem 4 and proof, p. 12](https://arxiv.org/pdf/1704.02065v2#page=12),
and Cameron et al., [Theorem 1.3, p. 2](https://arxiv.org/pdf/2310.17904#page=2). -/
public theorem forces_iff_hits_forts : (∀ v, Forced G S v) ↔
    ∀ F : Set (Fin n), G.IsForcingFort F → ¬Disjoint (S : Set _) F := by
  constructor
  · intro all F hf miss; obtain ⟨v, hv⟩ := hf.1; exact outside G S hf miss (all v) hv
  · intro hit v; by_contra fail; obtain ⟨F, hf, miss, _⟩ := (not_forced_iff_fort G S v).mp fail
    exact hit F hf miss

/-- **One null vector certifies the entire unforced region.** If zero forcing stalls on a
finite graph, its remaining white vertices are exactly the support of one null vector of
one symmetric matrix with the graph's off-diagonal pattern. In fact any prescribed vector
with those nonzero coordinates can serve. The coefficient field must contain a scalar
other than zero and one.

Source: Cameron et al., [Theorem 1.3, p. 2](https://arxiv.org/pdf/2310.17904#page=2), and
Deaett et al., [Theorem 2.2, p. 594](https://par.nsf.gov/servlets/purl/10512386#page=4), for the fort
and real null-support characterizations. The certificate for the whole stalled region and
the field generality follow here. -/
public theorem stalled_region_kernel {K : Type*} [Field K] (third : ∃ t : K, t ≠ 0 ∧ t ≠ 1)
    (stall : ∃ v, ¬Forced G S v) (x : Fin n → K) (values : ∀ i, x i ≠ 0 ↔ ¬Forced G S i) :
    ∃ A : Matrix (Fin n) (Fin n) K, G.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 := by
  obtain ⟨v, hv⟩ := stall
  have support : Function.support x = {i | ¬Forced G S i} := Set.ext values
  have nz : x ≠ 0 := fun eq => ((values v).mpr hv) (congrFun eq v)
  apply (G.fort_iff_symmetric_kernel third x nz).mp; rw [support]; exact unforced_fort G S hv

/-- **A symmetric null vector witnesses exactly which vertex is not forced.** On a finite
graph with seeds $S$, over a field with a scalar other than zero and one, a vertex $v$ is
unforced exactly when some symmetric matrix with the graph's exact off-diagonal pattern
has a null vector vanishing on $S$ but nonzero at $v$. The witness matrix may depend on $v$.

Source: Cameron et al., [Theorem 1.3, p. 2](https://arxiv.org/pdf/2310.17904#page=2), and
Deaett et al., [Theorem 2.2, p. 594](https://par.nsf.gov/servlets/purl/10512386#page=4), for forts and
real null supports respectively. The pointwise, field-general equivalence is derived here. -/
public theorem not_forced_iff_kernel_witness {K : Type*} [Field K] (third : ∃ t : K, t ≠ 0 ∧ t ≠ 1)
    (v : Fin n) : ¬Forced G S v ↔ ∃ (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      G.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 ∧ (∀ i ∈ S, x i = 0) ∧ x v ≠ 0 := by
  classical
  rw [not_forced_iff_fort]; constructor
  · rintro ⟨F, hf, miss, hv⟩; let x (i : Fin n) : K := if i ∈ F then 1 else 0
    have supp : Function.support x = F := by ext i; simp [x, Function.mem_support]
    have nz : x ≠ 0 := by intro e; have eq := congrFun e v; simp [x, hv] at eq
    obtain ⟨A, pat, sym, ker⟩ := (G.fort_iff_symmetric_kernel third x nz).mp (supp ▸ hf)
    refine ⟨A, x, pat, sym, ker, fun i hi => ?_, by simp [x, hv]⟩
    simp [x, Set.disjoint_left.mp miss hi]
  · rintro ⟨A, x, pat, _, ker, van, nz⟩
    have non : x ≠ 0 := fun eq => nz (congrFun eq v)
    exact ⟨Function.support x, pat.fort_of_kernel G non ker,
      Set.disjoint_left.mpr (fun i hi hn => hn (van i hi)), nz⟩

/-- **Nullity bound from a zero forcing set.** If $S$ forces the whole finite graph, then
every matrix over any field with precisely its off-diagonal pattern has nullity at most
$|S|$. Numerical symmetry is not required. Restriction of null vectors to the coordinates
in $S$ is injective, so two null vectors agreeing on those coordinates agree everywhere.

Source: AIM Minimum Rank – Special Graphs Work Group, Proposition 2.4, as restated by
Barioli et al., *Zero forcing parameters and minimum rank problems*,
[Theorem 1.2, p. 4](https://arxiv.org/pdf/1003.2028#page=4), for the symmetric maximum-nullity bound.
The bound for an individual patterned matrix over any field, without numerical symmetry, is
derived here through the restriction map. -/
public theorem nullity_le_of_forces {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (pat : G.HasOffDiagPattern A) (all : ∀ v, Forced G S v) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ S.card := by
  have bound := (pat.eigenspace_bound G S ((forces_iff_hits_forts G S).mp all) 0).2
  rw [Module.End.eigenspace_zero] at bound; exact bound

/-- **Power domination is ordinary zero forcing after the initial neighborhood step.**
For a finite simple graph, a vertex is observed from $S$ precisely when ordinary zero
forcing reaches it from the closed neighborhood of $S$.

Source: Bläsius, Göttlicher and Schirneck, *Implicit Hitting Set Enumeration for Power
Dominating Sets*, [§2, p. 6](https://arxiv.org/pdf/2610.24214v1#page=6), for the two rules.
The equivalence with ordinary forcing from the closed neighborhood is derived here. -/
public theorem observed_iff_forced_closed [DecidableRel G.Adj] (v : Fin n) :
    Observed G S v ↔ Forced G (S ∪ S.biUnion (fun i => G.neighborFinset i)) v := by
  constructor
  · intro h; induction h with
    | mem m => exact .init (mem_union_left _ m)
    | adj m e =>
      exact .init (mem_union_right _ (mem_biUnion.mpr ⟨_, m, (G.mem_neighborFinset ..).mpr e⟩))
    | propagate _ adj _ ih other => exact .force ih adj other
  · intro h; induction h with
    | init m =>
      rcases mem_union.mp m with m | e
      · exact .mem m
      · obtain ⟨i, mem, edge⟩ := mem_biUnion.mp e
        exact .adj mem ((G.mem_neighborFinset ..).mp edge)
    | force _ adj _ ih other => exact .propagate ih adj other

/-- **Power domination as hitting the closed neighborhoods of forts.** A seed set observes
every vertex of a finite graph exactly when for every fort at least one seed is in it or
next to a vertex in it. The fort itself need not contain a seed.

Source: Smith and Hicks' fort-neighborhood characterization, as stated by Bläsius,
Göttlicher and Schirneck, *Implicit Hitting Set Enumeration for Power Dominating Sets*,
[§2, p. 6](https://arxiv.org/pdf/2610.24214v1#page=6). -/
public theorem observes_iff_hits_fort_neighborhoods : (∀ v, Observed G S v) ↔
    ∀ F : Set (Fin n), G.IsForcingFort F → ∃ i ∈ S, i ∈ F ∨ ∃ j ∈ F, G.Adj i j := by
  classical
  let N := S ∪ S.biUnion (fun i => G.neighborFinset i)
  have disj (F : Set (Fin n)) : ¬Disjoint (N : Set _) F ↔ ∃ i ∈ S, i ∈ F ∨ ∃ j ∈ F, G.Adj i j := by
    rw [Set.not_disjoint_iff]; constructor
    · rintro ⟨j, hj, hf⟩; rcases mem_union.mp hj with mem | mem
      · exact ⟨j, mem,.inl hf⟩
      · obtain ⟨i, hi, adj⟩ := mem_biUnion.mp mem
        exact ⟨i, hi, .inr ⟨j, hf, (G.mem_neighborFinset ..).mp adj⟩⟩
    · rintro ⟨i, mem, hf | ⟨j, hj, edge⟩⟩
      · exact ⟨i, mem_union_left _ mem, hf⟩
      · have m : j ∈ S.biUnion (fun s => G.neighborFinset s) :=
          mem_biUnion.mpr ⟨i, mem, (G.mem_neighborFinset ..).mpr edge⟩
        exact ⟨j, mem_union_right _ m, hj⟩
  simp_rw [observed_iff_forced_closed]; rw [forces_iff_hits_forts]
  exact forall_congr' (fun F => forall_congr' fun _ => disj F)

end MetaMathlibExt.Combinatorics.ZeroForcing
