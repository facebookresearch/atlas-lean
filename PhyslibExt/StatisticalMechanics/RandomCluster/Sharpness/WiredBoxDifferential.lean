/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.ActiveBoundaryDifferential
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolume
public import PhyslibExt.StatisticalMechanics.RandomCluster.ActiveBoundaryEquiv
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.SegmentConn

/-!
# Differential inequality for the wired box

The box graph with its edges embedded in `ℤ^d`, the wired boundary condition, and the OSSS
differential inequality for the probability that the origin is connected to the boundary.

## i. Overview

`boxActiveEdge` embeds the edges of the box of radius `n` into `ℤ^d`, and `wiredBoxBoundaryGraph`
wires its boundary. The active boundary-conditioned crossing probability equals the full wired one
(`activeBox_crossProb_eq_wiredFull`), and so does its derivative.
`wired_box_differential_inequality` gives `c θ / D ≤ θ'`, unconditional for `q ≥ 1`, `0 < β ≤ β₀`.

## ii. Key results

- `activeBox_crossProb_eq_wiredFull`: active and full wired crossing probabilities agree.
- `wired_box_differential_inequality`: the OSSS differential inequality for the wired box, for
  `d, n ≥ 1`, `q ≥ 1` and `0 < β ≤ β₀`, with `c > 0` depending on these.

## iii. Table of contents

- A. The embedded box graph
- B. Wired boundary condition
- C. Differential inequality

## iv. References

* H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster and Potts
  models via decision trees*, Ann. of Math. 189 (2019).
-/

@[expose] public section

open scoped BigOperators
open Finset Set

namespace StatMech
namespace OSSS
namespace WiredBoxDifferential

open StatMech.Lattice RevealmentConstruction AdaptiveCovLowerGeom
open ActiveBoundaryDifferential
open FK RevealmentTranslation

/-! ## A. The embedded box graph -/

/-- The embedding of an edge of the box graph into the edges of `ℤ^d`. -/
def boxActiveEdge (d n : Nat) :
    (boxGraph d n).edgeSet -> Sym2 (Site d) :=
  fun e => edgeIncl d n e.1

/-- An endpoint of a box edge, as a site of `ℤ^d`: the first entry of the ordered pair chosen
  (by `Quot.out`) to represent the edge. -/
noncomputable def boxActiveEndU (d n : Nat) :
    (boxGraph d n).edgeSet -> Site d :=
  fun e => (e.1.out.1 : boxVerts d n)

/-- The other endpoint of a box edge, as a site of `ℤ^d`: the second entry of the ordered pair
  chosen (by `Quot.out`) to represent the edge. -/
noncomputable def boxActiveEndV (d n : Nat) :
    (boxGraph d n).edgeSet -> Site d :=
  fun e => (e.1.out.2 : boxVerts d n)

lemma boxActiveEdge_injective (d n : Nat) :
    Function.Injective (boxActiveEdge d n) := by
  intro e f h
  apply Subtype.ext
  exact edgeIncl_injective d n h

lemma boxActiveEdge_eq_endpoints (d n : Nat)
    (e : (boxGraph d n).edgeSet) :
    boxActiveEdge d n e = s(boxActiveEndU d n e, boxActiveEndV d n e) := by
  change edgeIncl d n e.1 =
    s(((e.1.out.1 : boxVerts d n) : Site d),
      ((e.1.out.2 : boxVerts d n) : Site d))
  calc
    edgeIncl d n e.1 = edgeIncl d n s(e.1.out.1, e.1.out.2) :=
      congrArg (edgeIncl d n) e.1.out_eq.symm
    _ = s(((e.1.out.1 : boxVerts d n) : Site d),
        ((e.1.out.2 : boxVerts d n) : Site d)) := by
      rw [edgeIncl, Sym2.map_mk]

lemma boxActiveEnd_adj (d n : Nat) (e : (boxGraph d n).edgeSet) :
    (hypercubicLattice d).Adj (boxActiveEndU d n e) (boxActiveEndV d n e) := by
  have he : (boxGraph d n).Adj e.1.out.1 e.1.out.2 := by
    rw [← SimpleGraph.mem_edgeSet]
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
    rw [hout]
    exact e.2
  exact he

/-- The vertex boundary of the box of radius `n`, as a `Finset`. -/
noncomputable def osssBoundaryFinset (d n : Nat) : Finset (Site d) :=
  (vertexBoundary_finite d n).toFinset

@[simp] lemma mem_osssBoundaryFinset {d n : Nat} {x : Site d} :
    x ∈ osssBoundaryFinset d n <-> x ∈ vertexBoundary d n := by
  rw [osssBoundaryFinset, Set.Finite.mem_toFinset]

lemma origin_mem_osssBoxFinset (d n : Nat) :
    (0 : Site d) ∈ StatMech.Percolation.boxFinset d n := by
  rw [Percolation.mem_boxFinset]
  intro i
  simp

lemma origin_not_mem_osssBoundaryFinset (d k : Nat) :
    (0 : Site d) ∉ osssBoundaryFinset d k := by
  rw [mem_osssBoundaryFinset]
  intro h
  exact h.2 (by intro i; simp)

lemma boxActiveEndU_mem (d n : Nat) (e : (boxGraph d n).edgeSet) :
    boxActiveEndU d n e ∈ StatMech.Percolation.boxFinset d n := by
  rw [Percolation.mem_boxFinset]
  exact e.1.out.1.property

lemma boxActiveEndV_mem (d n : Nat) (e : (boxGraph d n).edgeSet) :
    boxActiveEndV d n e ∈ StatMech.Percolation.boxFinset d n := by
  rw [Percolation.mem_boxFinset]
  exact e.1.out.2.property

/-! ## B. Wired boundary condition -/

/-- The boundary clique on the box vertices: all boundary vertices are joined (wired boundary
  condition). -/
noncomputable def wiredBoxBoundaryGraph (d n : Nat) :
    SimpleGraph (boxVerts d n) :=
  Lattice.boundaryCliqueGraph (boxBoundary d n)

/-- Adjacency in the wired boundary graph is decidable. -/
noncomputable instance instDecidableRelWiredBoxBoundaryGraph (d n : Nat) :
    DecidableRel (wiredBoxBoundaryGraph d n).Adj := Classical.decRel _

/-- The probability, under the (normalized) wired random-cluster measure `wiredFkProb` on
  configurations of the pairs of box sites, with edge parameters `1 - exp(-β)` and cluster weight
  `q`, that the origin is connected by open edges of the box to the vertex boundary of the box. -/
noncomputable def wiredFullCrossMass (d n : Nat) (q beta : Real) : Real :=
  ∑ omega : ConfigSpace (Sym2 (boxVerts d n)),
    (FK.restrictActive (boxGraph d n) ⁻¹'
      crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n)).indicator
        (fun _ => (1 : Real)) omega *
      wiredFkProb (boxGraph d n) (boxBoundary d n)
        (1 - Real.exp (-beta)) q omega

lemma activeBox_crossProb_eq_wiredFull
    (d n : Nat) (q beta : Real) (hq : 1 <= q) (hbeta : 0 < beta) :
    FK.activeBCProbOf (boxGraph d n) (wiredBoxBoundaryGraph d n)
        (FK.betaParams (fun _ => 1) beta) q
        (crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n)) =
      wiredFullCrossMass d n q beta := by
  let p := 1 - Real.exp (-beta)
  have hp : 0 < p := by
    unfold p
    have hexp : Real.exp (-beta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hp1 : p < 1 := by
    unfold p
    linarith [Real.exp_pos (-beta)]
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hparam : FK.betaParams (fun _ : Sym2 (boxVerts d n) => (1 : Real)) beta =
      fun _ => p := by
    funext e
    simp [FK.betaParams, p]
  rw [hparam]
  exact FK.activeBCProbOf_boundaryClique_eq_wired (boxGraph d n)
      (boxBoundary d n) hp hp1 hq0
      (crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n))

lemma activeBox_cross_deriv_eq_wiredFull
    (d n : Nat) (q beta : Real) (hq : 1 <= q) (hbeta : 0 < beta) :
    deriv (fun b => FK.activeBCProbOf (boxGraph d n)
        (wiredBoxBoundaryGraph d n) (FK.betaParams (fun _ => 1) b) q
        (crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n))) beta =
      deriv (wiredFullCrossMass d n q) beta := by
  have hevent : ∀ᶠ b in nhds beta, 0 < b := Ioi_mem_nhds hbeta
  have heq : (fun b => FK.activeBCProbOf (boxGraph d n)
        (wiredBoxBoundaryGraph d n) (FK.betaParams (fun _ => 1) b) q
        (crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n))) =ᶠ[nhds beta]
      wiredFullCrossMass d n q := by
    filter_upwards [hevent] with b hb
    exact activeBox_crossProb_eq_wiredFull d n q b hq hb
  exact heq.deriv_eq

/-! ## C. Differential inequality -/

lemma boxGraph_edgeSet_nonempty (d n : Nat) (hd : 1 <= d) (hn : 1 <= n) :
    Nonempty (boxGraph d n).edgeSet := by
  let j : Fin d := ⟨0, hd⟩
  let x0 : Site d := 0
  let x1 : Site d := Function.update x0 j 1
  have hx0 : x0 ∈ box d n := by
    intro i
    simp [x0]
  have hx1 : x1 ∈ box d n := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa [x1, x0] using hn
    · simp [x1, x0, Function.update_of_ne hi]
  let v0 : boxVerts d n := ⟨x0, hx0⟩
  let v1 : boxVerts d n := ⟨x1, hx1⟩
  refine ⟨⟨s(v0, v1), ?_⟩⟩
  rw [SimpleGraph.mem_edgeSet]
  change (hypercubicLattice d).Adj x0 x1
  have hstep := Lattice.adj_update_succ x0 j 0
  simpa [x1, x0] using hstep

/-- The probability, under the wired random-cluster measure on the box of radius `n` with edge
  parameters `1 - exp(-β)` and cluster weight `q`, that the origin is connected by open edges of the
  box to the vertex boundary of the box. -/
noncomputable def wiredActiveTheta (d n : Nat) (q beta : Real) : Real :=
  Lindeberg.mean
    (FK.activeBCProb (boxGraph d n) (wiredBoxBoundaryGraph d n)
      (FK.betaParams (fun _ => 1) beta) q)
    (crossIndG (boxActiveEdge d n) 0 n)

open Classical in
/-- The OSSS denominator: four times the maximum, over sites `x` of the box of radius `n`, of the
  average over `j < n` of the probability, under the wired random-cluster measure on the box with
  edge parameters `1 - exp(-β)` and cluster weight `q`, that `x` is connected by open edges of the
  box to the sites at sup-norm distance `j` from `x` (the value is `0` when `n = 0`). -/
noncomputable def wiredActiveDenom (d n : Nat) (q beta : Real) : Real :=
  4 * (StatMech.Percolation.boxFinset d n).sup' (by
      exact ⟨0, origin_mem_osssBoxFinset d n⟩)
    (fun x => ∑ j ∈ Finset.range n,
      Lindeberg.mean
        (FK.activeBCProb (boxGraph d n) (wiredBoxBoundaryGraph d n)
          (FK.betaParams (fun _ => 1) beta) q)
        (fun omega => if ConnectedToSet d
          (liftCfg (boxActiveEdge d n) omega) x (centeredBoundary x j)
          then (1 : Real) else 0)) / (n : Real)

open Classical in
/-- OSSS differential inequality in the box with unit couplings: for `d ≥ 1`, `n ≥ 1`, `q ≥ 1` and
  `0 < β ≤ β₀`, there is `c > 0` (depending on all of these) with `c θ / D ≤ ∂θ/∂β`, where `θ` is
  the probability under the wired random-cluster measure on the box `Λ_n` with edge parameters
  `1 - exp(-β)` and cluster weight `q` that the origin is connected to `∂Λ_n`, and `D` is four times
  the maximum over sites `x` of `Λ_n` of the average over `j < n` of the probability that `x` is
  connected to the sites at distance `j` from `x`. -/
lemma wired_box_differential_inequality
    (d n : Nat) (hd : 1 <= d) (hn : 1 <= n)
    (q beta beta0 : Real) (hq : 1 <= q) (hbeta : 0 < beta)
    (hbeta0 : beta <= beta0) :
    exists c : Real, 0 < c ∧
      c * (Lindeberg.mean
          (FK.activeBCProb (boxGraph d n) (wiredBoxBoundaryGraph d n)
            (FK.betaParams (fun _ => 1) beta) q)
          (crossIndG (boxActiveEdge d n) 0 n) /
        (4 * (StatMech.Percolation.boxFinset d n).sup' (by
            exact ⟨0, origin_mem_osssBoxFinset d n⟩)
          (fun x => ∑ j ∈ Finset.range n,
            Lindeberg.mean
              (FK.activeBCProb (boxGraph d n) (wiredBoxBoundaryGraph d n)
                (FK.betaParams (fun _ => 1) beta) q)
              (fun omega => if ConnectedToSet d
                (liftCfg (boxActiveEdge d n) omega) x (centeredBoundary x j)
                then (1 : Real) else 0)) / (n : Real))) <=
      deriv (fun b => FK.activeBCProbOf (boxGraph d n)
        (wiredBoxBoundaryGraph d n) (FK.betaParams (fun _ => 1) b) q
        (crossEvent (boxActiveEdge d n) 0 (vertexBoundary d n))) beta := by
  let : Nonempty (boxGraph d n).edgeSet := boxGraph_edgeSet_nonempty d n hd hn
  let Lambda := StatMech.Percolation.boxFinset d n
  have hne : Lambda.Nonempty := ⟨0, origin_mem_osssBoxFinset d n⟩
  let disc0 : Nat -> Finset (Site d) := osssBoundaryFinset d
  let C := wiredBoxBoundaryGraph d n
  let J : Sym2 (boxVerts d n) -> Real := fun _ => 1
  have hJ : forall e, 0 < J e := fun _ => by norm_num
  have hinj := boxActiveEdge_injective d n
  have hcoh := boxActiveEdge_eq_endpoints d n
  have hadj := boxActiveEnd_adj d n
  have hl : forall e : (boxGraph d n).edgeSet,
      e ∈ (Finset.univ : Finset (boxGraph d n).edgeSet).toList := by simp
  have hdisc0sub : ∀ k, ∀ x ∈ disc0 k, x ∈ vertexBoundary d k := by
    intro k x hx
    simpa [disc0] using hx
  have hdisc0sup : ∀ k, ∀ x ∈ vertexBoundary d k, x ∈ disc0 k := by
    intro k x hx
    simpa [disc0] using hx
  have hoB : forall k, (0 : Site d) ∉ disc0 k := by
    intro k
    exact origin_not_mem_osssBoundaryFinset d k
  have ho : forall k : Nat, 1 <= k -> (0 : Site d) ∈ box d (k - 1) := by
    intro k hk i
    simp
  have hLu : forall e : (boxGraph d n).edgeSet,
      boxActiveEndU d n e ∈ Lambda := boxActiveEndU_mem d n
  have hLv : forall e : (boxGraph d n).edgeSet,
      boxActiveEndV d n e ∈ Lambda := boxActiveEndV_mem d n
  have hUbox : forall e : (boxGraph d n).edgeSet,
      boxActiveEndU d n e ∈ box d n := fun e => e.1.out.1.property
  have hVbox : forall e : (boxGraph d n).edgeSet,
      boxActiveEndV d n e ∈ box d n := fun e => e.1.out.2.property
  have hmain := activeBC_fk_differential_inequality
    (boxGraph d n) C J hJ q beta beta0 hq hbeta hbeta0 hinj hcoh hadj
    (0 : Site d) (Finset.univ : Finset (boxGraph d n).edgeSet).toList hl
    disc0 hdisc0sub hdisc0sup hoB ho n hn Lambda hne hLu hLv hUbox hVbox
  simpa [C, J, Lambda, disc0] using hmain

lemma wired_box_differential_inequality_full
    (d n : Nat) (hd : 1 <= d) (hn : 1 <= n)
    (q beta beta0 : Real) (hq : 1 <= q) (hbeta : 0 < beta)
    (hbeta0 : beta <= beta0) :
    exists c : Real, 0 < c ∧
      c * (wiredActiveTheta d n q beta / wiredActiveDenom d n q beta) <=
        deriv (wiredFullCrossMass d n q) beta := by
  obtain ⟨c, hc, hmain⟩ := wired_box_differential_inequality
    d n hd hn q beta beta0 hq hbeta hbeta0
  rw [activeBox_cross_deriv_eq_wiredFull d n q beta hq hbeta] at hmain
  exact ⟨c, hc, by
    simpa [wiredActiveTheta, wiredActiveDenom] using hmain⟩

end WiredBoxDifferential
end OSSS
end StatMech
