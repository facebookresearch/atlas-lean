/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.FiniteGraphBoundaryDifferential
public import CSLibExt.Complexity.BooleanFunctions.DecisionTreeReindex
public import PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.CoarseGeometry

/-!
# OSSS differential inequality for the wired FK model in hexagonal-lattice boxes

Finite boxes of the hexagonal (honeycomb) lattice with wired boundary, the box-crossing
probabilities of the random-cluster measure, and the OSSS-type differential inequality for them.

## i. Overview

`hexagonalBoxGraph n` is the hexagonal lattice restricted to the vertices `(z, b)` with `z` in the
box of radius `n` (`b` the color), and `hexagonalBoxBoundaryGraph n` wires its outer shell into a
clique. The measure is the finite FK measure `FK.activeBCProb` with this wiring, cluster weight `q`
and edge parameter `1 - e^{-β}` (`FK.betaParams`). Two observables are studied:
- `hexagonalBoxCrossMass n q β`, the probability that the origin is connected to the boundary
  of the box of radius `n` (wired at radius `n`);
- `hexagonalOuterInnerTheta q β n`, the probability that the origin is connected to the shell
  of radius `n` under the measure wired at radius `2n`.
Both are increasing events, the shell-crossing event is monotone in the shell radius
(`hexagonalBox_reachOpen_crosses`), and the measure satisfies the FKG lattice condition for
`q ≥ 1`. Feeding these inputs to the generic OSSS covariance bound
(`FiniteGraphBoundaryDifferential`) and the Russo-type derivative formula gives:
- `hexagonal_outer_inner_differential_logistic`: `θ (1 - θ) / Δ ≤ dθ/dβ` with
  `Δ = 2 (1 + max_x Σ_{k ≤ n} φ(x ↔ ∂Λ_k)) / n`;
- `hexagonalBox_differential_inequality`: `c θ / Δ ≤ dθ/dβ` for some `c > 0`.

Fidelity: both are unconditional for `n ≥ 1`, `q ≥ 1`, `0 < β` (and `β ≤ β₀`). They discharge
the OSSS inputs (monotone increasing event, FKG, decision-tree revealment bound through the
shell sums) for this finite-volume wired measure. In `hexagonalBox_differential_inequality` the
constant `c` is existentially quantified after `n`, so the statement alone does not give an
`n`-uniform constant (the proof uses `c = c_R ∏_{e ∋ 0} e^{-β₀}`); the uniform version with
`Σ_n` is `hexagonal_outer_inner_differential_uniform` in `HexagonalOSSSUniform`.

## ii. Key results

- `hexagonalBox_reachOpen_crosses` : crossing to a far shell implies crossing every nearer
  shell. Unconditional.
- `hexagonal_outer_inner_differential_logistic` : OSSS differential inequality for the
  outer-wired inner crossing probability. Unconditional (`q ≥ 1`, `β > 0`).
- `hexagonalBox_differential_inequality` : OSSS differential inequality for the box crossing
  probability, with a non-uniform constant. Unconditional (`q ≥ 1`, `0 < β ≤ β₀`).

## iii. Table of contents

- A. Hexagonal boxes and their edges
- B. Shell crossings
- C. Wired crossing probabilities
- D. Covariance bounds and the differential inequality

## iv. References

- H. Duminil-Copin, A. Raoufi and V. Tassion, *Sharp phase transition for the random-cluster
  and Potts models via decision trees*, Ann. of Math. 189 (2019) 75–99.
- R. O'Donnell, M. Saks, O. Schramm and R. Servedio, *Every decision tree has an influential
  variable*, FOCS 2005.
-/

@[expose] public section

open scoped BigOperators
open Finset Set Filter Topology MeasureTheory SimpleGraph

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice
open StatMech.OSSS RevealmentConstruction LindebergTree DecisionTree
open StatMech.OSSS.FiniteGraphBoundaryDifferential

/-! ## A. Hexagonal boxes and their edges -/

/-- The vertices `(z, b)` of the hexagonal lattice with `z` in the box of radius `n`. -/
abbrev HexagonalBoxVertex (n : Nat) :=
  ↑((box 2 n) ×ˢ (Set.univ : Set Bool))

/-- The box vertices form a finite type. -/
noncomputable instance (n : Nat) : Fintype (HexagonalBoxVertex n) :=
  ((box_finite 2 n).prod Set.finite_univ).fintype

/-- The inclusion of box vertices into the hexagonal lattice. -/
def hexagonalBoxEmbedding (n : Nat) : HexagonalBoxVertex n → HexVertex :=
  Subtype.val

/-- The hexagonal lattice restricted to the box of radius `n`. -/
def hexagonalBoxGraph (n : Nat) : SimpleGraph (HexagonalBoxVertex n) :=
  SimpleGraph.comap (hexagonalBoxEmbedding n) hexagonalGraph

/-- Classical decidability of adjacency in the hexagonal box graph. -/
noncomputable instance (n : Nat) : DecidableRel (hexagonalBoxGraph n).Adj :=
  Classical.decRel _

/-- The black vertex `(0, false)` at the origin, as a vertex of the box. -/
def hexagonalBoxRoot (n : Nat) : HexagonalBoxVertex n :=
  ⟨(0, false), by simp⟩

open scoped Classical in
/-- The vertices of the box on the sup-norm sphere of radius `k`. -/
noncomputable def hexagonalBoxShell (n k : Nat) : Finset (HexagonalBoxVertex n) :=
  Finset.univ.filter fun x => (x.1.1 : Site 2) ∈ vertexBoundary 2 k

/-- The first endpoint of a box edge (a chosen representative of the unordered pair). -/
noncomputable def hexagonalBoxEndU (n : Nat) :
    (hexagonalBoxGraph n).edgeSet → HexagonalBoxVertex n :=
  fun e => e.1.out.1

/-- The second endpoint of a box edge. -/
noncomputable def hexagonalBoxEndV (n : Nat) :
    (hexagonalBoxGraph n).edgeSet → HexagonalBoxVertex n :=
  fun e => e.1.out.2

@[simp] lemma hexagonalBox_end_coherent
    (n : Nat) (e : (hexagonalBoxGraph n).edgeSet) :
    e.1 = s(hexagonalBoxEndU n e, hexagonalBoxEndV n e) := by
  exact e.1.out_eq.symm

lemma hexagonalBox_end_adj
    (n : Nat) (e : (hexagonalBoxGraph n).edgeSet) :
    (hexagonalBoxGraph n).Adj
      (hexagonalBoxEndU n e) (hexagonalBoxEndV n e) := by
  have he : (hexagonalBoxGraph n).Adj e.1.out.1 e.1.out.2 := by
    rw [← SimpleGraph.mem_edgeSet]
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
    rw [hout]
    exact e.2
  exact he

/-- The inclusion of the box of radius `n` into the box of radius `m ≥ n`. -/
def hexagonalBoxVertInclLE {n m : Nat} (h : n ≤ m) :
    HexagonalBoxVertex n → HexagonalBoxVertex m :=
  fun x => ⟨x.1, ⟨box_mono 2 h x.2.1, Set.mem_univ _⟩⟩

/-- The inclusion of edges of the box of radius `n` into the box of radius `m ≥ n`. -/
def hexagonalBoxEdgeLE {n m : Nat} (h : n ≤ m) :
    (hexagonalBoxGraph n).edgeSet → (hexagonalBoxGraph m).edgeSet := fun e =>
  ⟨Sym2.map (hexagonalBoxVertInclLE h) e.1, by
    have hpair : Sym2.map (hexagonalBoxVertInclLE h) e.1 =
        s(hexagonalBoxVertInclLE h e.1.out.1,
          hexagonalBoxVertInclLE h e.1.out.2) := by
      calc
        Sym2.map (hexagonalBoxVertInclLE h) e.1 =
            Sym2.map (hexagonalBoxVertInclLE h)
              s(e.1.out.1, e.1.out.2) := by
          exact congrArg (Sym2.map (hexagonalBoxVertInclLE h))
            e.1.out_eq.symm
        _ = _ := by rw [Sym2.map_mk]
    rw [hpair, SimpleGraph.mem_edgeSet]
    have he : (hexagonalBoxGraph n).Adj e.1.out.1 e.1.out.2 := by
      rw [← SimpleGraph.mem_edgeSet,
        show s(e.1.out.1, e.1.out.2) = e.1 from e.1.out_eq]
      exact e.2
    simpa [hexagonalBoxGraph, hexagonalBoxEmbedding,
      hexagonalBoxVertInclLE, boxVertInclLE] using he⟩

lemma hexagonalBoxEdgeLE_injective {n m : Nat} (h : n ≤ m) :
    Function.Injective (hexagonalBoxEdgeLE h) := by
  intro e f hef
  apply Subtype.ext
  have hv := congrArg Subtype.val hef
  change Sym2.map (hexagonalBoxVertInclLE h) e.1 =
    Sym2.map (hexagonalBoxVertInclLE h) f.1 at hv
  have hinj : Function.Injective (hexagonalBoxVertInclLE h) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : HexagonalBoxVertex m => (z : HexVertex)) hxy
  exact (Sym2.map.injective hinj) hv

/-! ## B. Shell crossings -/

lemma hexagonal_adj_mem_box_succ
    {k : Nat} {x y : HexVertex} (hx : x.1 ∈ box 2 k)
    (hxy : hexagonalGraph.Adj x y) :
    y.1 ∈ box 2 (k + 1) := by
  rw [hexagonalGraph_adj] at hxy
  rcases hxy with ⟨_, _, i, h⟩ | ⟨_, _, i, h⟩
  · intro j
    have hj := hx j
    fin_cases i <;> fin_cases j <;>
      simp [hexagonalStep, funext_iff] at h hj ⊢ <;> omega
  · intro j
    have hj := hx j
    fin_cases i <;> fin_cases j <;>
      simp [hexagonalStep, funext_iff] at h hj ⊢ <;> omega

lemma hexagonal_adj_mem_box_of_mem_pred
    {k : Nat} (hk : 1 ≤ k) {x y : HexVertex}
    (hx : x.1 ∈ box 2 (k - 1)) (hxy : hexagonalGraph.Adj x y) :
    y.1 ∈ box 2 k := by
  simpa [Nat.sub_add_cancel hk] using hexagonal_adj_mem_box_succ hx hxy

open scoped Classical in
lemma hexagonalBox_reachOpen_crosses
    {n k m : Nat} (hk : 1 ≤ k) (hkm : k ≤ m)
    (omega : ConfigSpace (hexagonalBoxGraph n).edgeSet)
    (h : ConnOpenSet (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega
      (hexagonalBoxRoot n) (hexagonalBoxShell n m)) :
    ConnOpenSet (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega
      (hexagonalBoxRoot n) (hexagonalBoxShell n k) := by
  obtain ⟨b, hb, hreach⟩ := h
  have hbOuter : b.1.1 ∉ box 2 (k - 1) := by
    have hbN := (Finset.mem_filter.mp hb).2.2
    intro hbk
    exact hbN (box_mono 2 (by omega) hbk)
  have hroot : (hexagonalBoxRoot n).1.1 ∈ box 2 (k - 1) := by
    intro j
    simp [hexagonalBoxRoot]
  have hfirst : ∀ {x b : HexagonalBoxVertex n},
      ReachOpen (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega x b →
      x.1.1 ∈ box 2 (k - 1) → b.1.1 ∉ box 2 (k - 1) →
      ConnOpenSet (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega x
        (hexagonalBoxShell n k) := by
    intro x b hr
    induction hr with
    | refl x => intro hx hnot; exact (hnot hx).elim
    | @step x y z e hopen hpair hrest ih =>
        intro hx hz
        have hxy : (hexagonalBoxGraph n).Adj x y := by
          rcases hpair with hpair | hpair
          · rw [← hpair.1, ← hpair.2]
            exact hexagonalBox_end_adj n e
          · rw [← hpair.1, ← hpair.2]
            exact (hexagonalBox_end_adj n e).symm
        by_cases hy : y.1.1 ∈ box 2 (k - 1)
        · obtain ⟨w, hw, hwy⟩ := ih hy hz
          exact ⟨w, hw, ReachOpen.step e hopen hpair hwy⟩
        · have hyk : y.1.1 ∈ box 2 k :=
            hexagonal_adj_mem_box_of_mem_pred hk hx hxy
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk, hy⟩,
            ReachOpen.step e hopen hpair (ReachOpen.refl y)⟩
  exact hfirst hreach hroot hbOuter

lemma hexagonalBoxGraph_edgeSet_nonempty (n : Nat) (hn : 1 ≤ n) :
    Nonempty (hexagonalBoxGraph n).edgeSet := by
  let x : HexagonalBoxVertex n := hexagonalBoxRoot n
  let yFull := hexagonalNeighbor (hexagonalBoxEmbedding n x) 0
  let y : HexagonalBoxVertex n :=
    ⟨yFull, ⟨by
      intro j
      fin_cases j <;>
        simp [yFull, x, hexagonalBoxRoot, hexagonalBoxEmbedding,
          hexagonalNeighbor, hexagonalStep]
      omega, Set.mem_univ _⟩⟩
  refine ⟨⟨s(x, y), ?_⟩⟩
  change hexagonalGraph.Adj (hexagonalBoxEmbedding n x)
    (hexagonalBoxEmbedding n y)
  simpa [y, yFull, hexagonalBoxEmbedding] using
    hexagonal_adj_neighbor (hexagonalBoxEmbedding n x) 0

/-! ## C. Wired crossing probabilities -/

/-- The wiring graph joining all vertices of the outer shell of the box. -/
noncomputable def hexagonalBoxBoundaryGraph (n : Nat) :
    SimpleGraph (HexagonalBoxVertex n) :=
  boundaryCliqueGraph fun x => x ∈ hexagonalBoxShell n n

open scoped Classical in
/-- The wired FK probability that the origin is connected to the boundary of the box of radius `n`,
at edge parameter `1 - e^{-β}`. -/
noncomputable def hexagonalBoxCrossMass
    (n : Nat) (q beta : Real) : Real :=
  FK.activeBCProbOf (hexagonalBoxGraph n) (hexagonalBoxBoundaryGraph n)
    (FK.betaParams (fun _ => 1) beta) q
    (openCrossEvent (hexagonalBoxEndU n) (hexagonalBoxEndV n)
      (hexagonalBoxRoot n) (hexagonalBoxShell n n))

open scoped Classical in
/-- The wired FK probability that `x` is connected to the shell of radius `k`. -/
noncomputable def hexagonalBoxConnMass
    (n : Nat) (q beta : Real) (x : HexagonalBoxVertex n) (k : Nat) : Real :=
  Lindeberg.mean
    (FK.activeBCProb (hexagonalBoxGraph n) (hexagonalBoxBoundaryGraph n)
      (FK.betaParams (fun _ => 1) beta) q)
    (fun omega => if ConnOpenSet (hexagonalBoxEndU n)
      (hexagonalBoxEndV n) omega x (hexagonalBoxShell n k) then 1 else 0)

/-- The indicator, on configurations of the box of radius `2n`, that the origin is connected to the
shell of radius `n` inside the box of radius `n`. -/
noncomputable def hexagonalInnerCrossInd (n : Nat) :
    ConfigSpace (hexagonalBoxGraph (2 * n)).edgeSet → Real := fun omega =>
  (openCrossEvent (hexagonalBoxEndU n) (hexagonalBoxEndV n)
    (hexagonalBoxRoot n) (hexagonalBoxShell n n)).indicator (fun _ => 1)
      (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)

lemma hexagonalInnerCrossInd_monotone (n : Nat) :
    Monotone (hexagonalInnerCrossInd n) := by
  intro omega eta hle
  apply (openCrossEvent_isIncreasing (hexagonalBoxEndU n)
    (hexagonalBoxEndV n) (hexagonalBoxRoot n)
    (hexagonalBoxShell n n)).indicator_monotone
  intro e
  exact hle (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n) e)

open scoped Classical in
lemma hexagonalInnerCrossInd_idem (n : Nat)
    (omega : ConfigSpace (hexagonalBoxGraph (2 * n)).edgeSet) :
    hexagonalInnerCrossInd n omega * hexagonalInnerCrossInd n omega =
      hexagonalInnerCrossInd n omega := by
  unfold hexagonalInnerCrossInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

open scoped Classical in
/-- Under the measure wired at radius `2n`, the probability that `x` is connected to the shell of
radius `k` inside the box of radius `n`. -/
noncomputable def hexagonalOuterInnerConn
    (n : Nat) (q beta : Real) (x : HexagonalBoxVertex n) (k : Nat) : Real :=
  Lindeberg.mean
    (FK.activeBCProb (hexagonalBoxGraph (2 * n))
      (hexagonalBoxBoundaryGraph (2 * n))
      (FK.betaParams (fun _ => 1) beta) q)
    (fun omega => if ConnOpenSet (hexagonalBoxEndU n) (hexagonalBoxEndV n)
      (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)
      x (hexagonalBoxShell n k) then 1 else 0)

/-- The OSSS denominator `2 (1 + max_x Σ_{k ≤ n} φ(x ↔ shell k)) / n` for the outer-inner
observable. -/
noncomputable def hexagonalOuterInnerDenom
    (n : Nat) (q beta : Real) : Real :=
  let M := (Finset.univ : Finset (HexagonalBoxVertex n)).sup'
    ⟨hexagonalBoxRoot n, Finset.mem_univ _⟩
    (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalOuterInnerConn n q beta x k)
  2 * (1 + M) / (n : Real)

open scoped Classical in
/-- The outer-inner crossing probability `θ_n(β)`: the origin is connected to the shell of radius
`n` under the measure wired at radius `2n` (`1` for `n = 0`). -/
noncomputable def hexagonalOuterInnerTheta
    (q beta : Real) (n : Nat) : Real :=
  if n = 0 then 1 else
    Lindeberg.mean
      (FK.activeBCProb (hexagonalBoxGraph (2 * n))
        (hexagonalBoxBoundaryGraph (2 * n))
        (FK.betaParams (fun _ => 1) beta) q)
      (hexagonalInnerCrossInd n)

/-- The `β`-derivative of `θ_n(β)`. -/
noncomputable def hexagonalOuterInnerThetaPrime
    (n : Nat) (q beta : Real) : Real :=
  deriv (fun b => hexagonalOuterInnerTheta q b n) beta

/-- The partial sum `Σ_n(β) = Σ_{k < n} θ_k(β)`. -/
noncomputable def hexagonalOuterInnerSig
    (n : Nat) (q beta : Real) : Real :=
  ∑ k ∈ Finset.range n, hexagonalOuterInnerTheta q beta k

/-! ## D. Covariance bounds and the differential inequality -/

open scoped Classical in
lemma hexagonalOuterInnerDenom_pos
    (n : Nat) (hn : 1 ≤ n) (q beta : Real)
    (hq : 1 ≤ q) (hbeta : 0 < beta) :
    0 < hexagonalOuterInnerDenom n q beta := by
  let mu := FK.activeBCProb (hexagonalBoxGraph (2 * n))
    (hexagonalBoxBoundaryGraph (2 * n))
    (FK.betaParams (fun _ => 1) beta) q
  let M := (Finset.univ : Finset (HexagonalBoxVertex n)).sup'
    ⟨hexagonalBoxRoot n, Finset.mem_univ _⟩
    (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalOuterInnerConn n q beta x k)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmu0 : ∀ omega, 0 ≤ mu omega := fun omega =>
    (FK.activeBCProb_pos _ _
      (FK.betaParams_pos (fun _ => by norm_num) hbeta)
      (FK.betaParams_lt_one (fun _ => 1) beta) hq0 omega).le
  have hconn0 : ∀ x k, 0 ≤ hexagonalOuterInnerConn n q beta x k := by
    intro x k
    unfold hexagonalOuterInnerConn
    exact RevealmentTranslation.mean_indicator_nonneg hmu0 _
  have hM : 0 ≤ M := by
    let x : HexagonalBoxVertex n := hexagonalBoxRoot n
    have hx : x ∈ (Finset.univ : Finset (HexagonalBoxVertex n)) := Finset.mem_univ _
    have hx0 : 0 ≤ ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta x k :=
      Finset.sum_nonneg fun k _ => hconn0 x k
    exact hx0.trans (Finset.le_sup'
      (fun y => ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta y k) hx)
  have hnR : 0 < (n : Real) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  unfold hexagonalOuterInnerDenom
  change 0 < 2 * (1 + M) / (n : Real)
  positivity

open scoped Classical in
lemma hexagonal_outer_inner_hcov
    (n : Nat) (hn : 1 ≤ n) (q beta D : Real)
    (hq : 1 ≤ q) (hbeta : 0 < beta) (hD : 0 < D)
    (hsum : ∀ e : (hexagonalBoxGraph n).edgeSet,
      (∑ k : ↑(Finset.Icc 1 n),
        (Lindeberg.mean
          (FK.activeBCProb (hexagonalBoxGraph (2 * n))
            (hexagonalBoxBoundaryGraph (2 * n))
            (FK.betaParams (fun _ => 1) beta) q)
          (fun omega => if ConnOpenSet (hexagonalBoxEndU n)
            (hexagonalBoxEndV n)
            (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)
            (hexagonalBoxEndU n e) (hexagonalBoxShell n k)
            then (1 : Real) else 0) +
        Lindeberg.mean
          (FK.activeBCProb (hexagonalBoxGraph (2 * n))
            (hexagonalBoxBoundaryGraph (2 * n))
            (FK.betaParams (fun _ => 1) beta) q)
          (fun omega => if ConnOpenSet (hexagonalBoxEndU n)
            (hexagonalBoxEndV n)
            (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)
            (hexagonalBoxEndV n e) (hexagonalBoxShell n k)
            then (1 : Real) else 0))) ≤
        (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D) :
    let mu := FK.activeBCProb (hexagonalBoxGraph (2 * n))
      (hexagonalBoxBoundaryGraph (2 * n))
      (FK.betaParams (fun _ => 1) beta) q
    Lindeberg.mean mu (hexagonalInnerCrossInd n) *
        (1 - Lindeberg.mean mu (hexagonalInnerCrossInd n)) / D ≤
      ∑ e, Lindeberg.cov mu (hexagonalInnerCrossInd n) (Lindeberg.coord e) := by
  let mu := FK.activeBCProb (hexagonalBoxGraph (2 * n))
    (hexagonalBoxBoundaryGraph (2 * n))
    (FK.betaParams (fun _ => 1) beta) q
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hJ : ∀ e : Sym2 (HexagonalBoxVertex (2 * n)),
      0 < (fun _ => (1 : Real)) e := fun _ => by norm_num
  have hmain := hcov_reindexed_openCross_mass mu
    (FK.activeBCProb_pos _ _ (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one (fun _ => 1) beta) hq0)
    (FK.activeBCProb_sum_eq_one _ _ (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one (fun _ => 1) beta) hq0)
    (FK.activeBCProb_FKGLatticeCondition _ _ (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one (fun _ => 1) beta) hq)
    (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n))
    (hexagonalBoxEdgeLE_injective (by omega : n ≤ 2 * n))
    (hexagonalBoxEndU n) (hexagonalBoxEndV n) (hexagonalBoxRoot n)
    (Finset.univ : Finset (hexagonalBoxGraph n).edgeSet).toList
    (by simp) (hexagonalBoxShell n) (hexagonalBoxShell n)
    (by simp) (by simp) (by
      intro k hk
      simp [hexagonalBoxShell, hexagonalBoxRoot, vertexBoundary] at hk)
    (by
      intro k m hk hkm omega h
      exact hexagonalBox_reachOpen_crosses hk hkm omega h)
    n hn D hD hsum
  exact hmain

open scoped Classical in
lemma hexagonal_outer_inner_hcov_geom
    (n : Nat) (hn : 1 ≤ n) (q beta : Real)
    (hq : 1 ≤ q) (hbeta : 0 < beta) :
    let mu := FK.activeBCProb (hexagonalBoxGraph (2 * n))
      (hexagonalBoxBoundaryGraph (2 * n))
      (FK.betaParams (fun _ => 1) beta) q
    Lindeberg.mean mu (hexagonalInnerCrossInd n) *
        (1 - Lindeberg.mean mu (hexagonalInnerCrossInd n)) /
          hexagonalOuterInnerDenom n q beta ≤
      ∑ e, Lindeberg.cov mu (hexagonalInnerCrossInd n) (Lindeberg.coord e) := by
  let mu := FK.activeBCProb (hexagonalBoxGraph (2 * n))
    (hexagonalBoxBoundaryGraph (2 * n))
    (FK.betaParams (fun _ => 1) beta) q
  let M := (Finset.univ : Finset (HexagonalBoxVertex n)).sup'
    ⟨hexagonalBoxRoot n, Finset.mem_univ _⟩
    (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalOuterInnerConn n q beta x k)
  let D := 2 * (1 + M) / (n : Real)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmu0 : ∀ omega, 0 ≤ mu omega := fun omega =>
    (FK.activeBCProb_pos _ _
      (FK.betaParams_pos (fun _ => by norm_num) hbeta)
      (FK.betaParams_lt_one (fun _ => 1) beta) hq0 omega).le
  have hconn0 : ∀ x k, 0 ≤ hexagonalOuterInnerConn n q beta x k := by
    intro x k
    unfold hexagonalOuterInnerConn
    exact RevealmentTranslation.mean_indicator_nonneg hmu0 _
  have hM : 0 ≤ M := by
    let x : HexagonalBoxVertex n := hexagonalBoxRoot n
    have hx : x ∈ (Finset.univ : Finset (HexagonalBoxVertex n)) := Finset.mem_univ _
    have hx0 : 0 ≤ ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta x k :=
      Finset.sum_nonneg fun k _ => hconn0 x k
    exact hx0.trans (Finset.le_sup'
      (fun y => ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta y k) hx)
  have hnR : 0 < (n : Real) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : ∀ e : (hexagonalBoxGraph n).edgeSet,
      (∑ k : ↑(Finset.Icc 1 n),
        (Lindeberg.mean mu (fun omega => if ConnOpenSet
          (hexagonalBoxEndU n) (hexagonalBoxEndV n)
          (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)
          (hexagonalBoxEndU n e) (hexagonalBoxShell n k)
          then (1 : Real) else 0) +
        Lindeberg.mean mu (fun omega => if ConnOpenSet
          (hexagonalBoxEndU n) (hexagonalBoxEndV n)
          (restrictConfig (hexagonalBoxEdgeLE (by omega : n ≤ 2 * n)) omega)
          (hexagonalBoxEndV n e) (hexagonalBoxShell n k)
          then (1 : Real) else 0))) ≤
        (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D := by
    intro e
    have hu := Finset.le_sup'
      (fun x => ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta x k)
      (Finset.mem_univ (hexagonalBoxEndU n e))
    have hv := Finset.le_sup'
      (fun x => ∑ k : ↑(Finset.Icc 1 n),
        hexagonalOuterInnerConn n q beta x k)
      (Finset.mem_univ (hexagonalBoxEndV n e))
    have hcard : (Fintype.card (↑(Finset.Icc 1 n)) : Real) = n := by
      rw [Fintype.card_coe, Nat.card_Icc]
      norm_num
    rw [Finset.sum_add_distrib]
    change
      (∑ k : ↑(Finset.Icc 1 n),
          hexagonalOuterInnerConn n q beta (hexagonalBoxEndU n e) k) +
        (∑ k : ↑(Finset.Icc 1 n),
          hexagonalOuterInnerConn n q beta (hexagonalBoxEndV n e) k) ≤
        (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D
    calc
      _ ≤ M + M := add_le_add hu hv
      _ ≤ (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D := by
        rw [hcard]
        dsimp [D]
        rw [mul_div_cancel₀ _ hnR.ne']
        linarith
  have hmain := hexagonal_outer_inner_hcov n hn q beta D hq hbeta hD
    (by simpa [mu] using hsum)
  simpa [hexagonalOuterInnerDenom, mu, M, D] using hmain

open scoped Classical in
/-- OSSS differential inequality for the outer-wired hexagonal crossing probability:
`θ (1 - θ) / Δ ≤ dθ/dβ` for `n ≥ 1`, `q ≥ 1` and `β > 0` (Duminil-Copin–Raoufi–Tassion 2019). -/
lemma hexagonal_outer_inner_differential_logistic
    (n : Nat) (hn : 1 ≤ n) (q beta : Real)
    (hq : 1 ≤ q) (hbeta : 0 < beta) :
    hexagonalOuterInnerTheta q beta n *
        (1 - hexagonalOuterInnerTheta q beta n) /
          hexagonalOuterInnerDenom n q beta ≤
      hexagonalOuterInnerThetaPrime n q beta := by
  let : Nonempty (hexagonalBoxGraph (2 * n)).edgeSet :=
    hexagonalBoxGraph_edgeSet_nonempty (2 * n) (by omega)
  let G := hexagonalBoxGraph (2 * n)
  let C := hexagonalBoxBoundaryGraph (2 * n)
  let J : Sym2 (HexagonalBoxVertex (2 * n)) → Real := fun _ => 1
  let mu := FK.activeBCProb G C (FK.betaParams J beta) q
  let f := hexagonalInnerCrossInd n
  have hJ : ∀ e, 0 < J e := fun _ => by simp [J]
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hcov : Lindeberg.mean mu f * (1 - Lindeberg.mean mu f) /
        hexagonalOuterInnerDenom n q beta ≤
      ∑ e, Lindeberg.cov mu f (Lindeberg.coord e) := by
    simpa [G, C, J, mu, f] using
      hexagonal_outer_inner_hcov_geom n hn q beta hq hbeta
  have hpos : ∀ omega, 0 < mu omega :=
    FK.activeBCProb_pos G C (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one J beta) hq0
  have hmu1 : ∑ omega, mu omega = 1 :=
    FK.activeBCProb_sum_eq_one G C (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one J beta) hq0
  have hFKG : FKGLatticeCondition mu :=
    FK.activeBCProb_FKGLatticeCondition G C (FK.betaParams_pos hJ hbeta)
      (FK.betaParams_lt_one J beta) hq
  have hf : Monotone f := hexagonalInnerCrossInd_monotone n
  have hcov0 : ∀ e : G.edgeSet,
      0 ≤ FK.activeBCCov G C (FK.betaParams J beta) q f
        (Lindeberg.coord e) := by
    intro e
    rw [← ActiveBoundaryDifferential.cov_activeBC_eq]
    exact LindebergTree.cov_coord_nonneg hpos hmu1 hFKG hf e
  have hderiv := FK.hasDerivAt_activeBCMean_beta_sum G C hJ hbeta hq0 f
  have hderivEq :
      deriv (fun b => FK.activeBCMean G C (FK.betaParams J b) q f) beta =
        ∑ e : G.edgeSet, (J e.1 / (1 - Real.exp (-(beta * J e.1)))) *
          FK.activeBCCov G C (FK.betaParams J beta) q f
            (Lindeberg.coord e) := by
    rw [hderiv.deriv]
    simp only [FK.betaParams]
  have hpref : ∀ e : G.edgeSet,
      (1 : Real) ≤ J e.1 / (1 - Real.exp (-(beta * J e.1))) := by
    intro e
    have hden : 0 < 1 - Real.exp (-beta) := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -beta < 0)
      linarith
    simp only [J, mul_one]
    rw [le_div_iff₀ hden]
    linarith [Real.exp_pos (-beta)]
  have hRusso :
      ∑ e : G.edgeSet, FK.activeBCCov G C (FK.betaParams J beta) q f
          (Lindeberg.coord e) ≤
        deriv (fun b => FK.activeBCMean G C (FK.betaParams J b) q f) beta := by
    rw [hderivEq]
    simpa using RussoPrefactor.rp_prefactor_extraction
      (fun e : G.edgeSet => J e.1 / (1 - Real.exp (-(beta * J e.1))))
      (fun e => FK.activeBCCov G C (FK.betaParams J beta) q f
        (Lindeberg.coord e)) 1 hpref hcov0
  have hmain := hcov.trans (by
    simpa [ActiveBoundaryDifferential.cov_activeBC_eq, mu] using hRusso)
  have hn0 : n ≠ 0 := by omega
  simpa [hexagonalOuterInnerTheta, hexagonalOuterInnerThetaPrime,
    hn0, G, C, J, mu, f, FK.activeBCMean, Lindeberg.mean] using hmain

open scoped Classical in
/-- The OSSS denominator `2 (1 + max_x Σ_{k ≤ n} φ(x ↔ shell k)) / n` for the box crossing
probability. -/
noncomputable def hexagonalBoxDenom
    (n : Nat) (q beta : Real) : Real :=
  let M := (Finset.univ : Finset (HexagonalBoxVertex n)).sup'
    ⟨hexagonalBoxRoot n, Finset.mem_univ _⟩ (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalBoxConnMass n q beta x k)
  2 * (1 + M) / (n : Real)

open scoped Classical in
/-- OSSS differential inequality for the wired hexagonal box crossing probability: `c θ / Δ ≤ dθ/dβ`
for some `c > 0`, for `n ≥ 1`, `q ≥ 1`, `0 < β ≤ β₀` (Duminil-Copin–Raoufi–Tassion 2019). The
constant is chosen after `n`. -/
lemma hexagonalBox_differential_inequality
    (n : Nat) (hn : 1 ≤ n) (q beta beta0 : Real)
    (hq : 1 ≤ q) (hbeta : 0 < beta) (hbeta0 : beta ≤ beta0) :
    ∃ c : Real, 0 < c ∧
      c * (hexagonalBoxCrossMass n q beta /
        hexagonalBoxDenom n q beta) ≤
      deriv (hexagonalBoxCrossMass n q) beta := by
  let : Nonempty (hexagonalBoxGraph n).edgeSet :=
    hexagonalBoxGraph_edgeSet_nonempty n hn
  let : Nonempty (HexagonalBoxVertex n) := ⟨hexagonalBoxRoot n⟩
  let mu := FK.activeBCProb (hexagonalBoxGraph n)
    (hexagonalBoxBoundaryGraph n) (FK.betaParams (fun _ => 1) beta) q
  let M := (Finset.univ : Finset (HexagonalBoxVertex n)).sup'
    ⟨hexagonalBoxRoot n, Finset.mem_univ _⟩ (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalBoxConnMass n q beta x k)
  let D := 2 * (1 + M) / (n : Real)
  have hconn0 : ∀ x k, 0 ≤ hexagonalBoxConnMass n q beta x k := by
    intro x k
    unfold hexagonalBoxConnMass Lindeberg.mean
    exact Finset.sum_nonneg fun omega _ => mul_nonneg (by
      change 0 ≤ if ConnOpenSet (hexagonalBoxEndU n) (hexagonalBoxEndV n)
        omega x (hexagonalBoxShell n k) then (1 : Real) else 0
      split_ifs <;> norm_num)
        (FK.activeBCProb_pos (hexagonalBoxGraph n) (hexagonalBoxBoundaryGraph n)
          (FK.betaParams_pos (fun _ => by norm_num) hbeta)
          (FK.betaParams_lt_one (fun _ => 1) beta)
          (zero_lt_one.trans_le hq) omega).le
  have hM : 0 ≤ M := by
    let x : HexagonalBoxVertex n := hexagonalBoxRoot n
    have hx : x ∈ (Finset.univ : Finset (HexagonalBoxVertex n)) := Finset.mem_univ _
    have hx0 : 0 ≤ ∑ k : ↑(Finset.Icc 1 n),
        hexagonalBoxConnMass n q beta x k :=
      Finset.sum_nonneg fun k _ => hconn0 x k
    exact hx0.trans
      (Finset.le_sup' (fun y => ∑ k : ↑(Finset.Icc 1 n),
        hexagonalBoxConnMass n q beta y k) hx)
  have hnR : 0 < (n : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : ∀ e : (hexagonalBoxGraph n).edgeSet,
      (∑ k : ↑(Finset.Icc 1 n),
        (Lindeberg.mean mu (fun omega => if ConnOpenSet
          (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega
          (hexagonalBoxEndU n e) (hexagonalBoxShell n k) then 1 else 0) +
        Lindeberg.mean mu (fun omega => if ConnOpenSet
          (hexagonalBoxEndU n) (hexagonalBoxEndV n) omega
          (hexagonalBoxEndV n e) (hexagonalBoxShell n k) then 1 else 0))) ≤
        (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D := by
    intro e
    have hu := Finset.le_sup' (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalBoxConnMass n q beta x k)
      (Finset.mem_univ (hexagonalBoxEndU n e))
    have hv := Finset.le_sup' (fun x => ∑ k : ↑(Finset.Icc 1 n),
      hexagonalBoxConnMass n q beta x k)
      (Finset.mem_univ (hexagonalBoxEndV n e))
    have hcard : (Fintype.card (↑(Finset.Icc 1 n)) : Real) = n := by
      rw [Fintype.card_coe, Nat.card_Icc]
      norm_num
    rw [Finset.sum_add_distrib]
    change
      (∑ k : ↑(Finset.Icc 1 n),
          hexagonalBoxConnMass n q beta (hexagonalBoxEndU n e) k) +
        (∑ k : ↑(Finset.Icc 1 n),
          hexagonalBoxConnMass n q beta (hexagonalBoxEndV n e) k) ≤
        (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D
    calc
      _ ≤ M + M := add_le_add hu hv
      _ ≤ (Fintype.card (↑(Finset.Icc 1 n)) : Real) * D := by
        rw [hcard]
        dsimp [D]
        rw [mul_div_cancel₀ _ hnR.ne']
        linarith
  obtain ⟨c, hc, hmain⟩ := activeBC_openCross_differential_inequality
    (hexagonalBoxGraph n) (hexagonalBoxBoundaryGraph n) (fun _ => 1)
    (fun _ => by norm_num) q beta beta0 hq hbeta hbeta0
    (hexagonalBoxEndU n) (hexagonalBoxEndV n)
    (hexagonalBox_end_coherent n) (hexagonalBoxRoot n)
    (Finset.univ : Finset (hexagonalBoxGraph n).edgeSet).toList
    (by simp) (hexagonalBoxShell n) (hexagonalBoxShell n)
    (by simp) (by simp) (by
      intro k hk
      simp [hexagonalBoxShell, hexagonalBoxRoot, vertexBoundary] at hk)
    (by
      intro k m hk hkm omega h
      exact hexagonalBox_reachOpen_crosses hk hkm omega h)
    n hn D hD hsum
  refine ⟨c, hc, ?_⟩
  exact hmain

end StatMech.FK.PeriodicPlanar
