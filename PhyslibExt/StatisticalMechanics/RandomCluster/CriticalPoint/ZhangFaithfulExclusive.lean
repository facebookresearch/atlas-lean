/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangHarris
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanExteriorClosure

/-!
# Exclusivity of matched crossings and Kesten's theorem

The horizontal crossing of the matched rectangle and the face-dual vertical crossing cannot both
occur; with Zhang's argument this proves `θ(1/2) = 0` and `p_c = 1/2` for Bernoulli bond
percolation on the square lattice `ℤ²`.

## i. Overview

Primal and face-dual walks are embedded in the doubled lattice (`zfe_primalSubdiv`,
`zfe_faceSubdiv`); a primal crossing and a dual crossing would meet at a shared edge that is both
open and closed. This proves `zfe_faithfulMatchedExclusive` for every `N`. Combined with
`ZhangHarris`, it gives `θ(1/2) = 0` and `p_c = 1/2` for Bernoulli bond percolation on the square
lattice `ℤ²`, with no further hypotheses. The headlines `theta_two_half_eq_zero` and
`pc_two_eq_half` state them for `StatMech.Percolation.theta` and `StatMech.Percolation.pc`.

## ii. Key results

- `zfe_faithfulMatchedExclusive`: primal horizontal and face-dual vertical crossings are disjoint.
- `theta_two_half_eq_zero`: no infinite cluster at `p = 1/2` for Bernoulli bond percolation on
  `ℤ²`, `θ_2(1/2) = 0` (Harris 1960).
- `pc_two_eq_half`: Kesten's theorem `p_c(2) = 1/2` for Bernoulli bond percolation on `ℤ²`
  (Kesten 1980).

## iii. Table of contents

- A. Doubled-lattice embeddings
- B. Exclusivity
- C. Kesten's theorem

## iv. References

* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS (version of
  7 October 2018), Corollary 4.2 and Theorem 4.3.
* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), 13–20.
* H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm.
  Math. Phys. 74 (1980).
* Y. Zhang's argument, as presented in G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section
  11.3; and H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes (2018).
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace StatMech.TwoDim

open StatMech.Lattice StatMech.Universality StatMech.Percolation
open StatMech.RSW.Box

/-! ## A. Doubled-lattice embeddings -/

/-- The embedding of a primal site into the doubled lattice: `p ↦ 2p`. -/
def zfe_primalEmb (p : Site 2) : Site 2 := ![2 * p 0, 2 * p 1]

/-- The doubled-lattice midpoint `p + q` of a primal edge `{p, q}`. -/
def zfe_primalMid (p q : Site 2) : Site 2 := ![p 0 + q 0, p 1 + q 1]

/-- The embedding of a face into the doubled lattice: `f ↦ 2f + (1, 1)`. -/
def zfe_faceEmb (f : Site 2) : Site 2 := ![2 * f 0 + 1, 2 * f 1 + 1]

/-- The doubled-lattice midpoint of a dual edge `{f, g}`. -/
def zfe_faceMid (f g : Site 2) : Site 2 :=
  ![f 0 + g 0 + 1, f 1 + g 1 + 1]

lemma zfe_primalEmb_mid_adj {p q : Site 2}
    (h : (hypercubicLattice 2).Adj p q) :
    (hypercubicLattice 2).Adj (zfe_primalEmb p) (zfe_primalMid p q) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h ⊢
  simp only [zfe_primalEmb, zfe_primalMid, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

lemma zfe_primalMid_emb_adj {p q : Site 2}
    (h : (hypercubicLattice 2).Adj p q) :
    (hypercubicLattice 2).Adj (zfe_primalMid p q) (zfe_primalEmb q) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h ⊢
  simp only [zfe_primalEmb, zfe_primalMid, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

lemma zfe_faceEmb_mid_adj {f g : Site 2}
    (h : (hypercubicLattice 2).Adj f g) :
    (hypercubicLattice 2).Adj (zfe_faceEmb f) (zfe_faceMid f g) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h ⊢
  simp only [zfe_faceEmb, zfe_faceMid, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

lemma zfe_faceMid_emb_adj {f g : Site 2}
    (h : (hypercubicLattice 2).Adj f g) :
    (hypercubicLattice 2).Adj (zfe_faceMid f g) (zfe_faceEmb g) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h ⊢
  simp only [zfe_faceEmb, zfe_faceMid, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- The subdivision of a walk of `ℤ²` from `p` to `q`: the walk from `2p` to `2q` in the doubled
  lattice that replaces each step `u → v` by the two steps `2u → u + v → 2v`. -/
def zfe_primalSubdiv {p q : Site 2} :
    (hypercubicLattice 2).Walk p q →
      (hypercubicLattice 2).Walk (zfe_primalEmb p) (zfe_primalEmb q)
  | .nil => .nil
  | .cons h w => .cons (zfe_primalEmb_mid_adj h)
      (.cons (zfe_primalMid_emb_adj h) (zfe_primalSubdiv w))

/-- The subdivision of a face walk from `f` to `g` (a walk of `ℤ²` between lower left corners):
  the walk from `zfe_faceEmb f` to `zfe_faceEmb g` in the doubled lattice that replaces each step
  `u → v` by the two steps `zfe_faceEmb u → zfe_faceMid u v → zfe_faceEmb v`. -/
def zfe_faceSubdiv {f g : Site 2} :
    (hypercubicLattice 2).Walk f g →
      (hypercubicLattice 2).Walk (zfe_faceEmb f) (zfe_faceEmb g)
  | .nil => .nil
  | .cons h w => .cons (zfe_faceEmb_mid_adj h)
      (.cons (zfe_faceMid_emb_adj h) (zfe_faceSubdiv w))

lemma zfe_primalSubdiv_support_cases {p q z : Site 2}
    (w : (hypercubicLattice 2).Walk p q)
    (hz : z ∈ (zfe_primalSubdiv w).support) :
    (∃ u ∈ w.support, z = zfe_primalEmb u) ∨
      ∃ u v, s(u, v) ∈ w.edges ∧ z = zfe_primalMid u v := by
  induction w with
  | nil =>
      simp only [zfe_primalSubdiv, Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨_, by simp, hz⟩
  | @cons u v t huv w ih =>
      simp only [zfe_primalSubdiv, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl ⟨u, by simp, rfl⟩
      · rcases hz with rfl | hz
        · exact Or.inr ⟨u, v, by simp, rfl⟩
        · rcases ih hz with h | h
          · obtain ⟨a, ha, rfl⟩ := h
            exact Or.inl ⟨a, by simp [ha], rfl⟩
          · obtain ⟨a, b, hab, rfl⟩ := h
            exact Or.inr ⟨a, b, by simp [hab], rfl⟩

lemma zfe_faceSubdiv_support_cases {f g z : Site 2}
    (w : (hypercubicLattice 2).Walk f g)
    (hz : z ∈ (zfe_faceSubdiv w).support) :
    (∃ u ∈ w.support, z = zfe_faceEmb u) ∨
      ∃ u v, s(u, v) ∈ w.edges ∧ z = zfe_faceMid u v := by
  induction w with
  | nil =>
      simp only [zfe_faceSubdiv, Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨_, by simp, hz⟩
  | @cons u v t huv w ih =>
      simp only [zfe_faceSubdiv, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl ⟨u, by simp, rfl⟩
      · rcases hz with rfl | hz
        · exact Or.inr ⟨u, v, by simp, rfl⟩
        · rcases ih hz with h | h
          · obtain ⟨a, ha, rfl⟩ := h
            exact Or.inl ⟨a, by simp [ha], rfl⟩
          · obtain ⟨a, b, hab, rfl⟩ := h
            exact Or.inr ⟨a, b, by simp [hab], rfl⟩

lemma zfe_primalEmb_ne_faceEmb (p f : Site 2) :
    zfe_primalEmb p ≠ zfe_faceEmb f := by
  intro h
  have h0 := congrFun h 0
  simp only [zfe_primalEmb, zfe_faceEmb, Matrix.cons_val_zero] at h0
  omega

lemma zfe_primalEmb_ne_faceMid {p f g : Site 2}
    (hfg : (hypercubicLattice 2).Adj f g) :
    zfe_primalEmb p ≠ zfe_faceMid f g := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases face_adj_dir hfg with hg | hg | hg | hg <;> subst g <;>
    simp only [zfe_primalEmb, zfe_faceMid, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 <;> omega

lemma zfe_primalMid_ne_faceEmb {p q f : Site 2}
    (hpq : (hypercubicLattice 2).Adj p q) :
    zfe_primalMid p q ≠ zfe_faceEmb f := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases face_adj_dir hpq with hq | hq | hq | hq <;> subst q <;>
    simp only [zfe_primalMid, zfe_faceEmb, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 <;> omega

/-! ## B. Exclusivity -/

lemma zfe_midpoint_sharedPrimalEdge {p q f g : Site 2}
    (hpq : (hypercubicLattice 2).Adj p q)
    (hfg : (hypercubicLattice 2).Adj f g)
    (hmid : zfe_primalMid p q = zfe_faceMid f g) :
    s(p, q) = sharedPrimalEdge f g := by
  have hp : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
  have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  rcases face_adj_dir hpq with hq | hq | hq | hq <;>
  rcases face_adj_dir hfg with hg | hg | hg | hg <;>
    (rw [hp, hq] at hmid ⊢; rw [hf, hg] at hmid ⊢;
     simp only [zfe_primalMid, zfe_faceMid, sharedPrimalEdge_right',
       sharedPrimalEdge_left', sharedPrimalEdge_top', sharedPrimalEdge_bottom',
       Sym2.eq_iff, site2_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hmid ⊢;
     omega)

lemma zfe_subdiv_meeting_edge {a b c d z : Site 2}
    (H : (hypercubicLattice 2).Walk a b)
    (V : (hypercubicLattice 2).Walk c d)
    (hzH : z ∈ (zfe_primalSubdiv H).support)
    (hzV : z ∈ (zfe_faceSubdiv V).support) :
    ∃ p q f g,
      s(p, q) ∈ H.edges ∧ s(f, g) ∈ V.edges ∧
        s(p, q) = sharedPrimalEdge f g := by
  rcases zfe_primalSubdiv_support_cases H hzH with hPE | hPM
  · obtain ⟨p, _hp, hzp⟩ := hPE
    rcases zfe_faceSubdiv_support_cases V hzV with hFE | hFM
    · obtain ⟨f, _hf, hzf⟩ := hFE
      exact absurd (hzp.symm.trans hzf) (zfe_primalEmb_ne_faceEmb p f)
    · obtain ⟨f, g, hfgE, hzf⟩ := hFM
      have hfg := V.adj_of_mem_edges hfgE
      exact absurd (hzp.symm.trans hzf) (zfe_primalEmb_ne_faceMid hfg)
  · obtain ⟨p, q, hpqE, hzp⟩ := hPM
    rcases zfe_faceSubdiv_support_cases V hzV with hFE | hFM
    · obtain ⟨f, _hf, hzf⟩ := hFE
      have hpq := H.adj_of_mem_edges hpqE
      exact absurd (hzp.symm.trans hzf) (zfe_primalMid_ne_faceEmb hpq)
    · obtain ⟨f, g, hfgE, hzf⟩ := hFM
      refine ⟨p, q, f, g, hpqE, hfgE, ?_⟩
      exact zfe_midpoint_sharedPrimalEdge
        (H.adj_of_mem_edges hpqE) (V.adj_of_mem_edges hfgE)
        (hzp.symm.trans hzf)

lemma zfe_liftWalk_edge_open
    (omega : ConfigSpace (Sym2 (Site 2))) (R : Set (Site 2))
    {x y : R} (w : (openSubgraphInduce 2 omega R).Walk x y)
    {e : Sym2 (Site 2)} (he : e ∈ (liftWalk omega R w).edges) :
    omega e = true := by
  have heMap : e ∈ w.edges.map (Sym2.map (projHom omega R)) := by
    change e ∈ (w.map (projHom omega R)).edges at he
    rw [Walk.edges_map (projHom omega R) w] at he
    exact he
  obtain ⟨e', he', hmap⟩ := List.mem_map.mp heMap
  induction e' using Sym2.inductionOn with
  | _ u v =>
      have huv := w.adj_of_mem_edges he'
      rw [openSubgraphInduce_adj, openSubgraph_adj] at huv
      simp only [projHom, Sym2.map_mk] at hmap
      rw [← hmap]
      exact huv.2

lemma zfe_faithfulMatchedExclusive (N : ℕ) :
    zfk_FaithfulMatchedExclusive N := by
  rw [zfk_FaithfulMatchedExclusive, Set.disjoint_left]
  intro omega hH hV
  change StatMech.RSW.Box.HorizontalCrossing omega
    (-(N : ℤ)) ((N : ℤ) + 1) (-(N : ℤ)) (N : ℤ) at hH
  change StatMech.RSW.Box.VerticalCrossing (fci_faceDualConfig omega)
    (-(N : ℤ)) (N : ℤ) (-(N : ℤ) - 1) (N : ℤ) at hV
  obtain ⟨xH, yH, hxyH⟩ := hH
  obtain ⟨xV, yV, hxyV⟩ := hV
  obtain ⟨wH⟩ := hxyH
  obtain ⟨wV⟩ := hxyV
  let RH := rect (-(N : ℤ)) ((N : ℤ) + 1) (-(N : ℤ)) (N : ℤ)
  let RV := rect (-(N : ℤ)) (N : ℤ) (-(N : ℤ) - 1) (N : ℤ)
  let H := liftWalk omega RH wH
  let V := liftWalk (fci_faceDualConfig omega) RV wV
  let Hd := zfe_primalSubdiv H
  let Vd := zfe_faceSubdiv V
  let alpha : ℤ := -2 * (N : ℤ)
  let beta : ℤ := 2 * (N : ℤ) + 2
  let c : ℤ := -2 * (N : ℤ) - 1
  let d : ℤ := 2 * (N : ℤ) + 1
  have hHsupport : ∀ z ∈ H.support, z ∈ RH := by
    intro z hz
    obtain ⟨z', _hz', rfl⟩ := liftWalk_support_mem omega RH wH hz
    exact z'.2
  have hVsupport : ∀ z ∈ V.support, z ∈ RV := by
    intro z hz
    obtain ⟨z', _hz', rfl⟩ :=
      liftWalk_support_mem (fci_faceDualConfig omega) RV wV hz
    exact z'.2
  have hHdbox : ∀ z ∈ Hd.support, z ∈ rect alpha beta c d := by
    intro z hz
    rcases zfe_primalSubdiv_support_cases H hz with he | hm
    · obtain ⟨p, hp, rfl⟩ := he
      have hpR := hHsupport p hp
      simp only [RH, mem_rect] at hpR
      simp only [alpha, beta, c, d, zfe_primalEmb, mem_rect,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · obtain ⟨p, q, hpq, rfl⟩ := hm
      have hpR := hHsupport p (H.fst_mem_support_of_mem_edges hpq)
      have hqR := hHsupport q (H.snd_mem_support_of_mem_edges hpq)
      simp only [RH, mem_rect] at hpR hqR
      simp only [alpha, beta, c, d, zfe_primalMid, mem_rect,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  have hVdbox : ∀ z ∈ Vd.support, z ∈ rect alpha beta c d := by
    intro z hz
    rcases zfe_faceSubdiv_support_cases V hz with he | hm
    · obtain ⟨f, hf, rfl⟩ := he
      have hfR := hVsupport f hf
      simp only [RV, mem_rect] at hfR
      simp only [alpha, beta, c, d, zfe_faceEmb, mem_rect,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · obtain ⟨f, g, hfg, rfl⟩ := hm
      have hfR := hVsupport f (V.fst_mem_support_of_mem_edges hfg)
      have hgR := hVsupport g (V.snd_mem_support_of_mem_edges hfg)
      simp only [RV, mem_rect] at hfR hgR
      simp only [alpha, beta, c, d, zfe_faceMid, mem_rect,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  let a0 : ℤ := 2 * (xV : Site 2) 0 + 1
  let b0 : ℤ := 2 * (yV : Site 2) 0 + 1
  have hVstart : zfe_faceEmb (xV : Site 2) = ![a0, c] := by
    have hxrow : (xV : Site 2) 1 = -(N : ℤ) - 1 := xV.2.2
    ext i
    fin_cases i
    · simp [zfe_faceEmb, a0]
    · simp [zfe_faceEmb, c, hxrow]
      omega
  have hVend : zfe_faceEmb (yV : Site 2) = ![b0, d] := by
    have hyrow : (yV : Site 2) 1 = (N : ℤ) := yV.2.2
    ext i
    fin_cases i <;> simp [zfe_faceEmb, b0, d, hyrow]
  let Vdc : (hypercubicLattice 2).Walk ![a0, c] ![b0, d] :=
    Vd.copy hVstart hVend
  have hVdcbox : ∀ z ∈ Vdc.support, z ∈ rect alpha beta c d := by
    intro z hz
    apply hVdbox z
    simpa [Vdc] using hz
  have ha0 : alpha ≤ a0 ∧ a0 ≤ beta := by
    have hx := (StatMech.RSW.Box.bottomSide_subset xV.2)
    simp only [mem_rect] at hx
    simp only [alpha, beta, a0]
    omega
  have hb0 : alpha ≤ b0 ∧ b0 ≤ beta := by
    have hy := (StatMech.RSW.Box.topSide_subset yV.2)
    simp only [mem_rect] at hy
    simp only [alpha, beta, b0]
    omega
  have hsep : ArcSeparatingSet {z | z ∈ Vdc.support} alpha beta c d :=
    jec_arcSeparatingSet alpha beta c d a0 b0 (by
      simp only [alpha, beta]; omega) (by simp only [c, d]; omega)
      ha0.1 ha0.2 hb0.1 hb0.2 Vdc hVdcbox _ (by intro p hp; exact hp)
  have hxHbox : zfe_primalEmb (xH : Site 2) ∈ rect alpha beta c d :=
    hHdbox _ Hd.start_mem_support
  have hyHbox : zfe_primalEmb (yH : Site 2) ∈ rect alpha beta c d :=
    hHdbox _ Hd.end_mem_support
  have hxH0 : zfe_primalEmb (xH : Site 2) 0 = alpha := by
    simp only [zfe_primalEmb, Matrix.cons_val_zero, alpha]
    have hx := xH.2.2
    omega
  have hyH0 : zfe_primalEmb (yH : Site 2) 0 = beta := by
    simp only [zfe_primalEmb, Matrix.cons_val_zero, beta]
    have hy := yH.2.2
    omega
  obtain ⟨z, hzH, hzV⟩ :=
    tpc_two_paths_cross_of_sep hsep hxHbox hyHbox hxH0 hyH0 Hd hHdbox
  have hzV' : z ∈ Vd.support := by simpa [Vdc] using hzV
  obtain ⟨p, q, f, g, hpq, hfg, hedge⟩ :=
    zfe_subdiv_meeting_edge H V hzH hzV'
  have hopen : omega s(p, q) = true :=
    zfe_liftWalk_edge_open omega RH wH hpq
  have hdual : fci_faceDualConfig omega s(f, g) = true :=
    zfe_liftWalk_edge_open (fci_faceDualConfig omega) RV wV hfg
  have hclosed : omega (sharedPrimalEdge f g) = false := by
    have hadj := V.adj_of_mem_edges hfg
    rw [fci_faceDualConfig, fci_faceEdgeEquiv_mk_of_adj hadj] at hdual
    simpa using hdual
  rw [hedge] at hopen
  simp_all

/-! ## C. Kesten's theorem -/

/-- No percolation at `p = 1/2` for Bernoulli bond percolation on the square lattice `ℤ²`: under the
product measure with edge density `1/2`, the open cluster of the origin is infinite with
probability `0` (unconditional). -/
private theorem zfe_percolationProbability_zero :
    percolationProbability 2 (2⁻¹ : NNReal)
      StatMech.Universality.half_le_one = 0 :=
  zih_percolationProbability_zero_of_faithful_exclusive
    zfe_faithfulMatchedExclusive

/-- Kesten's theorem: the critical probability `p_c = sup {p ∈ [0, 1] : θ(p) = 0}` of Bernoulli
bond percolation on the square lattice `ℤ²` is `1/2` (unconditional). -/
private theorem zfe_criticalProbability_eq_half :
    criticalProbability 2 = (1 : ℝ) / 2 := by
  apply zih_criticalProbability_eq_half_of_faithful_exclusive
    zfe_faithfulMatchedExclusive
  · intro a b _ha _hb
    exact StatMech.RSW.Box.measurableSet_horizontalCrossingEvent 0 a 0 b
  · intro n _hn
    exact StatMech.RSW.Box.measurableSet_verticalCrossingEvent 0 (n - 1) (-1) n
  · intro n _hn
    exact StatMech.RSW.Box.measurableSet_horizontalCrossingEvent (-1) n 0 (n - 1)

/-- **No infinite cluster at `p = 1/2` on `ℤ²`** (Harris 1960): for Bernoulli bond percolation on
the square lattice, `θ_2(1/2) = ℙ_{1/2}(0 is in an infinite cluster) = 0`. In particular
`p_c(2) ≥ 1/2`. Source: H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes
(2018), Corollary 4.2, proved there from the self-duality identity `ℙ_{1/2}(H_n) = 1/2` (4.1) and
Proposition 4.1, which uses the uniqueness of the infinite cluster; T. E. Harris, Proc. Cambridge
Philos. Soc. 56 (1960). -/
theorem theta_two_half_eq_zero :
    StatMech.Percolation.theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0 := by
  have key : ∀ (p : ℝ≥0) (hp : p ≤ 1), p = 2⁻¹ → StatMech.Percolation.theta 2 p hp = 0 := by
    rintro p _hp rfl
    have h := zfe_percolationProbability_zero
    rw [StatMech.Universality.percolationProbability,
      StatMech.Universality.percolationEvent_eq] at h
    rw [StatMech.Percolation.theta, Measure.real, h, ENNReal.toReal_zero]
  exact key _ _ (one_div (2 : ℝ≥0))

/-- **Kesten's theorem** (Kesten 1980): the critical probability of Bernoulli bond percolation on
the square lattice `ℤ²` equals `1/2`. Together with `theta_two_half_eq_zero` it gives the second
assertion of the source theorem, that there is no infinite cluster at `p_c`. Source:
H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes (2018), Theorem 4.3,
proved there from Corollary 4.2 and exponential decay below `p_c` (Theorem 3.3); H. Kesten,
Comm. Math. Phys. 74 (1980). -/
theorem pc_two_eq_half :
    StatMech.Percolation.pc 2 = 1 / 2 := by
  have h : ((StatMech.Percolation.pc 2 : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [← StatMech.Universality.criticalProbability_eq_pc]
    exact zfe_criticalProbability_eq_half
  apply NNReal.coe_injective
  rw [h, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

end StatMech.TwoDim
