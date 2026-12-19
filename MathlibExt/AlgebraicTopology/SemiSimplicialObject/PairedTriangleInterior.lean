/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.PairedTriangleRealization
public import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.PowersetCard

/-! # Open simplices and the topology of the edge-paired surface -/

public noncomputable section

open Convexity Function

universe u

namespace PairedTriangles.Pairing

variable {T : Type u} (P : Pairing T) (r : T → Equiv.Perm (Fin 3))
local notation "Δ" k:arg => StdSimplex ℝ (Fin (k + 1))
local notation "Pieces" => Σ k : ℕ, Σ _ : P.Cell r k, Δ k

structure InteriorPoint where
  degree : ℕ
  cell : P.Cell r degree
  weight : Δ degree
  positive (i) : 0 < weight.weights i

-- Strip zero coordinates in their original order. This works even when distinct corners
-- of one original triangle represent the same quotient vertex.
private lemma positive_part {k : ℕ} (w : Δ k) :
    ∃ (n : ℕ) (e : Fin (n + 1) ↪o Fin (k + 1)) (u : Δ n),
    (∀ i, 0 < u.weights i) ∧ u.map e = w := by
  let s := w.weights.support
  let n := s.card - 1
  have hc : s.card = n + 1 := by
    have hp : 0 < s.card := Finset.card_pos.mpr w.support_weights_nonempty
    unfold n; omega
  let e := s.orderEmbOfFin hc
  have inside : w ∈ Set.range (StdSimplex.map e) := by
    apply (StdSimplex.mem_range_map_iff _ _).mpr
    intro i hi
    have h : i ∉ s := by simpa only [e, Finset.range_orderEmbOfFin, Finset.mem_coe] using hi
    exact Finsupp.notMem_support_iff.mp h
  obtain ⟨u, hu⟩ := inside
  refine ⟨n, e, u, fun i ↦ lt_of_le_of_ne (u.nonneg i) ?_, hu⟩
  have nz := Finsupp.mem_support_iff.mp (s.orderEmbOfFin_mem hc i)
  change w.weights (e i) ≠ 0 at nz
  rw [← hu, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective] at nz
  exact nz.symm

private lemma image_support {n k : ℕ} (u : Δ n) (hp : ∀ i, 0 < u.weights i)
    (e : Fin (n + 1) ↪o Fin (k + 1)) :
    (u.map e).weights.support = Finset.univ.map e.toEmbedding := by
  have eq : u.weights.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun i ↦ Finsupp.mem_support_iff.mpr (hp i).ne')
  change (Finsupp.mapDomain e.toEmbedding u.weights).support = _
  rw [Finsupp.support_mapDomain_embedding, eq]

private def Reduces (v : Pieces) (z : P.InteriorPoint r) : Prop :=
  ∃ e : Fin (z.degree + 1) ↪o Fin (v.1 + 1), P.restrict r e v.2.1 = z.cell ∧ z.weight.map e = v.2.2

private lemma reduction (v : Pieces) : ∃ z, P.Reduces r v z := by
  obtain ⟨n, e, u, pos, eq⟩ := positive_part v.2.2
  exact ⟨⟨n, P.restrict r e v.2.1, u, pos⟩, e, rfl, eq⟩

private lemma unambiguous (v : Pieces) {z z' : P.InteriorPoint r}
    (a : P.Reduces r v z) (b : P.Reduces r v z') : z = z' := by
  obtain ⟨n, c, w, pos⟩ := z; obtain ⟨m, c', w', pos'⟩ := z'
  obtain ⟨e, hc, hw⟩ := a; obtain ⟨f, hc', hw'⟩ := b
  have he : Finset.univ.map e.toEmbedding = Finset.univ.map f.toEmbedding := by
    rw [← image_support w pos e, ← image_support w' pos' f, hw, hw']
  have dims : n = m := by
    have h := congrArg Finset.card he
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Nat.add_right_cancel_iff] using h
  subst m
  have ef : e = f := Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext he)
  subst f
  have ce : c = c' := hc.symm.trans hc'
  have we : w = w' := StdSimplex.ext (Finsupp.mapDomain_injective e.injective
    (congrArg StdSimplex.weights (hw.trans hw'.symm)))
  subst c'; subst w'; rfl

private def reduced (v : Pieces) : P.InteriorPoint r := (P.reduction r v).choose

private lemma reduced_spec (v : Pieces) : P.Reduces r v (P.reduced r v) :=
  (P.reduction r v).choose_spec

private def readInterior : P.Realization r → P.InteriorPoint r := Quot.lift (P.reduced r) (by
  rintro _ _ ⟨c, e, w⟩
  let z := P.reduced r ⟨_, P.restrict r e c, w⟩
  obtain ⟨f, u, v⟩ := P.reduced_spec r ⟨_, P.restrict r e c, w⟩
  apply P.unambiguous r ⟨_, c, w.map e⟩ _ (P.reduced_spec r _)
  refine ⟨f.trans e, (P.restrict_trans r f e c).trans u, ?_⟩
  change z.weight.map (f.trans e) = w.map e
  exact (StdSimplex.map_comp z.weight f e).trans (congrArg (StdSimplex.map e) v))

private def interiorRealization : P.InteriorPoint r ≃ P.Realization r where
  toFun z := P.piece r z.cell z.weight
  invFun := P.readInterior r
  left_inv z := by
    apply P.unambiguous r ⟨_, z.cell, z.weight⟩ (P.reduced_spec r _) _
    exact ⟨.refl _, P.restrict_id r z.cell, StdSimplex.map_id z.weight⟩
  right_inv x := by
    induction x using Quot.inductionOn with | _ v =>
      let z := P.reduced r v
      obtain ⟨e, hc, hw⟩ := P.reduced_spec r v
      change P.piece r z.cell z.weight = P.piece r v.2.1 v.2.2
      exact (congrArg (fun c ↦ P.piece r c z.weight) hc.symm).trans
        ((P.piece_face r _ e z.weight).trans (congrArg (P.piece r _) hw))

/-- **Each point of the paired triangle quotient has unique open-simplex coordinates.**

Fix compatible corner ranks: each gluing carries the lower-ranked endpoint of a side to
the lower-ranked endpoint of its partner. The map `chart` sends the point with barycentric
coordinates $w$ in the simplex labelled by triangle $t$ and an increasing face $e$ of its
ranked corners to the point of triangle $t$ that puts weight $w_i$ on the corner of rank
$e(i)$. Take all simplex labels in all degrees, each with strictly positive barycentric
coordinates. Sending such a label and coordinates to its image under `chart` is a
bijection onto the original triangle quotient.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131. -/
lemma interior_bijective (h : P.Compatible r) :
    Bijective (fun z : P.InteriorPoint r ↦ P.chart r h z.cell z.weight) := by
  have eq (z : P.InteriorPoint r) : (P.realizationHomeo r h) (P.interiorRealization r z) =
      P.chart r h z.cell z.weight := P.marked_chart r h _ _
  have e : (P.realizationHomeo r h) ∘ P.interiorRealization r = _ := funext eq
  rw [← e]; exact (P.realizationHomeo r h).bijective.comp (P.interiorRealization r).bijective

lemma weak_topology (h : P.Compatible r) (A : Set P.Space) :
    IsOpen A ↔ ∀ k (c : P.Cell r k), IsOpen ((P.chart r h c) ⁻¹' A) := by
  constructor
  · intro ha k c; exact ha.preimage (P.chart r h c).continuous
  · intro ha
    apply (P.realizationHomeo r h).isQuotientMap.isOpen_preimage.mp
    apply (isQuotientMap_quot_mk (r := P.Boundary r)).isOpen_preimage.mp
    apply isOpen_sigma_iff.mpr; intro k; apply isOpen_sigma_iff.mpr; intro c
    change IsOpen ((fun w ↦ P.realizationHomeo r h (P.piece r c w)) ⁻¹' A)
    simpa only [marked_chart] using ha k c

/-- **Every finite affine edge pairing of triangles admits a delta-complex structure.**

Take finitely many closed real standard triangles, pair each side with exactly one other
side, and glue each pair by an affine map that keeps or swaps the endpoints. The corners
of each triangle can be ranked so that each gluing carries the lower-ranked endpoint of a
side to the lower-ranked endpoint of its partner. For these ranks, the map `chart` sends
the point with barycentric coordinates $w$ in the simplex labelled by triangle $t$ and an
increasing face $e$ of its ranked corners to the point of triangle $t$ that puts weight
$w_i$ on the corner of rank $e(i)$. These charts give each quotient point exactly one
representation in a simplex interior, restrict along every ordered face injection by its
barycentric map, and give the weak topology: a set is open exactly when all its
closed-simplex preimages are open.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131, with the delta-complex axioms on pp. 103–104. -/
lemma delta_complex [Finite T] : ∃ ranks : T → Equiv.Perm (Fin 3), ∃ h : P.Compatible ranks,
    Bijective (fun z : P.InteriorPoint ranks ↦ P.chart ranks h z.cell z.weight) ∧
    (∀ k l (c : P.Cell ranks l) (e : Fin (k + 1) ↪o Fin (l + 1)) (w : Δ k),
      P.chart ranks h (P.restrict ranks e c) w = P.chart ranks h c (w.map e)) ∧
    (∀ A : Set P.Space, IsOpen A ↔
      ∀ k (c : P.Cell ranks k), IsOpen ((P.chart ranks h c) ⁻¹' A)) := by
  obtain ⟨r, h⟩ := P.branching
  exact ⟨r, h, P.interior_bijective r h, fun _ _ ↦ P.chart_restrict r h, P.weak_topology r h⟩

end PairedTriangles.Pairing
