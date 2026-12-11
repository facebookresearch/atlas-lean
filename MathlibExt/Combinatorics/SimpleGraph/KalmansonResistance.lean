/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import MathlibExt.Topology.UnitSquare.CyclicOrder
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Tactic.Linarith

/-!
# Effective resistance at four terminals in circular order

Draw the topological disk as a square, with the four selected boundary vertices on its
left, bottom, right and top sides respectively. Injecting current at one vertex and withdrawing
it at another gives an uphill path to the source and a downhill path to the sink from every
vertex. Two such paths connecting alternating boundary vertices must meet. Reciprocity turns
the resulting voltage comparison into each of the two Kalmanson inequalities.
-/

@[expose] public section

open Set Matrix
open scoped unitInterval

namespace SimpleGraph

/-- A drawing of a graph in the closed unit square specifies a point for each vertex, a set for
its point or each edge, and a path in the edge set joining the images of adjacent vertices.
Sets belonging to disjoint endpoint pairs are disjoint; a vertex counts as a repeated pair.
The sets for distinct nonadjacent vertices may be taken empty. Ordinary disk embeddings give
such drawings in square coordinates; simplicity of individual edge curves is not required.
Sources: V. Gorbounov and A. Kazakov, *Electrical networks and data analysis in phylogenetics*,
§2.1 (disk embeddings); the weaker drawing conditions used here are derived here. -/
structure SquareDrawing {V : Type*} (G : SimpleGraph V) where
  /-- For each vertex, its position in the closed unit square.
  Sources: Gorbounov and Kazakov, *Electrical networks and data analysis in phylogenetics*, §2.1
  (square coordinates for the disk). -/
  point : V → I × I
  /-- For each ordered pair of vertices, a trace, used for edges and for repeated vertices.
  Sources: Gorbounov and Kazakov, *Electrical networks and data analysis in phylogenetics*, §2.1
  (edge images; the trace convention is adopted here). -/
  trace : V → V → Set (I × I)
  /-- Each vertex lies in the trace indexed by itself twice.
  Sources: derived here, as a convention for vertex traces. -/
  vertex_mem : ∀ u, point u ∈ trace u u
  /-- The images of any adjacent vertices can be joined by a path in their trace.
  Sources: Gorbounov and Kazakov, *Electrical networks and data analysis in phylogenetics*, §2.1
  (paths along embedded edges). -/
  edge : ∀ {u v}, G.Adj u v → JoinedIn (trace u v) (point u) (point v)
  /-- Traces of pairs whose four cross-pair endpoint comparisons are unequal do not meet.
  Sources: Gorbounov and Kazakov, *Electrical networks and data analysis in phylogenetics*, §2.1
  (disjointness in a disk embedding). -/
  separate : ∀ {a b c d}, a ≠ c → a ≠ d → b ≠ c → b ≠ d → Disjoint (trace a b) (trace c d)

end SimpleGraph

namespace EndpointMapMultigraph

private abbrev clip (z : ℝ) := max 0 (min 1 z)

private lemma clip_fixed {x q : ℝ} (h : clip (x + q) = x)
    (h₀ : x = 0 → 0 ≤ q) (h₁ : x = 1 → q ≤ 0) : q = 0 := by
  by_cases hlo : x + q ≤ 0
  · have hm : x + q ≤ 1 := by linarith
    have hx : x = 0 := by simpa [clip, min_eq_right hm, max_eq_left hlo] using h.symm
    linarith [h₀ hx]
  by_cases hhi : 1 ≤ x + q
  · have hx : x = 1 := by simpa [clip, min_eq_left hhi] using h.symm
    linarith [h₁ hx]
  rw [clip, min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)] at h
  linarith

/-- A left-to-right and a bottom-to-top path in the unit square intersect. -/
private lemma square_cross {a b c d : I × I} {H K : Set (I × I)}
    (h : JoinedIn H a c) (v : JoinedIn K b d)
    (ha : a.1 = 0) (hb : b.2 = 0) (hc : c.1 = 1) (hd : d.2 = 1) : (H ∩ K).Nonempty := by
  let p := h.somePath
  let t := v.somePath
  let dx (z : ℝ × ℝ) : ℝ := (t.extend z.2).1 - (p.extend z.1).1
  let dy (z : ℝ × ℝ) : ℝ := (p.extend z.1).2 - (t.extend z.2).2
  let f (z : ℝ × ℝ) : ℝ × ℝ := (clip (z.1 + dx z), clip (z.2 + dy z))
  let box := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hdx : Continuous dx := by dsimp [dx]; fun_prop
  have hdy : Continuous dy := by dsimp [dy]; fun_prop
  have hf : Continuous f := by dsimp [f, clip]; fun_prop
  have clip_mem (u : ℝ) : clip u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  obtain ⟨z, hz, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (𝕜 := ℝ) _ _).prod (convex_Icc _ _))
    (show box.Nonempty from ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
    hf.continuousOn (fun x _ => ⟨clip_mem _, clip_mem _⟩)
  have hx := clip_fixed (show clip (z.1 + dx z) = z.1 from congrArg Prod.fst he)
    (fun e => by simp [dx, e, ha, unitInterval.nonneg])
    (fun e => by simp [dx, e, hc, unitInterval.le_one])
  have hy := clip_fixed (show clip (z.2 + dy z) = z.2 from congrArg Prod.snd he)
    (fun e => by simp [dy, e, hb, unitInterval.nonneg])
    (fun e => by simp [dy, e, hd, unitInterval.le_one])
  have eq : p.extend z.1 = t.extend z.2 :=
    Prod.ext (Subtype.ext (sub_eq_zero.mp hx).symm) (Subtype.ext (sub_eq_zero.mp hy))
  refine ⟨p.extend z.1, ?_, eq ▸ ?_⟩
  · rw [Path.extend_apply p hz.1]; exact h.somePath_mem _
  · rw [Path.extend_apply t hz.2]; exact v.somePath_mem _

private def rising {V : Type*} (G : SimpleGraph V) (f : V → ℝ) (u v : V) :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ f a ≤ f b) u v

private def imageOf {V : Type*} {G : SimpleGraph V} (D : G.SquareDrawing) (S : V → Prop) :
    Set (I × I) := {z | ∃ a b, S a ∧ S b ∧ z ∈ D.trace a b}

private lemma rising_image {V : Type*} {G : SimpleGraph V} (D : G.SquareDrawing)
    {f : V → ℝ} {a b : V} (h : rising G f a b) :
    JoinedIn (imageOf D (fun v => f a ≤ f v)) (D.point a) (D.point b) := by
  have aux : f a ≤ f b ∧ JoinedIn (imageOf D (fun v => f a ≤ f v)) (D.point a) (D.point b) := by
    induction h with
    | refl => exact ⟨le_rfl, .refl ⟨a, a, le_rfl, le_rfl, D.vertex_mem a⟩⟩
    | tail _ hstep ih =>
      have hle := ih.1.trans hstep.2
      exact ⟨hle, ih.2.trans ((D.edge hstep.1).mono fun _ he => ⟨_, _, ih.1, hle, he⟩)⟩
  exact aux.2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A unit dipole is in the range of the weighted Laplacian, including in the presence of loops. -/
private lemma exists_potential (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) (s t : V) :
    ∃ f, laplacian l r w *ᵥ f = Pi.single s 1 - Pi.single t 1 := by
  let B := orientedIncidence l r
  let D : Matrix E E ℝ := diagonal fun e => Real.sqrt (w e)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun e _ => (Real.sqrt_pos.2 (hw e)).ne'
  have hDD : D * Dᵀ = diagonal w := by
    rw [show Dᵀ = D from Matrix.diagonal_transpose _, Matrix.diagonal_mul_diagonal]
    congr 1; funext e; exact Real.mul_self_sqrt (hw e).le
  have hL : laplacian l r w = (B * D) * (B * D)ᵀ := by
    rw [laplacian, ← hDD, Matrix.transpose_mul]; simp only [B, Matrix.mul_assoc]
  have hrange : LinearMap.range (laplacian l r w).mulVecLin = LinearMap.range B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [laplacian, Matrix.mul_assoc, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change (laplacian l r w).rank = B.rank
      rw [hL, Matrix.rank_self_mul_transpose, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD]
  change Pi.single s 1 - Pi.single t 1 ∈ LinearMap.range (laplacian l r w).mulVecLin
  rw [hrange]
  have hed (e : E) : Pi.single (l e) 1 - Pi.single (r e) 1 ∈ LinearMap.range B.mulVecLin := by
    refine ⟨Pi.single e 1, ?_⟩
    change B *ᵥ Pi.single e 1 = _
    rw [Matrix.mulVec_single_one]
    ext x
    simp [B, orientedIncidence_apply, Pi.single_apply, eq_comm]
  have path := ((underlyingGraph l r).reachable_iff_reflTransGen s t).mp (conn.preconnected s t)
  induction path with
  | refl => simp
  | tail _ h ih =>
    obtain ⟨_, e, he⟩ := (underlyingGraph_adj l r).mp h
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hh := (LinearMap.range B.mulVecLin).add_mem ih (hed e)
      simpa [h₁, h₂] using hh
    · have hh := (LinearMap.range B.mulVecLin).sub_mem ih (hed e)
      rw [h₁, h₂] at hh
      convert hh using 1
      abel

/-- Kirchhoff's current law forces a nondecreasing path from any vertex to the source. -/
private lemma uphill (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) {s t : V} {f : V → ℝ}
    (hf : laplacian l r w *ᵥ f = Pi.single s 1 - Pi.single t 1) (x : V) :
    rising (underlyingGraph l r) f x s := by
  classical
  let G := underlyingGraph l r
  let S := rising G f x
  let χ (u : V) : ℝ := if S u then 1 else 0
  let flux (e : E) := (χ (l e) - χ (r e)) * (w e * (f (l e) - f (r e)))
  have outward {u v} (adj : G.Adj u v) (hu : S u) (hv : ¬ S v) : f v < f u :=
    lt_of_not_ge fun h => hv (hu.tail ⟨adj, h⟩)
  have edge_flux (e : E) : 0 ≤ flux e ∧ (flux e = 0 → (S (l e) ↔ S (r e))) := by
    by_cases hl : S (l e) <;> by_cases hr : S (r e)
    · simp [flux, χ, hl, hr]
    · have hn : l e ≠ r e := fun he => hr (he ▸ hl)
      have hlt := outward (underlyingGraph_adj_of_ne l r hn) hl hr
      have hp := mul_pos (hw e) (sub_pos.mpr hlt)
      simp [flux, χ, hl, hr, hp.le, hp.ne']
    · have hn : l e ≠ r e := fun he => hl (he ▸ hr)
      have hlt := outward (underlyingGraph_adj_of_ne l r hn).symm hr hl
      have hp := mul_neg_of_pos_of_neg (hw e) (sub_neg.mpr hlt)
      simp [flux, χ, hl, hr, hp.le, hp.ne]
    · simp [flux, χ, hl, hr]
  have net : ∑ e, flux e = χ s - χ t := by
    have h : χ ⬝ᵥ (laplacian l r w *ᵥ f) = ∑ e, flux e := by
      rw [laplacian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, vecMul_orientedIncidence_apply, flux]
    rw [← h, hf, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]
  by_contra hs
  have hs' : ¬ S s := hs
  have hz : ∑ e, flux e = 0 := le_antisymm (by rw [net]; simp [χ, hs']; split_ifs <;> norm_num)
    (Finset.sum_nonneg fun e _ => (edge_flux e).1)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => (edge_flux e).1)).mp hz
  have adj_closed {u v} (ha : G.Adj u v) : S u ↔ S v := by
    obtain ⟨_, e, he⟩ := (underlyingGraph_adj l r).mp ha
    have same := (edge_flux e).2 (zero e (Finset.mem_univ e))
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact same
    · exact same.symm
  have all_reached (y : V) : S y := by
    have path := (G.reachable_iff_reflTransGen x y).mp (conn.preconnected x y)
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact (adj_closed step).mp ih
  exact hs' (all_reached s)

private lemma potential_order (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) (D : (underlyingGraph l r).SquareDrawing)
    {a b c d : V} {f : V → ℝ} (hf : laplacian l r w *ᵥ f = Pi.single a 1 - Pi.single b 1)
    (cross : ∀ {H K : Set (I × I)}, JoinedIn H (D.point a) (D.point c) →
      JoinedIn K (D.point b) (D.point d) → (H ∩ K).Nonempty) : f c ≤ f d := by
  by_contra! hlt
  have hu := rising_image D (uphill l r hw conn hf c)
  have hf' : laplacian l r w *ᵥ (-f) = Pi.single b 1 - Pi.single a 1 := by
    rw [Matrix.mulVec_neg, hf, neg_sub]
  have hv := rising_image D (uphill l r hw conn hf' d)
  obtain ⟨z, ⟨i, j, hi, hj, hz⟩, k, m, hk, hm, hz'⟩ := cross hu.symm hv.symm
  simp only [Pi.neg_apply, neg_le_neg_iff] at hk hm
  have sep {u v} (h₁ : f c ≤ f u) (h₂ : f v ≤ f d) : u ≠ v :=
    fun e => (not_le_of_gt hlt) (h₁.trans (e ▸ h₂))
  exact Set.disjoint_left.mp (D.separate (sep hi hk) (sep hi hm) (sep hj hk) (sep hj hm)) hz hz'

/-- The effective resistance from any vertex of a finite multigraph to itself is zero, for
any real edge weights. In the variational definition there is no voltage that is both zero and
one at the same vertex; the infimum of the empty set in `ℝ` and the reciprocal of zero are zero.
Sources: Gorbounov and Kazakov, *Electrical networks and data analysis in phylogenetics*, §3.1
(diagonal convention); the identity for arbitrary real weights is derived here. -/
@[simp] theorem effectiveResistance_self (l r : E → V) (w : E → ℝ) (a : V) :
    effectiveResistance l r w a a = 0 := by
  have h : {q | ∃ f : V → ℝ, f a = 0 ∧ f a = 1 ∧ q = f ⬝ᵥ (laplacian l r w *ᵥ f)} = ∅ := by
    ext q; simp; grind
  rw [effectiveResistance, effectiveConductance, h, Real.sInf_empty, _root_.inv_zero]

/-- Grounded unit-current potentials give a symmetric kernel and its associated distances. -/
private lemma resistance_kernel (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) (o : V) :
    ∃ g : V → V → ℝ, (∀ u v, g u v = g v u) ∧
      (∀ u v, laplacian l r w *ᵥ (g u - g v) = Pi.single u 1 - Pi.single v 1) ∧
      ∀ u v, effectiveResistance l r w u v = g u u + g v v - 2 * g u v := by
  choose p hp using fun u => exists_potential l r hw conn u o
  let g (u : V) := p u - p u o • (1 : V → ℝ)
  have hg (u : V) : laplacian l r w *ᵥ g u = Pi.single u 1 - Pi.single o 1 := by
    simp only [g, Matrix.mulVec_sub, Matrix.mulVec_smul, laplacian_mulVec_one, smul_zero,
      sub_zero, hp]
  have symm (u v : V) : g u v = g v u := by
    have eq : g u ⬝ᵥ (laplacian l r w *ᵥ g v) = g v ⬝ᵥ (laplacian l r w *ᵥ g u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, laplacian_transpose, dotProduct_comm]
    simpa [hg, dotProduct_sub, dotProduct_single, g] using eq
  have sub (u v : V) : laplacian l r w *ᵥ (g u - g v) = Pi.single u 1 - Pi.single v 1 := by
    rw [Matrix.mulVec_sub, hg, hg]; abel
  refine ⟨g, symm, sub, fun u v => ?_⟩
  by_cases e : u = v
  · subst v; rw [effectiveResistance_self]; ring
  · rw [(effectiveResistance_eq_sub_of_laplacian_mulVec l r (fun e => (hw e).le) e (sub u v)).1,
      Pi.sub_apply, Pi.sub_apply, symm v u]; ring

/-- **Effective resistance metric.**
The vertex and edge sets of the multigraph are finite.
The underlying graph is connected.
Every edge has strictly positive conductance.
Then `dist u v` is the effective resistance from `u` to `v`. No planarity assumption is needed.
Sources: V. Gorbounov and A. Kazakov, *Electrical networks and data analysis in phylogenetics*,
Data Analytics and Topology 1 (2025), 33–45, Theorem 3.6,
<https://doi.org/10.4310/daat.250513011206>. -/
@[instance_reducible]
noncomputable def effectiveResistanceMetricSpace (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) : MetricSpace V where
  dist := effectiveResistance l r w
  dist_self := effectiveResistance_self l r w
  dist_comm x y := by
    obtain ⟨g, sym, -, R⟩ := resistance_kernel l r hw conn x
    rw [R, R, sym x y, add_comm (g x x)]
  dist_triangle x y z := by
    obtain ⟨g, sym, sub, R⟩ := resistance_kernel l r hw conn x
    have path := uphill l r hw conn (sub y x) z
    have mono {u v : V} {f : V → ℝ} (p : rising (underlyingGraph l r) f u v) : f u ≤ f v := by
      induction p with
      | refl => exact le_rfl
      | tail _ step ih => exact ih.trans step.2
    have h := mono path
    simp only [Pi.sub_apply] at h
    simp only [R]
    linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hn
    obtain ⟨f, hf⟩ := exists_potential l r hw conn x y
    obtain ⟨hr, hpos⟩ := effectiveResistance_eq_sub_of_laplacian_mulVec l r (fun e => (hw e).le)
      hn hf
    exact hpos.ne' (hr.symm.trans h)

/-- **Kalmanson inequality for resistance distance.**
The vertex and edge sets of the electrical multigraph are finite.
The underlying graph is connected.
Every edge has strictly positive conductance.
A square drawing assigns a point to every vertex and joins adjacent vertices within their edge
traces; traces of disjoint endpoint pairs do not meet. This includes disk embeddings in square
coordinates.
The four designated terminals lie on the left, bottom, right and top sides, respectively.
Then the sum of the two crossing effective resistances is at least either noncrossing sum.
The statement also allows consecutive terminals to coincide at a corner.
Sources: V. Gorbounov and A. Kazakov, *Electrical networks and data analysis in phylogenetics*,
Data Analytics and Topology 1 (2025), 33–45, Theorem 3.9 and Remark 3.10,
<https://doi.org/10.4310/daat.250513011206>. -/
theorem effectiveResistance_kalmanson (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) (D : (underlyingGraph l r).SquareDrawing)
    {a b c d : V} (ha : (D.point a).1 = 0) (hb : (D.point b).2 = 0)
    (hc : (D.point c).1 = 1) (hd : (D.point d).2 = 1) :
    let R := effectiveResistance l r w
    max (R a b + R c d) (R a d + R b c) ≤ R a c + R b d := by
  dsimp only
  obtain ⟨g, sym, sub, R⟩ := resistance_kernel l r hw conn a
  have cross := fun {H K : Set (I × I)} (h : JoinedIn H (D.point a) (D.point c))
    (v : JoinedIn K (D.point b) (D.point d)) => square_cross h v ha hb hc hd
  have first := potential_order l r hw conn D (sub a d) (fun h v => cross h v.symm)
  have second := potential_order l r hw conn D (sub a b) (fun h v => cross h v)
  simp only [Pi.sub_apply] at first second
  rw [max_le_iff]; simp only [R]
  constructor <;> linarith [sym d b, sym d c, sym b d, sym b c]

/-- **Effective resistance satisfies the Kalmanson inequality in boundary order.**
The vertex and edge sets of the electrical multigraph are finite.
The underlying graph is connected.
Every edge has strictly positive conductance.
The graph is drawn in the closed square, with disjoint traces for disjoint endpoint pairs.
The four terminals are in strict cyclic order on its perimeter; they need not occupy distinct
sides. Then the crossing sum of effective resistances dominates both noncrossing sums.
Sources: V. Gorbounov and A. Kazakov, *Electrical networks and data analysis in phylogenetics*,
Data Analytics and Topology 1 (2025), 33–45, Theorem 3.9 and Remark 3.10,
<https://doi.org/10.4310/daat.250513011206>. -/
theorem effectiveResistance_kalmanson_cyclic (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (conn : (underlyingGraph l r).Connected) (D : (underlyingGraph l r).SquareDrawing)
    {a b c d : V} (h : UnitSquare.BoundaryCyclic (D.point a) (D.point b) (D.point c) (D.point d)) :
    let R := effectiveResistance l r w
    max (R a b + R c d) (R a d + R b c) ≤ R a c + R b d := by
  obtain ⟨g, -, ha, hb, hc, hd⟩ := h.exists_homeomorph_sides
  let D' : (underlyingGraph l r).SquareDrawing :=
    { point := g ∘ D.point
      trace := fun u v => g '' D.trace u v
      vertex_mem := fun u => Set.mem_image_of_mem _ (D.vertex_mem u)
      edge := fun adj => (D.edge adj).map g.continuous.continuousOn
      separate := fun h₁ h₂ h₃ h₄ => Set.disjoint_image_of_injective g.injective
        (D.separate h₁ h₂ h₃ h₄) }
  exact effectiveResistance_kalmanson l r hw conn D' ha hb hc hd

end EndpointMapMultigraph
