/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
public import MathlibExt.Combinatorics.SimpleGraph.WeightedVertexCover
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted vertex cover: half-integrality and persistence

Use the existing bounded fractional-cover relaxation on the family of two-element edges.
Pair a uniform threshold with its reflection to obtain a feasible half-integral vector with
the original objective in expectation. A perturbation of an optimum then proves persistence.
-/

namespace SimpleGraph

open Finset MeasureTheory
open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev edges := G.edgeFinset.image Sym2.toFinset

/-- **Graph edge inequalities for the bounded fractional cover.** For the two-element
edge family of a finite simple graph, feasibility in the hypergraph vertex-cover relaxation
means precisely that every coordinate lies in the unit interval and adjacent vertices have
coordinate sum at least one.

Source: Bar-Yehuda, Hermelin and Rawitz, *An Extension of the Nemhauser & Trotter Theorem to
Generalized Vertex Cover with Applications*, [§1, LP discussion, pp. 1–2](https://www.eng.biu.ac.il/~rawitzd/Papers/nt.01.pdf#page=2),
for the graph relaxation. The equivalence with the finite edge-family representation
is proved here. -/
public theorem fractionalCover_edgeFinset_iff {x : V → ℝ} :
    IsFractionalCover (G.edgeFinset.image Sym2.toFinset) x ↔
    (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → 1 ≤ x u + x v := by
  constructor
  · rintro ⟨box, h⟩; refine ⟨box, fun u v adj => ?_⟩
    have mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr adj
    simpa [Sym2.toFinset_mk_eq, adj.ne] using h _ (mem_image_of_mem Sym2.toFinset mem)
  · rintro ⟨box, h⟩; refine ⟨box, fun e he => ?_⟩
    obtain ⟨⟨u, v⟩, hit, rfl⟩ := mem_image.mp he
    have adj : G.Adj u v := G.mem_edgeFinset.mp hit
    simpa [Sym2.toFinset_mk_eq, adj.ne] using h u v adj

private noncomputable abbrev half (z : Fin 3) : ℝ := (z.val : ℝ) / 2
private abbrev unitI := Set.Icc (0 : ℝ) 1
private noncomputable def code (t z : ℝ) : Fin 3 :=
  ⟨(if t ≤ z then 1 else 0) + (if 1 - z ≤ t then 1 else 0), by split_ifs <;> decide⟩

private lemma rounded_feasible {x : V → ℝ} (hx : IsFractionalCover (edges G) x) (t : ℝ) :
    IsFractionalCover (edges G) (fun v => half (code t (x v))) := by
  apply (fractionalCover_edgeFinset_iff G).mpr
  constructor
  · intro v; simp only [code, half, Nat.cast_add]; split_ifs <;> norm_num
  · intro u v adj; have h := ((fractionalCover_edgeFinset_iff G).mp hx).2 u v adj
    simp only [half, code, Nat.cast_add]; split_ifs <;> norm_num <;> linarith

private lemma threshold_average {z : ℝ} (hz : z ∈ unitI) :
    IntegrableOn (fun t => half (code t z)) unitI ∧ (∫ t in unitI, half (code t z)) = z := by
  let A := Set.Icc 0 z; let B := Set.Icc (1 - z) 1
  have hA : A ⊆ unitI := fun _ h => ⟨h.1, h.2.trans hz.2⟩
  have hB : B ⊆ unitI := fun _ h => ⟨(sub_nonneg.mpr hz.2).trans h.1, h.2⟩
  let f (t : ℝ) := (A.indicator (fun _ => (1 : ℝ)) t + B.indicator (fun _ => (1 : ℝ)) t) / 2
  have eq : Set.EqOn (fun t => half (code t z)) f unitI := by
    intro t ht; simp only [half, code, f, A, B, Set.indicator_apply, Set.mem_Icc, ht.1, ht.2,
      true_and, and_true, Nat.cast_add]; split_ifs <;> norm_num
  have one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) unitI := integrableOn_const measure_Icc_lt_top.ne
  have ia := one.indicator (t := A) measurableSet_Icc
  have ib := one.indicator (t := B) measurableSet_Icc
  have fint : IntegrableOn f unitI := (ia.add ib).div_const 2
  have ae := ae_restrict_mem (μ := volume) (s := unitI) measurableSet_Icc
  have same : (fun t => half (code t z)) =ᵐ[volume.restrict unitI] f := ae.mono (fun t ht => eq ht)
  refine ⟨fint.congr_fun_ae same.symm, (integral_congr_ae same).trans ?_⟩
  dsimp only [f]; rw [integral_div, integral_add ia ib, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hA, Set.inter_eq_right.mpr hB,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le hz.1,
    Real.volume_real_Icc_of_le (by linarith [hz.1] : 1 - z ≤ 1)]; simp [smul_eq_mul]

/-- **Half-integrality of the weighted vertex-cover relaxation.** A finite simple graph
with real vertex costs has an optimal bounded fractional cover whose coordinates are all
zero, one half, or one. This asserts existence of such an optimum, not half-integrality
of every optimal solution.

Sources:
- G. L. Nemhauser and L. E. Trotter, Jr., *Properties of vertex packing and independence
  system polyhedra*, [abstract, p. 48](https://doi.org/10.1007/BF01580222), for the
  extreme-point characterization of the fractional packing polyhedron.
- The same authors, *Vertex packings: Structural properties and algorithms*,
  [abstract, p. 232](https://doi.org/10.1007/BF01580444), explicitly recall half-integrality
  of basic feasible packing solutions. The bounded complementary cover statement, including
  signed real costs, is derived here. -/
public theorem exists_halfIntegral_optimal_vertexCover (w : V → ℝ) : ∃ x : V → ℝ,
    IsOptimalFractionalCover (G.edgeFinset.image Sym2.toFinset) w x ∧
      ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 := by
  classical
  let costs (f : V → Fin 3) := dotProduct w (fun v => half (f v))
  let feasibleCodes := univ.filter (fun f : V → Fin 3 =>
    IsFractionalCover (edges G) (fun v => half (f v)))
  have valid (f) : f ∈ feasibleCodes ↔ IsFractionalCover (edges G) (fun v => half (f v)) := by
    simp [feasibleCodes]
  have all : (fun _ : V => (2 : Fin 3)) ∈ feasibleCodes :=
    (valid _).mpr ((fractionalCover_edgeFinset_iff G).mpr (by norm_num [half]))
  obtain ⟨f, hf, least⟩ := exists_min_image feasibleCodes costs ⟨_, all⟩
  refine ⟨fun v => half (f v), ⟨(valid f).mp hf, fun x hx => ?_⟩, fun v => ?_⟩
  · have avg (v) := threshold_average (z := x v) (((fractionalCover_edgeFinset_iff G).mp hx).1 v)
    have integ (v) := (avg v).1.const_mul (w v)
    have fin : IntegrableOn (fun t => ∑ v, w v * half (code t (x v))) unitI :=
      integrable_finsetSum univ (fun v _ => integ v)
    have bound := setIntegral_mono_on (integrableOn_const (C := costs f) measure_Icc_lt_top.ne) fin
      measurableSet_Icc (fun t _ => least _ ((valid _).mpr (rounded_feasible G hx t)))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at bound
    simp only [sub_zero, one_smul] at bound
    rw [integral_finsetSum univ (fun v _ => integ v)] at bound
    change costs f ≤ ∑ v, w v * x v
    simpa only [integral_const_mul, (avg _).2] using bound
  · have cases' : ∀ z : Fin 3, half z = 0 ∨ half z = 1 / 2 ∨ half z = 1 := by
      intro z; fin_cases z <;> norm_num [half]
    exact cases' (f v)

private abbrev HalfIntegral (x : V → ℝ) := ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1
private noncomputable abbrev level (x : V → ℝ) (r : ℝ) := univ.filter (fun v => x v = r)
private noncomputable abbrev pin (x : V → ℝ) (C : Finset V) := level x 1 ∪ C.filter (x · ≠ 0)
private abbrev bit (C : Finset V) (v : V) : ℝ := if v ∈ C then 1 else 0

private lemma bit_cost (w : V → ℝ) (C : Finset V) : (∑ v, w v * bit C v) = coverWeight w C := by
  simp [bit, mul_ite, coverWeight]

open Classical in
/-- **Nemhauser–Trotter persistency for any optimal fractional cover.** In a finite graph,
take any integral cover. Keep its choices at fractional vertices and replace its choices
at all zero- and one-valued vertices by the corresponding LP values. The result is a cover
of no greater weight, even if the optimal LP solution is not half-integral. Consequently
there exists a minimum cover agreeing with its integral coordinates; not every minimum
cover must agree.

Source: G. L. Nemhauser and L. E. Trotter, Jr., *Vertex packings: Structural properties and
algorithms*, [abstract, Mathematical Programming 8 (1975), p. 232](https://doi.org/10.1007/BF01580444),
for agreement of integral coordinates with some optimum in the packing formulation.
The explicit normalization of every cover for bounded cover variables is proved here. -/
public theorem vertexCover_pin_optimal {w x : V → ℝ}
    (opt : IsOptimalFractionalCover (G.edgeFinset.image Sym2.toFinset) w x)
    (C : Finset V) (cover : G.IsVertexCover ↑C) :
    let C' := (univ.filter fun v => x v = 1) ∪ C.filter (fun v => x v ≠ 0)
    G.IsVertexCover ↑C' ∧ coverWeight w C' ≤ coverWeight w C := by
  classical
  have ⟨box, edge⟩ := (fractionalCover_edgeFinset_iff G).mp opt.1
  -- Moving off a coordinate equal to one is safe next to a positive coordinate
  -- if the step is at most its value. Include one so the minimum is never empty.
  let S := insert 1 ((univ.image x).filter (0 < ·))
  have nonempty : S.Nonempty := ⟨1, mem_insert_self ..⟩
  let δ := S.min' nonempty
  have pos : 0 < δ := by
    have := S.min'_mem nonempty; change δ ∈ insert 1 _ at this
    rcases mem_insert.mp this with h | h
    · rw [h]; norm_num
    · exact (mem_filter.mp h).2
  have small (v) (nz : x v ≠ 0) : δ ≤ x v := min'_le _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image_of_mem x (mem_univ _), lt_of_le_of_ne (box v).1 (Ne.symm nz)⟩))
  have one : δ ≤ 1 := min'_le _ _ (mem_insert_self ..)
  let y v := if x v = 1 ∧ v ∉ C then 1 - δ else if x v = 0 ∧ v ∈ C then δ else x v
  have gain (v) (hv : v ∈ C) : x v ≤ y v := by
    simp only [y, hv, not_true_eq_false, and_false, and_true, ite_false]
    split_ifs with h <;> linarith
  have gain' (v) (hv : v ∈ C) : δ ≤ y v := by
    by_cases zero : x v = 0
    · simp [y, zero, hv]
    · exact (small v zero).trans (gain v hv)
  have ordered {u v} (hu : u ∈ C) (adj : G.Adj u v) : 1 ≤ y u + y v := by
    by_cases loss : x v = 1 ∧ v ∉ C
    · have val : y v = 1 - δ := by simp [y, loss]
      rw [val]; linarith [gain' u hu]
    · have le : x v ≤ y v := by
        simp only [y, loss, ↓reduceIte]; split_ifs with h
        · rw [h.1]; exact pos.le
        · rfl
      linarith [gain u hu, edge u v adj]
  have fy : IsFractionalCover (edges G) y := (fractionalCover_edgeFinset_iff G).mpr ⟨fun v => by
    simp only [y]; split_ifs <;> constructor <;> linarith [(box v).1, (box v).2], fun u v adj => by
    rcases cover adj with hu | hv
    · exact ordered hu adj
    · simpa [add_comm] using ordered hv adj.symm⟩
  constructor
  · intro u v adj; have sum := edge u v adj
    have cases (u v) (mem : u ∈ C) (sum : 1 ≤ x u + x v) : u ∈ pin x C ∨ v ∈ pin x C := by
      by_cases zero : x u = 0
      · have full : x v = 1 := by linarith [(box v).2]
        right; simp [pin, level, full]
      · left; simp [pin, mem, zero]
    rcases cover adj with hu | hv
    · exact cases u v hu sum
    · exact (cases v u hv (edge v u adj.symm)).symm
  · have id (v) : w v * y v + δ * (w v * bit (pin x C) v) =
        w v * x v + δ * (w v * bit C v) := by
      by_cases a : x v = 1 <;> by_cases b : x v = 0 <;> by_cases c : v ∈ C <;>
        simp_all [y, bit, pin, level] <;> ring
    have balance := sum_congr (s₁ := univ) rfl (fun v _ => id v)
    simp only [sum_add_distrib, ← mul_sum, bit_cost] at balance
    have improve := opt.2 y fy
    change (∑ v, w v * x v) ≤ ∑ v, w v * y v at improve
    change coverWeight w (pin x C) ≤ coverWeight w C
    exact le_of_mul_le_mul_left (by linarith : δ * _ ≤ δ * _) pos

private noncomputable def extendLP (x : V → ℝ) (z : level x (1 / 2) → ℝ) (v : V) : ℝ :=
  if hv : v ∈ level x (1 / 2) then z ⟨v, hv⟩ else x v

private lemma extend_feasible {x : V → ℝ} (fx : IsFractionalCover (edges G) x)
    (halfInt : HalfIntegral x) {z : level x (1 / 2) → ℝ}
    (fz : IsFractionalCover (edges (G.induce (level x (1 / 2) : Set V))) z) :
    IsFractionalCover (edges G) (extendLP x z) := by
  have box := ((fractionalCover_edgeFinset_iff G).mp fx).1
  have sub := (fractionalCover_edgeFinset_iff _).mp fz
  apply (fractionalCover_edgeFinset_iff G).mpr; constructor
  · intro v; unfold extendLP; split
    · exact sub.1 _
    · exact box _
  · intro u v adj; have sum := ((fractionalCover_edgeFinset_iff G).mp fx).2 u v adj
    by_cases hu : u ∈ level x (1 / 2) <;> by_cases hv : v ∈ level x (1 / 2)
    · simpa only [extendLP, dite_eq_left hu, dite_eq_left hv] using sub.2 ⟨u, hu⟩ ⟨v, hv⟩ adj
    · have xu := (mem_filter.mp hu).2
      have xv : x v = 1 := by
        rcases halfInt v with h | h | h
        · linarith
        · exact (hv (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
        · exact h
      simp only [extendLP, dite_eq_left hu, dite_eq_right hv, xv]; linarith [(sub.1 ⟨u, hu⟩).1]
    · have xv := (mem_filter.mp hv).2
      have xu : x u = 1 := by
        rcases halfInt u with h | h | h
        · linarith
        · exact (hu (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
        · exact h
      simp only [extendLP, dite_eq_right hu, dite_eq_left hv, xu]; linarith [(sub.1 ⟨v, hv⟩).1]
    · simpa only [extendLP, dite_eq_right hu, dite_eq_right hv] using sum

open Classical in
/-- **The half-valued residual graph has an all-half optimum.** Restrict the weights to the
induced subgraph on the half-valued vertices of any optimal half-integral bounded cover.
Assigning one half everywhere on that subgraph minimizes its fractional cover objective.

Source: R. Bar-Yehuda, D. Hermelin and D. Rawitz, *An Extension of the Nemhauser & Trotter
Theorem to Generalized Vertex Cover with Applications*, [§1, discussion after Theorem 1, p. 2](https://www.eng.biu.ac.il/~rawitzd/Papers/nt.01.pdf#page=2),
for the residual all-half optimum; signed real weights are included here. -/
public theorem optimal_halfIntegral_residual {w x : V → ℝ}
    (opt : IsOptimalFractionalCover (G.edgeFinset.image Sym2.toFinset) w x)
    (halfInt : ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) :
    let R := univ.filter fun v => x v = 1 / 2
    IsOptimalFractionalCover ((G.induce (R : Set V)).edgeFinset.image Sym2.toFinset)
      (fun v : R => w v) (fun _ => 1 / 2) := by
  classical
  let R := level x (1 / 2); let H := G.induce (R : Set V)
  refine ⟨(fractionalCover_edgeFinset_iff H).mpr (by norm_num), fun z fz => ?_⟩
  have le := opt.2 (extendLP x z) (extend_feasible G opt.1 halfInt fz)
  have hx (v : R) : x v = 1 / 2 := (mem_filter.mp v.prop).2
  simp only [dotProduct] at le ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ R),
    ← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ R) (fun v => w v * extendLP x z v)] at le
  have a (v : R) : extendLP x z v = z v := dite_eq_left v.prop
  have b (v : {v // v ∉ R}) : extendLP x z v = x v := dite_eq_right v.prop
  simp only [a, b, hx, add_le_add_iff_right] at le
  convert le using 1 <;> congr 1 <;> ext <;> simp


private lemma integral_edge_cover (C : Finset V) (hc : G.IsVertexCover ↑C) :
    Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover.IsVertexCover
      (edges G) C := by
  intro e he
  obtain ⟨⟨u, v⟩, hit, rfl⟩ := mem_image.mp he
  obtain hu | hv := hc (G.mem_edgeFinset.mp hit)
  · exact ⟨u, by simp [Sym2.toFinset_mk_eq], hu⟩
  · exact ⟨v, by simp [Sym2.toFinset_mk_eq], hv⟩

private lemma get_min (w : V → ℝ) : ∃ C : Finset V, G.IsVertexCover ↑C ∧
    G.minVertexCoverWeight w = coverWeight w C := by
  obtain ⟨C, hc, eq⟩ := exists_mem_eq_inf' (show G.vertexCoverFinsets.Nonempty from ⟨univ, by simp⟩)
    (fun C => ∑ v ∈ C, w v)
  exact ⟨C, (G.mem_vertexCoverFinsets).mp hc, eq⟩

private lemma le_cost (w : V → ℝ) (C : Finset V) (hc : G.IsVertexCover ↑C) :
    G.minVertexCoverWeight w ≤ coverWeight w C :=
  inf'_le (fun C => ∑ v ∈ C, w v) ((G.mem_vertexCoverFinsets).mpr hc)

open Classical in
/-- **Exact Nemhauser–Trotter reduction for weighted vertex cover.** For a half-integral
optimum of the bounded relaxation, let $A$ be its one-valued vertices and $R$ its half-valued
vertices. The minimum integral cover weight is exactly the weight of $A$ plus the minimum
cover weight of the induced graph on $R$. Every cover of that residual graph has weight
at least half its total vertex weight. Both assertions also hold for signed real costs.

Source: R. Bar-Yehuda, D. Hermelin and D. Rawitz, *An Extension of the Nemhauser & Trotter
Theorem to Generalized Vertex Cover with Applications*, [§1, Theorem 1(i)–(ii), p. 2](https://www.eng.biu.ac.il/~rawitzd/Papers/nt.01.pdf#page=2),
attributing the weighted reduction to Nemhauser and Trotter. The source assumes nonnegative
rational weights; no running-time claim is made here. -/
public theorem nemhauserTrotter_minWeight {w x : V → ℝ}
    (opt : IsOptimalFractionalCover (G.edgeFinset.image Sym2.toFinset) w x)
    (halfInt : ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) :
    let A := univ.filter fun v => x v = 1
    let R := univ.filter fun v => x v = 1 / 2
    let H := G.induce (R : Set V)
    G.minVertexCoverWeight w = coverWeight w A + H.minVertexCoverWeight (fun v => w v) ∧
      ∑ v ∈ R, w v ≤ 2 * H.minVertexCoverWeight (fun v => w v) := by
  classical
  let A := level x 1; let R := level x (1 / 2); let H := G.induce (R : Set V)
  let wr (v : R) := w v
  change G.minVertexCoverWeight w = coverWeight w A + H.minVertexCoverWeight wr ∧
    ∑ v ∈ R, w v ≤ 2 * H.minVertexCoverWeight wr
  let lift (S : Finset R) := A ∪ S.map (Function.Embedding.subtype _)
  have lift_cost (S : Finset R) : coverWeight w (lift S) = coverWeight w A + coverWeight wr S := by
    have sep : Disjoint A (S.map (Function.Embedding.subtype _)) := by
      apply Finset.disjoint_left.mpr
      intro v ha hr
      have av := (mem_filter.mp ha).2
      have rv : v ∈ R := S.property_of_mem_map_subtype hr
      have := (mem_filter.mp rv).2; linarith
    simp [lift, coverWeight, sum_union sep, wr]
  obtain ⟨S, hs, sm⟩ := get_min H wr
  constructor
  · apply le_antisymm
    · have hc : G.IsVertexCover ↑(lift S) := by
        intro u v adj
        change u ∈ A ∪ _ ∨ v ∈ A ∪ _
        by_cases au : x u = 1
        · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, au⟩))
        by_cases av : x v = 1
        · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, av⟩))
        have sum := ((fractionalCover_edgeFinset_iff G).mp opt.1).2 u v adj
        have halfs : x u = 1 / 2 ∧ x v = 1 / 2 := by
          rcases halfInt u with h | h | h <;> rcases halfInt v with h' | h' | h' <;> grind
        have hu : u ∈ R := mem_filter.mpr ⟨mem_univ _, halfs.1⟩
        have hv : v ∈ R := mem_filter.mpr ⟨mem_univ _, halfs.2⟩
        obtain h | h := hs (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from adj)
        · exact Or.inl (mem_union_right _ (mem_map.mpr ⟨⟨u, hu⟩, h, rfl⟩))
        · exact Or.inr (mem_union_right _ (mem_map.mpr ⟨⟨v, hv⟩, h, rfl⟩))
      simpa only [sm, lift_cost] using (le_cost G w (lift S) hc)
    · obtain ⟨C, hc, cm⟩ := get_min G w
      let D := C.subtype (· ∈ R)
      have hd : H.IsVertexCover ↑D := by
        intro u v adj
        exact (hc (show G.Adj u v from adj)).imp mem_subtype.mpr mem_subtype.mpr
      have pinLe := (vertexCover_pin_optimal G opt C hc).2
      have eq : lift D = pin x C := by
        ext v; rcases halfInt v with h | h | h <;> simp [lift, D, pin, A, R, level, h]
      change coverWeight w (pin x C) ≤ coverWeight w C at pinLe
      rw [← eq, lift_cost] at pinLe
      exact (add_le_add_right (le_cost H wr D hd) _).trans (cm ▸ pinLe)
  · have residual := optimal_halfIntegral_residual G opt halfInt
    have ⟨feas, cost⟩ := integral_relaxation (integral_edge_cover H S hs) wr
    have le := residual.2 _ feas
    rw [cost] at le
    change (∑ v : R, wr v * (1 / 2)) ≤ coverWeight wr S at le
    rw [← sum_mul, show (∑ v : R, wr v) = ∑ v ∈ R, w v from sum_coe_sort R w] at le
    rw [sm]; linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Vertex-cover budget after Nemhauser–Trotter reduction.** For a finite simple graph
there are disjoint sets $A$ and $R$ such that a cover of size at most $k$ exists exactly when
$|A|\le k$ and the graph induced on $R$ has a cover of size at most $k-|A|$. In a yes-instance
$|R|\le 2(k-|A|)$, so exceeding this bound certifies a no-instance. This is the size and
correctness guarantee, not a formalized polynomial-time algorithm.

Source: M. R. Fellows, J. Guo, H. Moser and R. Niedermeier, *A Generalization of Nemhauser
and Trotter's Local Optimization Theorem*, [§1, NT-Theorem and discussion, p. 410](https://arxiv.org/pdf/0902.2149#page=2),
crediting Nemhauser and Trotter for the reduction and Chen et al. for the two-times-budget bound. -/
public theorem nemhauserTrotter_kernel [Finite V] : ∃ A R : Finset V, Disjoint A R ∧ ∀ k : ℕ,
    (∃ C : Finset V, G.IsVertexCover ↑C ∧ C.card ≤ k) ↔
      A.card ≤ k ∧ R.card ≤ 2 * (k - A.card) ∧
        ∃ D : Finset R, (G.induce (R : Set V)).IsVertexCover ↑D ∧ D.card ≤ k - A.card := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨x, opt, halfInt⟩ := exists_halfIntegral_optimal_vertexCover G (fun _ => 1)
  let A := level x 1; let R := level x (1 / 2); let H := G.induce (R : Set V)
  obtain ⟨eq, lb⟩ := nemhauserTrotter_minWeight G opt halfInt
  obtain ⟨C, hc, cm⟩ := get_min G (fun _ => 1)
  obtain ⟨D, hd, dm⟩ := get_min H (fun _ => 1)
  change G.minVertexCoverWeight _ = coverWeight _ A + H.minVertexCoverWeight _ at eq
  change (∑ _ ∈ R, (1 : ℝ)) ≤ 2 * H.minVertexCoverWeight _ at lb
  rw [cm, dm] at eq; rw [dm] at lb
  simp only [coverWeight, sum_const, nsmul_eq_mul, mul_one] at eq lb
  have add : C.card = A.card + D.card := by exact_mod_cast eq
  have bound : R.card ≤ 2 * D.card := by exact_mod_cast lb
  refine ⟨A, R, ?_, fun k => ?_⟩
  · apply Finset.disjoint_left.mpr; intro v a r
    have := (mem_filter.mp a).2; have := (mem_filter.mp r).2; linarith
  constructor
  · rintro ⟨S, hs, sk⟩; have best := le_cost G (fun _ => 1) S hs
    rw [cm] at best; simp only [coverWeight, sum_const, nsmul_eq_mul, mul_one] at best
    have min : C.card ≤ S.card := by exact_mod_cast best
    exact ⟨by omega, by omega, D, hd, by omega⟩
  · rintro ⟨ak, _, S, hs, sk⟩; have best := le_cost H (fun _ => 1) S hs
    rw [dm] at best; simp only [coverWeight, sum_const, nsmul_eq_mul, mul_one] at best
    have min : D.card ≤ S.card := by exact_mod_cast best
    exact ⟨C, hc, by omega⟩

end SimpleGraph
