/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Matrix-valued Dirichlet problem on a tree

Fix real symmetric matrices at a nonempty set `L` of nodes of a finite tree, its leaves, and let
the other nodes, the internal ones, carry matrices `X u`. The sum `Φ` of the squared Frobenius
distances `‖S a - S b‖_F ^ 2` over the tree edges `{a, b}`, where `S` is the leaf matrix at a leaf
and `X u` at an internal node, has a unique minimizer over the internal-node matrices,
characterized by the averaging equations `S u = (1 / deg u) ∑ v ∼ u, S v` at every internal node
`u`. Every minimizing matrix is a convex combination of the leaf matrices, so it is symmetric, as
the leaf matrices are, and positive semidefinite when all leaf matrices are; and with one internal
node's neighbours held fixed, the minimizer over that node alone is the same neighbour average.
This is the internal-node step of the hierarchical graphical lasso of Pierson et al., which shrinks
the precision matrices of related tissues, the leaves of a hierarchy, toward each other.

Entrywise, `Φ` is the Dirichlet energy `f ⬝ᵥ L f` of the graph Laplacian `L` (Mathlib's
`SimpleGraph.lapMatrix`). An entry function that is harmonic at the internal nodes minimizes the
energy among functions with its leaf values, as the energy of the difference is the only other
term; that energy vanishes only for a difference that is constant on the connected tree, hence
zero. Harmonic extensions exist because the boundary-value map `f ↦ (f on the leaves, L f at the
internal nodes)` is injective, hence surjective. The extension of the indicator of each leaf is
nonnegative, by truncation at `0`, which does not increase the energy, and these extensions sum to
the constant `1`; they are the weights of the convex combination.

## Main results

* `SimpleGraph.IsTree.existsUnique_minimizer_eq_neighbor_average`: the sum of squared Frobenius
  distances over the edges of a finite tree with a nonempty set of leaves and symmetric leaf
  matrices has a unique minimizer over the internal-node matrices, characterized by the
  neighbour-averaging equations; its matrices are symmetric, convex combinations of the leaf
  matrices, and positive semidefinite when the leaf matrices are, and the minimizer over one
  internal node alone is the average of its neighbours.

## References

* E. Pierson, D. Koller, A. Battle, S. Mostafavi et al., "Sharing and specificity of
  co-expression networks across 35 human tissues", *PLoS Computational Biology* 11 (2015),
  e1004220, Results, "Algorithm", and Materials and Methods, "Optimization of Networks Given
  Hierarchy", step 2a. https://doi.org/10.1371/journal.pcbi.1004220
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Section 11.2,
  Lemma 11.5.3 and Theorem 11.6.1.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 2.1, maximum, uniqueness and existence principles.
-/

namespace SimpleGraph

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The Dirichlet energy of one entry -/

/-- The Dirichlet energy `f ⬝ᵥ L f` of a real function on the nodes. -/
private noncomputable def lapEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)

private theorem lapEnergy_add (f h : V → ℝ) :
    lapEnergy G (f + h) = lapEnergy G f + 2 * (h ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) + lapEnergy G h := by
  have hsymm : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ h) = h ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq, dotProduct_comm]
  simp only [lapEnergy, mulVec_add, add_dotProduct, dotProduct_add, hsymm]
  ring

private theorem lapEnergy_nonneg (f : V → ℝ) : 0 ≤ lapEnergy G f := by
  simpa [lapEnergy] using (SimpleGraph.posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg f

private theorem lapEnergy_eq_zero_iff (f : V → ℝ) :
    lapEnergy G f = 0 ↔ ∀ i j, G.Reachable i j → f i = f j := by
  rw [← SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable,
    toLinearMap₂'_apply', lapEnergy]

private theorem lapEnergy_eq_sum (f : V → ℝ) :
    lapEnergy G f = (∑ i, ∑ j, if G.Adj i j then (f i - f j) ^ 2 else 0) / 2 := by
  rw [← SimpleGraph.lapMatrix_toLinearMap₂', toLinearMap₂'_apply', lapEnergy]

omit [DecidableEq V] in
/-- A symmetric function summed over the edges is half its sum over the ordered pairs of
adjacent nodes. -/
private theorem sum_edgeFinset_sym2_lift (g : V → V → ℝ) (hg : ∀ a b, g a b = g b a) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e =
      (∑ i, ∑ j, if G.Adj i j then g i j else 0) / 2 := by
  classical
  have hdart : ∑ d : G.Dart, g d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ ↦ SimpleGraph.mem_edgeFinset.2 d.edge_mem),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hfib : ∀ d ∈ ({d : G.Dart | d.edge = e} : Finset _), g d.fst d.snd = Sym2.lift ⟨g, hg⟩ e :=
      fun d hd ↦ by rw [← (Finset.mem_filter.1 hd).2, SimpleGraph.Dart.edge, Sym2.lift_mk]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const,
      G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he), nsmul_eq_mul, Nat.cast_ofNat]
  have hpairs : ∑ d : G.Dart, g d.fst d.snd = ∑ i, ∑ j, if G.Adj i j then g i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ if G.Adj i j then g i j else 0),
      ← Finset.sum_filter]
    exact Finset.sum_bij (fun d _ ↦ d.toProd) (fun d _ ↦ by simp)
      (fun d₁ _ d₂ _ h ↦ SimpleGraph.Dart.ext _ _ h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩) (fun d _ ↦ rfl)
  linarith

/-! ### The boundary-value problem for one entry -/

/-- `f` is harmonic at the nodes off `L`: the Laplacian of `f` vanishes there. -/
private def IsHarmonicOff (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (f : V → ℝ) :
    Prop :=
  ∀ u ∉ L, (G.lapMatrix ℝ *ᵥ f) u = 0

omit [DecidableEq V] in
private theorem degree_pos_of_notMem (hG : G.Connected) {L : Finset V} (hL : L.Nonempty) {u : V}
    (hu : u ∉ L) : 0 < G.degree u := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨p⟩ := hG.preconnected u l
  cases p with
  | nil => exact absurd hl hu
  | cons h _ => exact (G.degree_pos_iff_exists_adj u).2 ⟨_, h⟩

/-- The energy splits at a harmonic function: for every `g` with the leaf values of a function
`f` that is harmonic off the leaves, the energy of `g` is that of `f` plus that of `g - f`. -/
private theorem lapEnergy_eq_add_of_isHarmonicOff {L : Finset V} {f g : V → ℝ}
    (hf : IsHarmonicOff G L f) (hgf : ∀ v ∈ L, g v = f v) :
    lapEnergy G g = lapEnergy G f + lapEnergy G (g - f) := by
  have hcross : (g - f) ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ L
    · simp [hgf v hv]
    · simp [hf v hv]
  have := lapEnergy_add (G := G) f (g - f)
  rw [add_sub_cancel, hcross] at this
  linarith

/-- A function of zero energy that vanishes on a nonempty set of a connected graph is zero. -/
private theorem eq_zero_of_lapEnergy_eq_zero (hG : G.Connected) {L : Finset V} (hL : L.Nonempty)
    {h : V → ℝ} (h0 : ∀ v ∈ L, h v = 0) (he : lapEnergy G h = 0) : h = 0 := by
  obtain ⟨l, hl⟩ := hL
  funext v
  rw [(lapEnergy_eq_zero_iff h).1 he v l (hG.preconnected v l), h0 l hl, Pi.zero_apply]

/-- Two functions that are harmonic off a nonempty set `L` of a connected graph and agree on `L`
are equal. -/
private theorem eq_of_isHarmonicOff (hG : G.Connected) {L : Finset V} (hL : L.Nonempty)
    {f g : V → ℝ} (hf : IsHarmonicOff G L f) (hg : IsHarmonicOff G L g)
    (hgf : ∀ v ∈ L, g v = f v) : g = f := by
  have h1 := lapEnergy_eq_add_of_isHarmonicOff hf hgf
  have h2 := lapEnergy_eq_add_of_isHarmonicOff hg fun v hv ↦ (hgf v hv).symm
  have h3 := lapEnergy_nonneg (G := G) (g - f)
  have h4 := lapEnergy_nonneg (G := G) (f - g)
  have h0 : lapEnergy G (g - f) = 0 := by linarith
  exact sub_eq_zero.1 (eq_zero_of_lapEnergy_eq_zero hG hL (fun v hv ↦ by simp [hgf v hv]) h0)

/-- The boundary-value map `f ↦ (f on L, L f off L)`. -/
private noncomputable def boundaryValueMap (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := if v ∈ L then f v else (G.lapMatrix ℝ *ᵥ f) v
  map_add' f g := by ext v; by_cases hv : v ∈ L <;> simp [hv, mulVec_add]
  map_smul' c f := by ext v; by_cases hv : v ∈ L <;> simp [hv, mulVec_smul]

/-- Every leaf data has a harmonic extension. -/
private theorem exists_isHarmonicOff (hG : G.Connected) {L : Finset V} (hL : L.Nonempty)
    (b : V → ℝ) : ∃ f, IsHarmonicOff G L f ∧ ∀ v ∈ L, f v = b v := by
  have hinj : Function.Injective (boundaryValueMap G L) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh ↦ ?_
    have hval : ∀ v, (if v ∈ L then h v else (G.lapMatrix ℝ *ᵥ h) v) = 0 :=
      fun v ↦ congr_fun hh v
    have h0 : ∀ v ∈ L, h v = 0 := fun v hv ↦ by simpa [hv] using hval v
    refine eq_zero_of_lapEnergy_eq_zero hG hL h0 (Finset.sum_eq_zero fun v _ ↦ ?_)
    by_cases hv : v ∈ L
    · simp [h0 v hv]
    · have := hval v
      simp only [hv, ite_false] at this
      simp [this]
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 hinj fun v ↦ if v ∈ L then b v else 0
  have hval : ∀ v, (if v ∈ L then f v else (G.lapMatrix ℝ *ᵥ f) v) =
      if v ∈ L then b v else 0 := fun v ↦ congr_fun hf v
  refine ⟨f, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · simpa [hu] using hval u
  · simpa [hv] using hval v

/-- A function harmonic off `L` and nonnegative on `L` is nonnegative: its truncation at `0` has
the same leaf values and no larger energy. -/
private theorem nonneg_of_isHarmonicOff (hG : G.Connected) {L : Finset V} (hL : L.Nonempty)
    {f : V → ℝ} (hf : IsHarmonicOff G L f) (h0 : ∀ v ∈ L, 0 ≤ f v) (v : V) : 0 ≤ f v := by
  set g : V → ℝ := fun v ↦ max (f v) 0
  have hgf : ∀ v ∈ L, g v = f v := fun v hv ↦ max_eq_left (h0 v hv)
  have hle : lapEnergy G g ≤ lapEnergy G f := by
    rw [lapEnergy_eq_sum, lapEnergy_eq_sum]
    gcongr with i _ j _
    split_ifs
    · exact sq_le_sq.2 (abs_max_sub_max_le_abs _ _ _)
    · exact le_rfl
  have hsplit := lapEnergy_eq_add_of_isHarmonicOff hf hgf
  have hnn := lapEnergy_nonneg (G := G) (g - f)
  have hzero := eq_zero_of_lapEnergy_eq_zero hG hL (fun v hv ↦ by simp [hgf v hv])
    (le_antisymm (by linarith) hnn)
  have : g v = f v := sub_eq_zero.1 (congr_fun hzero v)
  exact this ▸ le_max_right _ _

/-! ### Matrices at the nodes -/

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- At a node of positive degree, the averaging equation for matrices says that the Laplacian of
every entry vanishes there. -/
private theorem eq_neighbor_average_iff (S : V → Matrix ι ι ℝ) {u : V} (hu : 0 < G.degree u) :
    S u = (G.degree u : ℝ)⁻¹ • ∑ v ∈ G.neighborFinset u, S v ↔
      ∀ i j, (G.lapMatrix ℝ *ᵥ fun v ↦ S v i j) u = 0 := by
  have hd : (G.degree u : ℝ) ≠ 0 := by positivity
  simp only [SimpleGraph.lapMatrix_mulVec_apply, ← Matrix.ext_iff, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, sub_eq_zero]
  refine forall₂_congr fun i j ↦ ?_
  rw [eq_inv_mul_iff_mul_eq₀ hd]

/-- The edge sum of squared Frobenius distances is the sum of the entrywise energies. -/
private theorem sum_edgeFinset_sq_frobenius (S : V → Matrix ι ι ℝ) (h) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (S a i j - S b i j) ^ 2, h⟩ e =
      ∑ i, ∑ j, lapEnergy G (fun v ↦ S v i j) := by
  have hsymm : ∀ (i j : ι) (a b : V), (S a i j - S b i j) ^ 2 = (S b i j - S a i j) ^ 2 :=
    fun _ _ _ _ ↦ by ring
  have hpt : ∀ e : Sym2 V, Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (S a i j - S b i j) ^ 2, h⟩ e =
      ∑ i, ∑ j, Sym2.lift ⟨fun a b ↦ (S a i j - S b i j) ^ 2, hsymm i j⟩ e := by
    intro e
    induction e using Sym2.ind
    simp only [Sym2.lift_mk]
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_edgeFinset_sym2_lift, lapEnergy_eq_sum]

/-- **Internal nodes of the hierarchy are averages of their neighbours** (the discrete Dirichlet
principle on a tree; Pierson et al. 2015, Materials and Methods, "Optimization of Networks Given
Hierarchy", step 2a; Spielman, Lemma 11.5.3 and Theorem 11.6.1; Lyons and Peres, Section 2.1).
Let `G` be a finite tree on the nodes `V`, with a nonempty set `L` of leaves; the other nodes
`u ∉ L` are internal. Fix real symmetric matrices `A l : Matrix ι ι ℝ` at the leaves `l ∈ L`. For
matrices `X u` at the internal nodes, let `S X` be the matrix `A l` at each leaf `l` and `X u` at
each internal node `u`, and let

`Φ X = ∑ {a, b} ∈ E, ‖S X a - S X b‖_F ^ 2`

be the sum over the tree edges `{a, b}` of the squared Frobenius distances, where
`‖M‖_F ^ 2 = ∑ i, ∑ j, M i j ^ 2` is the sum of the squared entries. Then:

1. `Φ` has a unique minimizer over the internal-node matrices;
2. `X` minimizes `Φ` if and only if `X u = (1 / deg u) • ∑ v ∼ u, S X v` at every internal node
   `u`, where `v` ranges over the tree neighbours of `u` and `deg u` is their number;
3. each matrix `X u` of the minimizer is symmetric;
4. each matrix `X u` of the minimizer is a convex combination of the leaf matrices;
5. in particular, if every leaf matrix `A l` is positive semidefinite, so is every `X u`;
6. holding the other matrices fixed, a matrix `Y` minimizes `Φ` over the matrix at one internal
   node `u` alone if and only if `Y` is the average `(1 / deg u) • ∑ v ∼ u, S X v` of the
   neighbours of `u`.

Here `deg u` is `G.degree u`, which is positive at an internal node, and `S X v` for a neighbour
`v` of `u` does not depend on the matrix at `u`. The leaves may be any nonempty set of nodes, such
as the nodes of a rooted hierarchy that have no children. By 3, items 1 and 2 hold whether the
internal-node matrices range over all real matrices, as here, or only over symmetric ones. -/
public theorem IsTree.existsUnique_minimizer_eq_neighbor_average (hG : G.IsTree) {L : Finset V}
    (hL : L.Nonempty) (A : L → Matrix ι ι ℝ) (hA : ∀ l, (A l).IsSymm) :
    let S : ({u // u ∉ L} → Matrix ι ι ℝ) → V → Matrix ι ι ℝ :=
      fun X v ↦ if h : v ∈ L then A ⟨v, h⟩ else X ⟨v, h⟩
    let Φ : ({u // u ∉ L} → Matrix ι ι ℝ) → ℝ := fun X ↦ ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun a b ↦ ∑ i, ∑ j, (S X a i j - S X b i j) ^ 2, fun a b ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩ e
    (∃! X, ∀ Y, Φ X ≤ Φ Y) ∧
      (∀ X, (∀ Y, Φ X ≤ Φ Y) ↔
        ∀ u, X u = (G.degree u : ℝ)⁻¹ • ∑ v ∈ G.neighborFinset u, S X v) ∧
      (∀ X, (∀ Y, Φ X ≤ Φ Y) → ∀ u, (X u).IsSymm) ∧
      (∀ X, (∀ Y, Φ X ≤ Φ Y) → ∀ u, X u ∈ convexHull ℝ (Set.range A)) ∧
      ((∀ l, (A l).PosSemidef) → ∀ X, (∀ Y, Φ X ≤ Φ Y) → ∀ u, (X u).PosSemidef) ∧
      (∀ X u Y, (∀ Z, Φ (Function.update X u Y) ≤ Φ (Function.update X u Z)) ↔
        Y = (G.degree u : ℝ)⁻¹ • ∑ v ∈ G.neighborFinset u, S X v) := by
  intro S Φ
  have hconn : G.Connected := hG.connected
  have hΦ : ∀ X, Φ X = ∑ i, ∑ j, lapEnergy G (fun v ↦ S X v i j) :=
    fun X ↦ sum_edgeFinset_sq_frobenius (S X) _
  have hSL : ∀ X v (hv : v ∈ L), S X v = A ⟨v, hv⟩ := fun X v hv ↦ by simp [S, hv]
  have hSI : ∀ X v (hv : v ∉ L), S X v = X ⟨v, hv⟩ := fun X v hv ↦ by simp [S, hv]
  -- The averaging equations say that every entry is harmonic at the internal nodes.
  have havg : ∀ X, (∀ u : {u // u ∉ L},
      X u = (G.degree u : ℝ)⁻¹ • ∑ v ∈ G.neighborFinset u, S X v) ↔
        ∀ i j, IsHarmonicOff G L (fun v ↦ S X v i j) := by
    intro X
    constructor
    · intro h i j u hu
      refine (eq_neighbor_average_iff (S X) (degree_pos_of_notMem hconn hL hu)).1 ?_ i j
      rw [hSI X u hu]
      exact h ⟨u, hu⟩
    · intro h u
      rw [← hSI X u u.2]
      exact (eq_neighbor_average_iff (S X) (degree_pos_of_notMem hconn hL u.2)).2
        fun i j ↦ h i j u u.2
  -- A configuration with harmonic entries is the strict minimizer.
  have hmin : ∀ X, (∀ i j, IsHarmonicOff G L (fun v ↦ S X v i j)) → ∀ Y,
      Φ X ≤ Φ Y ∧ (Φ Y ≤ Φ X → Y = X) := by
    intro X hX Y
    have hnn : ∀ i j, 0 ≤ lapEnergy G ((fun v ↦ S Y v i j) - fun v ↦ S X v i j) :=
      fun _ _ ↦ lapEnergy_nonneg _
    have hsplit : Φ Y = Φ X + ∑ i, ∑ j, lapEnergy G ((fun v ↦ S Y v i j) - fun v ↦ S X v i j) := by
      rw [hΦ, hΦ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact lapEnergy_eq_add_of_isHarmonicOff (hX i j) fun v hv ↦ by simp only [hSL _ v hv]
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ univ) ↦
      Finset.sum_nonneg fun j (_ : j ∈ univ) ↦ hnn i j
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hz : ∀ i j, lapEnergy G ((fun v ↦ S Y v i j) - fun v ↦ S X v i j) = 0 := by
      intro i j
      have h0 : ∑ i, ∑ j, lapEnergy G ((fun v ↦ S Y v i j) - fun v ↦ S X v i j) = 0 := by
        linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ hnn i j).1 h0 i (mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).1 this j (mem_univ _)
    funext u
    ext i j
    have := congr_fun (eq_zero_of_lapEnergy_eq_zero hconn hL
      (h := (fun v ↦ S Y v i j) - fun v ↦ S X v i j)
      (fun v hv ↦ by simp [hSL _ v hv]) (hz i j)) u
    simpa [hSI _ _ u.2, sub_eq_zero] using this
  -- The harmonic extensions of the leaf indicators are the weights.
  choose φ hφH hφL using fun l : L ↦
    exists_isHarmonicOff hconn hL (fun v ↦ if v = l then (1 : ℝ) else 0)
  have hφnn : ∀ l v, 0 ≤ φ l v := fun l ↦ nonneg_of_isHarmonicOff hconn hL (hφH l) fun v hv ↦ by
    rw [hφL l v hv]
    split_ifs <;> norm_num
  have hφone : ∀ v (hv : v ∈ L) (b : L), b ≠ ⟨v, hv⟩ → φ b v = 0 := fun v hv b hb ↦ by
    rw [hφL b v hv, ite_eq_right fun h ↦ hb (Subtype.ext h.symm)]
  have hφsum : ∀ v, ∑ l, φ l v = 1 := by
    have hH : IsHarmonicOff G L (∑ l, φ l) := fun u hu ↦ by
      rw [mulVec_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ ↦ hφH l u hu
    have h1 : IsHarmonicOff G L 1 := fun u _ ↦ by
      rw [SimpleGraph.lapMatrix_mulVec_one_eq_zero, Pi.zero_apply]
    have heq := eq_of_isHarmonicOff hconn hL h1 hH fun v hv ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨v, hv⟩ (fun b _ hb ↦ hφone v hv b hb)
        (fun h ↦ absurd (mem_univ _) h), hφL _ v hv, ite_eq_left rfl, Pi.one_apply]
    intro v
    simpa using congr_fun heq v
  -- The minimizer.
  set X₀ : {u // u ∉ L} → Matrix ι ι ℝ := fun u ↦ ∑ l, φ l u • A l with hX₀def
  have hS₀ : ∀ v, S X₀ v = ∑ l, φ l v • A l := by
    intro v
    by_cases hv : v ∈ L
    · rw [hSL X₀ v hv, Finset.sum_eq_single ⟨v, hv⟩ (fun b _ hb ↦ by rw [hφone v hv b hb,
        zero_smul]) (fun h ↦ absurd (mem_univ _) h), hφL _ v hv, ite_eq_left rfl, one_smul]
    · rw [hSI X₀ v hv]
  have hX₀ : ∀ i j, IsHarmonicOff G L (fun v ↦ S X₀ v i j) := by
    intro i j u hu
    have : (fun v ↦ S X₀ v i j) = ∑ l, A l i j • φ l := by
      funext v
      simp [hS₀, Matrix.sum_apply, mul_comm]
    rw [this, mulVec_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [mulVec_smul, Pi.smul_apply, hφH l u hu, smul_zero]
  have huniq : ∀ X, (∀ Y, Φ X ≤ Φ Y) → X = X₀ := fun X hX ↦ (hmin X₀ hX₀ X).2 (hX X₀)
  refine ⟨⟨X₀, fun Y ↦ (hmin X₀ hX₀ Y).1, fun X hX ↦ huniq X hX⟩,
    fun X ↦ ⟨fun hX ↦ ?_, fun hX Y ↦ (hmin X ((havg X).1 hX) Y).1⟩, fun X hX u ↦ ?_,
    fun X hX u ↦ ?_, fun hpsd X hX u ↦ ?_, ?_⟩
  · rw [huniq X hX]
    exact (havg X₀).2 hX₀
  · rw [huniq X hX]
    simp only [X₀, IsSymm, transpose_sum, transpose_smul, (hA _).eq]
  · rw [huniq X hX]
    exact (convex_convexHull ℝ _).sum_mem (fun l _ ↦ hφnn l u) (hφsum u)
      fun l _ ↦ subset_convexHull ℝ _ ⟨l, rfl⟩
  · rw [huniq X hX]
    exact posSemidef_sum _ fun l _ ↦ (hpsd l).smul (hφnn l u)
  -- One internal node alone.
  intro X u Y
  set avg := (G.degree u : ℝ)⁻¹ • ∑ v ∈ G.neighborFinset u, S X v with havgdef
  have hdeg := degree_pos_of_notMem hconn hL u.2
  have hnbr : ∀ Z, ∀ v ∈ G.neighborFinset u, S (Function.update X u Z) v = S X v := by
    intro Z v hv
    have hvu : v ≠ u := (G.ne_of_adj ((G.mem_neighborFinset _ _).1 hv)).symm
    by_cases hvL : v ∈ L
    · rw [hSL _ v hvL, hSL _ v hvL]
    · rw [hSI _ v hvL, hSI _ v hvL,
        Function.update_of_ne fun h ↦ hvu (congrArg Subtype.val h)]
  have hexp : ∀ Z, Φ (Function.update X u Z) =
      Φ (Function.update X u avg) + G.degree u * ∑ i, ∑ j, (Z i j - avg i j) ^ 2 := by
    intro Z
    rw [hΦ, hΦ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set f : V → ℝ := fun v ↦ S (Function.update X u avg) v i j with hfdef
    have hsplit : (fun v ↦ S (Function.update X u Z) v i j) =
        f + (Z i j - avg i j) • Pi.single (u : V) (1 : ℝ) := by
      funext v
      by_cases hv : v = u
      · subst hv
        simp [f, hSI _ _ u.2]
      · by_cases hvL : v ∈ L
        · simp [f, hSL _ v hvL, hv]
        · have hne : (⟨v, hvL⟩ : {u // u ∉ L}) ≠ u := fun h ↦ hv (congrArg Subtype.val h)
          simp [f, hSI _ v hvL, hv, Function.update_of_ne hne]
    have hLf : (G.lapMatrix ℝ *ᵥ f) u = 0 := by
      have hfu : f u = avg i j := by simp [f, hSI _ _ u.2]
      rw [SimpleGraph.lapMatrix_mulVec_apply, hfu,
        Finset.sum_congr rfl fun w hw ↦ congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (hnbr avg w hw)]
      simp only [havgdef, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      field_simp
      ring
    have hδ : (G.lapMatrix ℝ *ᵥ Pi.single (u : V) (1 : ℝ)) u = G.degree u := by
      rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.single_eq_same, mul_one,
        Finset.sum_eq_zero fun w hw ↦ Pi.single_eq_of_ne (G.ne_of_adj
          ((G.mem_neighborFinset _ _).1 hw)).symm _, sub_zero]
    rw [hsplit, lapEnergy_add]
    simp only [lapEnergy, mulVec_smul, smul_dotProduct, dotProduct_smul, single_one_dotProduct,
      hLf, hδ, smul_eq_mul]
    ring
  constructor
  · intro hY
    have h1 := hY avg
    rw [hexp Y, hexp avg] at h1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, add_zero] at h1
    have hq : ∑ i, ∑ j, (Y i j - avg i j) ^ 2 ≤ 0 := by
      have : (0 : ℝ) < G.degree u := by exact_mod_cast hdeg
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ univ) ↦
        Finset.sum_nonneg fun j (_ : j ∈ univ) ↦ sq_nonneg (Y i j - avg i j)]
    ext i j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sq_nonneg (Y i j - avg i j)).1 (le_antisymm hq (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (Y i j - avg i j)).1 h0 j
      (mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rintro rfl Z
    rw [hexp Z, hexp avg]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, add_zero]
    have := Finset.sum_nonneg fun i (_ : i ∈ univ) ↦
      Finset.sum_nonneg fun j (_ : j ∈ univ) ↦ sq_nonneg (Z i j - avg i j)
    have : (0 : ℝ) ≤ G.degree u := by positivity
    nlinarith

end SimpleGraph
