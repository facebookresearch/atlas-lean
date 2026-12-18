/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourRegularMap.Tait
public import MathlibExt.Combinatorics.SetoidSpanningTree

/-!
# Single-curve states as spanning trees

For a face two-colouring `K` of a connected plane four-regular map, the black darts at a vertex
`v` are `K.blackLow v` and its opposite dart. Taking the corners (the orbits of `ψ`) as the base
partition and the black opposite pair at `v` as the edge of `v`, the black classes are the black
corner cycles (the images under `α` of the white faces), and the edges are those of the Tait
graph on them. A state `S` has a single closed curve exactly when `S` is a spanning tree in the
sense of `MetaMathlibExt.SetoidSpanningTree.IsSpanningTree`.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 3
(Section 5).
-/

@[expose] public section

namespace MetaMathlibExt.FourRegularMap

open Equiv Equiv.Perm Relation MetaMathlibExt.SetoidSpanningTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Corners of a four-regular map.** The equivalence relation on darts of lying in the same cycle
of the corner permutation $\psi = \alpha \circ \mathrm{rot}$.

Source: introduced here. -/
def Map.corners (M : Map V) : Setoid (V × ZMod 4) := SameCycle.setoid M.ψ

omit [Fintype V] [DecidableEq V] in
theorem Map.gen_empty_iff (π : Perm (V × ZMod 4)) (u v : V × ZMod 4) :
    Map.gen π ∅ u v ↔ SameCycle π u v := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with h | ⟨hx, -⟩
      · exact h
      · exact absurd hx (Finset.notMem_empty _)
    | refl x => exact SameCycle.refl _ x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · exact fun h => EqvGen.rel _ _ (Or.inl h)

namespace Map.Colouring

variable {M : Map V} (K : M.Colouring)

omit [Fintype V] in
theorem R_iff_gen (S : Finset V) (x y : V × ZMod 4) :
    R M.corners K.blackLow (fun v => rot (rot (K.blackLow v))) S x y ↔
      Map.gen M.ψ (K.TB S) x y := by
  unfold R Map.gen
  have : (fun x y => M.corners x y ∨ ∃ e ∈ S, x = K.blackLow e ∧ y = rot (rot (K.blackLow e))) =
      (fun x y => SameCycle M.ψ x y ∨ (x ∈ K.TB S ∧ y = rot (rot x))) := by
    funext x y
    simp only [TB, Finset.mem_image, eq_iff_iff]
    constructor
    · rintro (h | ⟨e, he, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨e, he, rfl⟩, rfl⟩
    · rintro (h | ⟨⟨e, he, rfl⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, rfl, rfl⟩
  rw [this]

omit [Fintype V] in
theorem c_eq [Finite V] (S : Finset V) :
    c M.corners K.blackLow (fun v => rot (rot (K.blackLow v))) S =
      K.clsB (Map.gen M.ψ (K.TB S)) + K.orbW M.ψ := by
  have := Fintype.ofFinite V
  unfold c
  rw [show R M.corners K.blackLow (fun v => rot (rot (K.blackLow v))) S = Map.gen M.ψ (K.TB S) from
    Setoid.ext (K.R_iff_gen S), Setoid.numClasses_eq_add _ _ (K.invariant_gen _ K.col_ψ _),
    ← K.clsW_gen_TB S]
  rfl

/- **The black corner cycles are connected through all black pairs.** -/
theorem gen_TB_univ_of_black (hC : M.Connected) {u v : V × ZMod 4}
    (hu : K.col u = true) (hv : K.col v = true) : Map.gen M.ψ (K.TB Finset.univ) u v := by
  have hinvH := K.invariant_gen M.ψ K.col_ψ lowDarts
  have hH : M.H u v := by
    rcases M.H_or_H_α hC u v with h | h
    · exact h
    · exfalso
      have : K.col (M.α u) = true := (hinvH _ _ h).2 hv
      rw [K.col_α, hu] at this
      exact Bool.false_ne_true this
  have key : ∀ x y, M.H x y → K.col x = true → Map.gen M.ψ (K.TB Finset.univ) x y := by
    intro x y h
    induction h with
    | rel x y hxy =>
      intro hx
      rcases hxy with h | ⟨hxl, rfl⟩
      · exact EqvGen.rel _ _ (Or.inl h)
      · refine EqvGen.rel _ _ (Or.inr ⟨?_, rfl⟩)
        obtain ⟨w, j⟩ := x
        simp only [lowDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hxl
        rw [mem_TB]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := K.col_add_one w 0
        rw [zero_add] at h1
        rcases hxl with rfl | rfl
        · rw [ite_eq_left hx]
        · rw [h1] at hx
          have : K.col (w, 0) = false := by simpa using hx
          rw [this]; rfl
    | refl x => intro _; exact Setoid.refl' _ x
    | symm x y hxy ih =>
      intro hy
      exact Setoid.symm' _ (ih ((hinvH _ _ hxy).2 hy))
    | trans x y z hxy _ ih1 ih2 =>
      intro hx
      exact Setoid.trans' _ (ih1 hx) (ih2 ((hinvH _ _ hxy).1 hx))
  exact key u v hH hu

theorem clsB_gen_TB_univ (hC : M.Connected) (hP : M.IsPlane) :
    K.clsB (Map.gen M.ψ (K.TB Finset.univ)) = 1 := by
  obtain ⟨d⟩ := M.nonempty_of_isPlane hP
  exact (Setoid.numClassesOn_eq_one_iff _ _).2 ⟨⟨K.blackLow d, K.col_blackLow _⟩,
    fun u v hu hv => K.gen_TB_univ_of_black hC hu hv⟩

/-- **Single-curve states are the spanning trees of the Tait graph.** Let $K$ be a face
two-colouring of a connected plane four-regular map, and $S$ a set of vertices. The curve
permutation of the state of $S$ has exactly two orbits if and only if $S$ is a spanning tree,
among all vertices, for the corners as base partition and, as the edge of each vertex $v$, the
pair formed by the black dart $d$ among $(v, 0)$ and $(v, 1)$ and the opposite dart
$\mathrm{rot}^2(d)$.

Source: derived here, following the reduction of minimum-cost A-trails to minimum spanning
trees of the Tait graph in the proof of Theorem 3 (Section 5) of J. A. Ellis-Monaghan,
A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits
with turning costs*, arXiv:1309.4662 (2013). -/
theorem cycleQuotientCount_ρ_eq_two_iff_isSpanningTree (hC : M.Connected) (hP : M.IsPlane)
    (S : Finset V) :
    cycleQuotientCount (K.ρ S) = 2 ↔
      IsSpanningTree M.corners K.blackLow (fun v => rot (rot (K.blackLow v))) Finset.univ S := by
  rw [K.cycleQuotientCount_ρ_eq_two_iff hC hP]
  unfold IsSpanningTree IsForest
  rw [K.c_eq, K.c_eq, K.c_eq, K.clsB_gen_TB_univ hC hP]
  have h0 : K.clsB (Map.gen M.ψ (K.TB ∅)) = K.orbB M.ψ := by
    unfold clsB orbB
    rw [show K.TB ∅ = ∅ from Finset.image_empty _]
    exact Setoid.numClassesOn_eq_of_agree _ _ _ fun u v _ => Map.gen_empty_iff M.ψ u v
  rw [h0]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.subset_univ _, by omega, by omega⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨by omega, by omega⟩

end Map.Colouring

/-! ### Classes by forward steps -/

/- One forward step for the relation generated by `ψ` and the opposite pairs of `T`. -/
def Map.genStep (M : Map V) (T : Finset (V × ZMod 4)) (d e : V × ZMod 4) : Prop :=
  e = M.ψ d ∨ (e = rot (rot d) ∧ (d ∈ T ∨ rot (rot d) ∈ T))

omit [DecidableEq V] [Fintype V] in
theorem Map.reach_of_sameCycle [Finite V] (M : Map V) (T : Finset (V × ZMod 4)) {x y : V × ZMod 4}
    (h : SameCycle M.ψ x y) : ReflTransGen (M.genStep T) x y := by
  have := Fintype.ofFinite V
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]

omit [DecidableEq V] [Fintype V] in
/- **The relation generated by `ψ` and opposite pairs is reachability by forward steps.** -/
theorem Map.gen_iff_reach [Finite V] (M : Map V) (T : Finset (V × ZMod 4)) (x y : V × ZMod 4) :
    Map.gen M.ψ T x y ↔ ReflTransGen (M.genStep T) x y := by
  have := Fintype.ofFinite V
  constructor
  · intro h
    have hsymm : ∀ a b, ReflTransGen (M.genStep T) a b → ReflTransGen (M.genStep T) b a := by
      intro a b hab
      induction hab with
      | refl => exact ReflTransGen.refl
      | tail _ hst ih =>
        refine ReflTransGen.trans ?_ ih
        rcases hst with rfl | ⟨rfl, hc⟩
        · exact M.reach_of_sameCycle T (SameCycle.refl _ _ |>.apply_right).symm
        · refine ReflTransGen.single (Or.inr ⟨(rot_rot_rot_rot _).symm, ?_⟩)
          rw [rot_rot_rot_rot]
          exact hc.symm
    induction h with
    | rel a b hab =>
      rcases hab with hab | ⟨ha, rfl⟩
      · exact M.reach_of_sameCycle T hab
      · exact ReflTransGen.single (Or.inr ⟨rfl, Or.inl ha⟩)
    | refl a => exact ReflTransGen.refl
    | symm a b _ ih => exact hsymm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | tail _ hst ih =>
      refine Setoid.trans' _ ih ?_
      rcases hst with rfl | ⟨rfl, hc | hc⟩
      · exact EqvGen.rel _ _ (Or.inl (SameCycle.refl _ _).apply_right)
      · exact EqvGen.rel _ _ (Or.inr ⟨hc, rfl⟩)
      · refine Setoid.symm' _ (EqvGen.rel _ _ (Or.inr ⟨hc, ?_⟩))
        exact (rot_rot_rot_rot _).symm

end MetaMathlibExt.FourRegularMap
