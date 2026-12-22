/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.PLAmbientIsotopy

/-!
# Polygonal arcs in Euclidean three-space

This file develops closed-edge path sets and endpoint-aware arc composition for polygonal paths.
Closed parameters are used while gluing path pieces, and the final knot theorem returns to half-open
cyclic edges.
-/

@[expose] public section

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

namespace MathlibExt.Topology.PolygonalArc

/-- The zeroth coordinate of a point constructed by `BraidClosure.mkR3`.

Source: derived here. -/
@[simp] theorem mkR3_apply_zero (x y z : ℝ) : BraidClosure.mkR3 x y z 0 = x := by
  simp [BraidClosure.mkR3, PiLp.toLp_apply]

/-- The first coordinate of a point constructed by `BraidClosure.mkR3`.

Source: derived here. -/
@[simp] theorem mkR3_apply_one (x y z : ℝ) : BraidClosure.mkR3 x y z 1 = y := by
  simp [BraidClosure.mkR3, PiLp.toLp_apply]

/-- The second coordinate of a point constructed by `BraidClosure.mkR3`.

Source: derived here. -/
@[simp] theorem mkR3_apply_two (x y z : ℝ) : BraidClosure.mkR3 x y z 2 = z := by
  simp [BraidClosure.mkR3, PiLp.toLp_apply]

/-- A coordinate of an affine line segment is the affine combination of the endpoint coordinates.

Source: derived here. -/
theorem coord_lineMap (k : Fin 3) (p q : R3) (u : ℝ) :
    (AffineMap.lineMap p q u) k = (1 - u) * p k + u * q k := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- A point of three-space is determined by its three coordinates.

Source: derived here. -/
theorem eq_mkR3_of_coords {p : R3} {x y z : ℝ} (hx : p 0 = x) (hy : p 1 = y) (hz : p 2 = z) :
    p = BraidClosure.mkR3 x y z := by
  ext i
  fin_cases i
  · simpa [BraidClosure.mkR3, PiLp.toLp_apply] using hx
  · simpa [BraidClosure.mkR3, PiLp.toLp_apply] using hy
  · simpa [BraidClosure.mkR3, PiLp.toLp_apply] using hz

/-- A coordinate difference is affine along an affine line segment.

Source: derived here. -/
theorem affine_sub (a b : Fin 3) (p q : R3) (u : ℝ) :
    (AffineMap.lineMap p q u) a - (AffineMap.lineMap p q u) b =
      (1 - u) * (p a - p b) + u * (q a - q b) := by
  rw [coord_lineMap, coord_lineMap]
  ring

/-- A coordinate sum is affine along an affine line segment.

Source: derived here. -/
theorem affine_add (a b : Fin 3) (p q : R3) (u : ℝ) :
    (AffineMap.lineMap p q u) a + (AffineMap.lineMap p q u) b =
      (1 - u) * (p a + p b) + u * (q a + q b) := by
  rw [coord_lineMap, coord_lineMap]
  ring

/-- Closed edge points of a vertex path.

Source: derived here. -/
def pathSet (vs : List R3) : Set R3 :=
  {p | ∃ i, ∃ hi : i + 1 < vs.length, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    p = AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u}

/-- A path is an arc when its parametrization is injective on closed edge parameters.

Source: derived here. -/
def IsArc (vs : List R3) : Prop :=
  ∀ i j (hi : i + 1 < vs.length) (hj : j + 1 < vs.length) (u v : ℝ),
    u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
    AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u =
      AffineMap.lineMap (vs[j]'(by omega)) vs[j + 1] v →
    (i : ℝ) + u = j + v

theorem param_eq_cases {i j : ℕ} {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (h : (i : ℝ) + u = j + v) :
    (i = j ∧ u = v) ∨ (j = i + 1 ∧ u = 1 ∧ v = 0) ∨ (i = j + 1 ∧ u = 0 ∧ v = 1) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hu1 : u = 1 := by linarith [hu.2, hv.1]
    have hv0 : v = 0 := by linarith [hu.2, hv.1]
    have hj : (j : ℝ) = i + 1 := by linarith
    right; left
    exact ⟨by exact_mod_cast hj, hu1, hv0⟩
  · left; exact ⟨rfl, by linarith⟩
  · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    have hu0 : u = 0 := by linarith [hu.1, hv.2]
    have hv1 : v = 1 := by linarith [hu.1, hv.2]
    have hi : (i : ℝ) = j + 1 := by linarith
    right; right
    exact ⟨by exact_mod_cast hi, hu0, hv1⟩

/-- Equal closed parameters give equal points.

Source: derived here. -/
theorem lineMap_eq_of_param_eq {vs : List R3} {i j : ℕ} (hi : i + 1 < vs.length)
    (hj : j + 1 < vs.length) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (h : (i : ℝ) + u = j + v) :
    AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u =
      AffineMap.lineMap (vs[j]'(by omega)) vs[j + 1] v := by
  rcases param_eq_cases hu hv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · simp
  · simp

/-- Along a path strictly monotone for an edge-affine functional, equal values have equal
closed parameters.

Source: derived here. -/
theorem param_eq_of_strictMono {vs : List R3} (φ : R3 → ℝ)
    (hφ : ∀ (p q : R3) (u : ℝ), φ (AffineMap.lineMap p q u) = (1 - u) * φ p + u * φ q)
    (hchain : vs.IsChain (fun p q => φ p < φ q))
    {i j : ℕ} (hi : i + 1 < vs.length) (hj : j + 1 < vs.length) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (h : φ (AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u) =
      φ (AffineMap.lineMap (vs[j]'(by omega)) vs[j + 1] v)) :
    (i : ℝ) + u = j + v := by
  have hadj : ∀ k (hk : k + 1 < vs.length), φ (vs[k]'(by omega)) < φ vs[k + 1] := by
    rw [List.isChain_iff_getElem] at hchain
    exact hchain
  have hpw := hchain.pairwise
  rw [List.pairwise_iff_getElem] at hpw
  have hle : ∀ a b (ha : a < vs.length) (hb : b < vs.length), a ≤ b →
      φ (vs[a]'ha) ≤ φ (vs[b]'hb) := by
    intro a b ha hb hab
    rcases hab.lt_or_eq with hab | rfl
    · exact (hpw a b ha hb hab).le
    · exact le_rfl
  rw [hφ, hφ] at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := hadj i hi
    have h2 := hadj j hj
    have h3 := hle (i + 1) j hi (by omega) (by omega)
    have hu1 : u = 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    subst hu1
    have hv0 : v = 0 := by nlinarith [hv.1, hv.2]
    subst hv0
    have hji : j = i + 1 := by
      by_contra hne
      have := hpw (i + 1) j hi (by omega) (by omega)
      linarith
    subst hji
    push_cast
    ring
  · have h1 := hadj i hi
    have : (u - v) * (φ vs[i + 1] - φ (vs[i]'(by omega))) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  · have h1 := hadj i hi
    have h2 := hadj j hj
    have h3 := hle (j + 1) i hj (by omega) (by omega)
    have hv1 : v = 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    subst hv1
    have hu0 : u = 0 := by nlinarith [hu.1, hu.2]
    subst hu0
    have hij' : i = j + 1 := by
      by_contra hne
      have := hpw (j + 1) i hj (by omega) (by omega)
      linarith
    subst hij'
    push_cast
    ring

/-- A path strictly monotone for an edge-affine functional is an arc.

Source: derived here. -/
theorem isArc_of_strictMono {vs : List R3} (φ : R3 → ℝ)
    (hφ : ∀ (p q : R3) (u : ℝ), φ (AffineMap.lineMap p q u) = (1 - u) * φ p + u * φ q)
    (hchain : vs.IsChain (fun p q => φ p < φ q)) : IsArc vs := by
  intro i j hi hj u v hu hv h
  exact param_eq_of_strictMono φ hφ hchain hi hj hu hv (congrArg φ h)

/-- On a strictly monotone path, a point is determined by its functional value.

Source: derived here. -/
theorem eq_of_strictMono {vs : List R3} (φ : R3 → ℝ)
    (hφ : ∀ (p q : R3) (u : ℝ), φ (AffineMap.lineMap p q u) = (1 - u) * φ p + u * φ q)
    (hchain : vs.IsChain (fun p q => φ p < φ q)) {p q : R3}
    (hp : p ∈ pathSet vs) (hq : q ∈ pathSet vs) (h : φ p = φ q) : p = q := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  obtain ⟨j, hj, v, hv, rfl⟩ := hq
  exact lineMap_eq_of_param_eq hi hj hu hv (param_eq_of_strictMono φ hφ hchain hi hj hu hv h)

/-- Arcs have unique half-open edge parameters.

Source: derived here. -/
theorem IsArc.halfOpen {vs : List R3} (h : IsArc vs) {i j : ℕ} (hi : i + 1 < vs.length)
    (hj : j + 1 < vs.length) {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (heq : AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u =
      AffineMap.lineMap (vs[j]'(by omega)) vs[j + 1] v) : i = j ∧ u = v := by
  have hp := h i j hi hj u v ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ heq
  rcases param_eq_cases ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ hp with h0 | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
  · exact h0
  · exact absurd h1 hu.2.ne
  · exact absurd h1 hv.2.ne

/-- A vertex of an arc has a unique closed parameter.

Source: derived here. -/
theorem IsArc.param_eq_of_eq_getElem {vs : List R3} (h : IsArc vs) {i : ℕ}
    (hi : i + 1 < vs.length) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hk : k < vs.length)
    (heq : AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u = vs[k]) : (i : ℝ) + u = k := by
  by_cases hk1 : k + 1 < vs.length
  · have hv : vs[k] = AffineMap.lineMap vs[k] (vs[k + 1]'hk1) (0 : ℝ) := by simp
    have := h i k hi hk1 u 0 hu ⟨le_rfl, zero_le_one⟩ (heq.trans hv)
    simpa using this
  · have hk0 : k = (k - 1) + 1 := by omega
    have hv : vs[k] = AffineMap.lineMap (vs[k - 1]'(by omega)) (vs[k - 1 + 1]'(by omega))
        (1 : ℝ) := by
      rw [AffineMap.lineMap_apply_one]
      exact getElem_congr_idx hk0
    have := h i (k - 1) hi (by omega) u 1 hu ⟨zero_le_one, le_rfl⟩ (heq.trans hv)
    have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    linarith

/-- Reversal preserves arcs.

Source: derived here. -/
theorem IsArc.reverse {vs : List R3} (h : IsArc vs) : IsArc vs.reverse := by
  intro i j hi hj u v hu hv heq
  simp only [List.length_reverse] at hi hj
  have key : ∀ k (hk : k + 1 < vs.length) (w : ℝ),
      AffineMap.lineMap (vs.reverse[k]'(by simp; omega)) (vs.reverse[k + 1]'(by simp; omega)) w =
        AffineMap.lineMap (vs[vs.length - 2 - k]'(by omega))
          (vs[vs.length - 2 - k + 1]'(by omega)) (1 - w) := by
    intro k hk w
    rw [List.getElem_reverse, List.getElem_reverse, AffineMap.lineMap_apply_one_sub]
    rw [getElem_congr_idx (show vs.length - 1 - k = vs.length - 2 - k + 1 by omega),
      getElem_congr_idx (show vs.length - 1 - (k + 1) = vs.length - 2 - k by omega)]
  rw [key i hi u, key j hj v] at heq
  have hp := h _ _ (by omega) (by omega) (1 - u) (1 - v)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩ heq
  have ci : ((vs.length - 2 - i : ℕ) : ℝ) = vs.length - 2 - i := by
    have : vs.length - 2 - i + i + 2 = vs.length := by omega
    have hc : ((vs.length - 2 - i : ℕ) : ℝ) + i + 2 = vs.length := by exact_mod_cast this
    linarith
  have cj : ((vs.length - 2 - j : ℕ) : ℝ) = vs.length - 2 - j := by
    have : vs.length - 2 - j + j + 2 = vs.length := by omega
    have hc : ((vs.length - 2 - j : ℕ) : ℝ) + j + 2 = vs.length := by exact_mod_cast this
    linarith
  rw [ci, cj] at hp
  linarith

/-- An injective edge-affine map preserves arcs.

Source: derived here. -/
theorem IsArc.map {vs : List R3} (h : IsArc vs) {f : R3 → R3} (hf : Function.Injective f)
    (hline : ∀ (p q : R3) (u : ℝ),
      f (AffineMap.lineMap p q u) = AffineMap.lineMap (f p) (f q) u) :
    IsArc (vs.map f) := by
  intro i j hi hj u v hu hv heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map, ← hline] at heq
  exact h i j hi hj u v hu hv (hf heq)

theorem mem_pathSet_map {vs : List R3} {f : R3 → R3}
    (hline : ∀ (p q : R3) (u : ℝ),
      f (AffineMap.lineMap p q u) = AffineMap.lineMap (f p) (f q) u)
    {p : R3} (hp : p ∈ pathSet (vs.map f)) : ∃ q ∈ pathSet vs, p = f q := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  simp only [List.length_map] at hi
  refine ⟨AffineMap.lineMap vs[i] vs[i + 1] u, ⟨i, hi, u, hu, rfl⟩, ?_⟩
  simp [hline]

theorem mem_pathSet_reverse {vs : List R3} {p : R3} (hp : p ∈ pathSet vs.reverse) :
    p ∈ pathSet vs := by
  obtain ⟨k, hk, w, hw, rfl⟩ := hp
  simp only [List.length_reverse] at hk
  refine ⟨vs.length - 2 - k, by omega, 1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
  rw [List.getElem_reverse, List.getElem_reverse, AffineMap.lineMap_apply_one_sub]
  rw [getElem_congr_idx (show vs.length - 1 - k = vs.length - 2 - k + 1 by omega),
    getElem_congr_idx (show vs.length - 1 - (k + 1) = vs.length - 2 - k by omega)]

/-- Edges of `A ++ B.tail` are edges of `A` or of `B` when `A` ends where `B` starts.

Source: derived here. -/
theorem edge_append_tail {A B : List R3} (hA : 0 < A.length) (hB : 0 < B.length)
    (hjoin : A[A.length - 1] = B[0]) {k : ℕ} (hk : k + 1 < (A ++ B.tail).length) (u : ℝ) :
    (∃ hk' : k + 1 < A.length,
      AffineMap.lineMap ((A ++ B.tail)[k]'(by omega)) (A ++ B.tail)[k + 1] u =
        AffineMap.lineMap (A[k]'(by omega)) A[k + 1] u) ∨
    (∃ (_ : A.length - 1 ≤ k) (hk' : k - (A.length - 1) + 1 < B.length),
      AffineMap.lineMap ((A ++ B.tail)[k]'(by omega)) (A ++ B.tail)[k + 1] u =
        AffineMap.lineMap (B[k - (A.length - 1)]'(by omega)) B[k - (A.length - 1) + 1] u) := by
  simp only [List.length_append, List.length_tail] at hk
  by_cases hkA : k + 1 < A.length
  · left
    refine ⟨hkA, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left hkA]
  · right
    refine ⟨by omega, by omega, ?_⟩
    have hsnd : (A ++ B.tail)[k + 1]'(by simp; omega) = B[k - (A.length - 1) + 1]'(by omega) := by
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      exact getElem_congr_idx (by omega)
    have hfst : (A ++ B.tail)[k]'(by simp; omega) = B[k - (A.length - 1)]'(by omega) := by
      by_cases hke : k = A.length - 1
      · subst hke
        rw [List.getElem_append_left (by omega), hjoin]
        exact getElem_congr_idx (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_tail]
        exact getElem_congr_idx (by omega)
    rw [hfst, hsnd]

theorem lineMap_mem_pathSet {vs : List R3} {i : ℕ} (hi : i + 1 < vs.length) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap (vs[i]'(by omega)) vs[i + 1] u ∈ pathSet vs := ⟨i, hi, u, hu, rfl⟩

/-- Two arcs meeting only at their common junction glue to an arc.

Source: derived here. -/
theorem IsArc.append_tail {A B : List R3} (hA : IsArc A) (hB : IsArc B)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (hjoin : A[A.length - 1] = B[0])
    (hmeet : ∀ p ∈ pathSet A, p ∈ pathSet B → p = B[0]) : IsArc (A ++ B.tail) := by
  intro i j hi hj u v hu hv heq
  have hBpos : 0 < B.length := by omega
  have hApos : 0 < A.length := by omega
  have hcA : ((A.length - 1 : ℕ) : ℝ) = A.length - 1 := by
    have : A.length - 1 + 1 = A.length := by omega
    have hc : ((A.length - 1 : ℕ) : ℝ) + 1 = A.length := by exact_mod_cast this
    linarith
  rcases edge_append_tail hApos hBpos hjoin hi u with ⟨hi', hiu⟩ | ⟨hi0, hi', hiu⟩ <;>
    rcases edge_append_tail hApos hBpos hjoin hj v with ⟨hj', hjv⟩ | ⟨hj0, hj', hjv⟩ <;>
    rw [hiu, hjv] at heq
  · exact hA i j hi' hj' u v hu hv heq
  · have hpB : AffineMap.lineMap (A[i]'(by omega)) A[i + 1] u = B[0] :=
      hmeet _ (lineMap_mem_pathSet hi' hu) (heq ▸ lineMap_mem_pathSet hj' hv)
    have h1 := hA.param_eq_of_eq_getElem hi' hu (k := A.length - 1) (by omega)
      (hpB.trans hjoin.symm)
    have h2 := hB.param_eq_of_eq_getElem hj' hv (k := 0) hBpos (heq.symm.trans hpB)
    have cj : ((j - (A.length - 1) : ℕ) : ℝ) = j - (A.length - 1 : ℕ) := by
      have : j - (A.length - 1) + (A.length - 1) = j := by omega
      have hc : ((j - (A.length - 1) : ℕ) : ℝ) + ((A.length - 1 : ℕ) : ℝ) = j := by
        exact_mod_cast this
      linarith
    rw [cj] at h2
    push_cast at h1 h2 ⊢
    linarith
  · have hpB : AffineMap.lineMap (A[j]'(by omega)) A[j + 1] v = B[0] :=
      hmeet _ (lineMap_mem_pathSet hj' hv) (heq ▸ lineMap_mem_pathSet hi' hu)
    have h1 := hA.param_eq_of_eq_getElem hj' hv (k := A.length - 1) (by omega)
      (hpB.trans hjoin.symm)
    have h2 := hB.param_eq_of_eq_getElem hi' hu (k := 0) hBpos (heq.trans hpB)
    have ci : ((i - (A.length - 1) : ℕ) : ℝ) = i - (A.length - 1 : ℕ) := by
      have : i - (A.length - 1) + (A.length - 1) = i := by omega
      have hc : ((i - (A.length - 1) : ℕ) : ℝ) + ((A.length - 1 : ℕ) : ℝ) = i := by
        exact_mod_cast this
      linarith
    rw [ci] at h2
    push_cast at h1 h2 ⊢
    linarith
  · have h := hB _ _ hi' hj' u v hu hv heq
    have ci : ((i - (A.length - 1) : ℕ) : ℝ) = i - (A.length - 1 : ℕ) := by
      have : i - (A.length - 1) + (A.length - 1) = i := by omega
      have hc : ((i - (A.length - 1) : ℕ) : ℝ) + ((A.length - 1 : ℕ) : ℝ) = i := by
        exact_mod_cast this
      linarith
    have cj : ((j - (A.length - 1) : ℕ) : ℝ) = j - (A.length - 1 : ℕ) := by
      have : j - (A.length - 1) + (A.length - 1) = j := by omega
      have hc : ((j - (A.length - 1) : ℕ) : ℝ) + ((A.length - 1 : ℕ) : ℝ) = j := by
        exact_mod_cast this
      linarith
    rw [ci, cj] at h
    linarith

/-- A closed path made of two arcs that meet only at their two shared endpoints has unique
half-open edge parameters.

Source: derived here. -/
theorem halfOpen_append_tail_of_arcs {P Q : List R3} (hP : IsArc P) (hQ : IsArc Q)
    (hP2 : 2 ≤ P.length) (hQ2 : 2 ≤ Q.length) (hjoin : P[P.length - 1] = Q[0])
    (hclose : Q[Q.length - 1] = P[0])
    (hmeet : ∀ p ∈ pathSet P, p ∈ pathSet Q → p = P[0] ∨ p = Q[0])
    {i j : ℕ} (hi : i + 1 < (P ++ Q.tail).length) (hj : j + 1 < (P ++ Q.tail).length)
    {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (heq : AffineMap.lineMap ((P ++ Q.tail)[i]'(by omega)) (P ++ Q.tail)[i + 1] u =
      AffineMap.lineMap ((P ++ Q.tail)[j]'(by omega)) (P ++ Q.tail)[j + 1] v) :
    i = j ∧ u = v := by
  have hQpos : 0 < Q.length := by omega
  have hPpos : 0 < P.length := by omega
  have huc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hvc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  -- A half-open point on an edge of `P` is never the last vertex of `P`.
  have notLastP : ∀ {k : ℕ} (hk : k + 1 < P.length) {w : ℝ}, w ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap (P[k]'(by omega)) P[k + 1] w ≠ Q[0] := by
    intro k hk w hw hp
    have h1 := hP.param_eq_of_eq_getElem hk ⟨hw.1, hw.2.le⟩ (k := P.length - 1) (by omega)
      (hp.trans hjoin.symm)
    have hc : ((k + 1 : ℕ) : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ P.length - 1)
    push_cast at hc
    linarith [hw.2]
  -- A half-open point on an edge of `Q` is never the last vertex of `Q`.
  have notLastQ : ∀ {k : ℕ} (hk : k + 1 < Q.length) {w : ℝ}, w ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap (Q[k]'(by omega)) Q[k + 1] w ≠ P[0] := by
    intro k hk w hw hp
    have h1 := hQ.param_eq_of_eq_getElem hk ⟨hw.1, hw.2.le⟩ (k := Q.length - 1) (by omega)
      (hp.trans hclose.symm)
    have hc : ((k + 1 : ℕ) : ℝ) ≤ ((Q.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ Q.length - 1)
    push_cast at hc
    linarith [hw.2]
  rcases edge_append_tail hPpos hQpos hjoin hi u with ⟨hi', hiu⟩ | ⟨hi0, hi', hiu⟩ <;>
    rcases edge_append_tail hPpos hQpos hjoin hj v with ⟨hj', hjv⟩ | ⟨hj0, hj', hjv⟩ <;>
    rw [hiu, hjv] at heq
  · exact hP.halfOpen hi' hj' hu hv heq
  · exfalso
    rcases hmeet _ (lineMap_mem_pathSet hi' huc) (heq ▸ lineMap_mem_pathSet hj' hvc) with
      hp | hp
    · exact notLastQ hj' hv (heq.symm.trans hp)
    · exact notLastP hi' hu hp
  · exfalso
    rcases hmeet _ (lineMap_mem_pathSet hj' hvc) (heq ▸ lineMap_mem_pathSet hi' huc) with
      hp | hp
    · exact notLastQ hi' hu (heq.trans hp)
    · exact notLastP hj' hv hp
  · obtain ⟨hij, huv⟩ := hQ.halfOpen hi' hj' hu hv heq
    exact ⟨by omega, huv⟩

/-- The cyclic successor of a vertex is the next vertex of the closed path.

Source: derived here. -/
theorem get_nextIndex_eq {vs : List R3} (hpos : 0 < vs.length) (i : Fin vs.length) :
    vs.get (nextIndex vs i) = (vs ++ [vs[0]])[i.val + 1]'(by simp) := by
  by_cases hi : i.val + 1 < vs.length
  · rw [List.getElem_append_left hi]
    simp [nextIndex, Nat.mod_eq_of_lt hi, List.get_eq_getElem]
  · have hie : i.val + 1 = vs.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp [nextIndex, hie, List.get_eq_getElem]

/-- A PL knot is simple once its closed path has unique half-open edge parameters.

Source: derived here. -/
theorem isSimple_of_closedPath (K : PLKnot)
    (h : ∀ {i j : ℕ}
      (hi : i + 1 < (K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)]).length)
      (hj : j + 1 < (K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)]).length)
      {u v : ℝ}, u ∈ Set.Ico (0 : ℝ) 1 → v ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap
          ((K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)])[i]'(by omega))
          (K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)])[i + 1] u =
        AffineMap.lineMap
          ((K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)])[j]'(by omega))
          (K.vertices ++ [K.vertices[0]'(by have := K.three_le; omega)])[j + 1] v →
      i = j ∧ u = v) : K.IsSimple := by
  have hpos : 0 < K.vertices.length := by have := K.three_le; omega
  apply PLKnot.isSimple_of_edge_parameters_eq
  intro i j u v hu hv heq
  have hget : ∀ k : Fin K.vertices.length, K.vertices.get k =
      (K.vertices ++ [K.vertices[0]])[k.val]'(by simp) := by
    intro k
    rw [List.getElem_append_left k.isLt]
    rfl
  rw [hget i, hget j, get_nextIndex_eq hpos i, get_nextIndex_eq hpos j] at heq
  obtain ⟨hij, huv⟩ := h (by simp) (by simp) hu hv heq
  exact ⟨Fin.ext hij, huv⟩

/-- A functional bounded below on all vertices is bounded below on every closed edge.

Source: derived here. -/
theorem le_on_pathSet {vs : List R3} (φ : R3 → ℝ)
    (hφ : ∀ (p q : R3) (u : ℝ), φ (AffineMap.lineMap p q u) = (1 - u) * φ p + u * φ q)
    {c : ℝ} (h : ∀ p ∈ vs, c ≤ φ p) {p : R3} (hp : p ∈ pathSet vs) : c ≤ φ p := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  rw [hφ]
  have h1 := h _ (List.getElem_mem (show i < vs.length by omega))
  have h2 := h _ (List.getElem_mem hi)
  nlinarith [hu.1, hu.2]

/-- A functional bounded above on all vertices is bounded above on every closed edge.

Source: derived here. -/
theorem ge_on_pathSet {vs : List R3} (φ : R3 → ℝ)
    (hφ : ∀ (p q : R3) (u : ℝ), φ (AffineMap.lineMap p q u) = (1 - u) * φ p + u * φ q)
    {c : ℝ} (h : ∀ p ∈ vs, φ p ≤ c) {p : R3} (hp : p ∈ pathSet vs) : φ p ≤ c := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  rw [hφ]
  have h1 := h _ (List.getElem_mem (show i < vs.length by omega))
  have h2 := h _ (List.getElem_mem hi)
  nlinarith [hu.1, hu.2]

/-- Edgewise chain facts give pointwise facts on every closed edge.

Source: derived here. -/
theorem pathSet_of_isChain {vs : List R3} {r : R3 → R3 → Prop} (hchain : vs.IsChain r)
    {P : R3 → Prop} (hP : ∀ p q, r p q → ∀ u ∈ Set.Icc (0 : ℝ) 1, P (AffineMap.lineMap p q u))
    {p : R3} (hp : p ∈ pathSet vs) : P p := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  rw [List.isChain_iff_getElem] at hchain
  exact hP _ _ (hchain i hi) u hu

/-- Closed edge points of a glued path lie on one of the two pieces.

Source: derived here. -/
theorem pathSet_append_tail {A B : List R3} (hA : 0 < A.length) (hB : 0 < B.length)
    (hjoin : A[A.length - 1] = B[0]) {p : R3} (hp : p ∈ pathSet (A ++ B.tail)) :
    p ∈ pathSet A ∨ p ∈ pathSet B := by
  obtain ⟨k, hk, u, hu, rfl⟩ := hp
  rcases edge_append_tail hA hB hjoin hk u with ⟨hk', h⟩ | ⟨_, hk', h⟩
  · exact Or.inl (h ▸ lineMap_mem_pathSet hk' hu)
  · exact Or.inr (h ▸ lineMap_mem_pathSet hk' hu)

/-- The last vertex of a path with an edge is a closed edge point.

Source: derived here. -/
theorem getLast_mem_pathSet {vs : List R3} (h : 2 ≤ vs.length) :
    vs[vs.length - 1] ∈ pathSet vs := by
  refine ⟨vs.length - 2, by omega, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [AffineMap.lineMap_apply_one]
  exact getElem_congr_idx (by omega)

/-- The first vertex of a path with an edge is a closed edge point.

Source: derived here. -/
theorem getElem_zero_mem_pathSet {vs : List R3} (h : 2 ≤ vs.length) :
    vs[0] ∈ pathSet vs :=
  ⟨0, by omega, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

end MathlibExt.Topology.PolygonalArc
