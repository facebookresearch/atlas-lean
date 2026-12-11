/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapDiameter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A variant of Reingold's transformation

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Article 17, Section 3,
turns a regular graph into an expander on each connected component by logarithmically many
levels of `G_i = (G_{i-1} ⓩ H)^8` with a `(D^16, D, 1/2)`-graph `H` (Definition 3.1, Lemmas 3.2
and 3.3). This file uses instead the recursion `G_{i+1} = (G_i)² ⓩ H` of O. Reingold, S. Vadhan
and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders*,
Ann. of Math. 155 (2002) 157-187, Section 1.2 (`zigzagFamily`), started from an arbitrary graph
`G₀` instead of `H²`, with a `(|L|⁴, |L|, μ)`-graph `H`, `μ ≤ 1/16`.

For `G₀ : RotationMap V (L × L)`, `H : RotationMap K L` and a bijection
`e : (L × L) × (L × L) ≃ K`, `reingoldFamily G₀ H e t` is the rotation map on
`ReingoldVertex V K t = (…(V × K) × …) × K` (`t` factors `K`) given by
`G_0 = G₀`, `G_{t+1} = ((G_t)².relabel e) ⓩ H`, with labels `L × L` at every level.

* `exists_walkEnd_base`: a walk in `G_t` projects to a walk in `G₀` between the base vertices
  (`ReingoldVertex.base`), so `G_t` never joins vertices over different components of `G₀`.
* `IsHom` (rotation maps related by a vertex map that commutes with the rotations) is preserved by
  squaring, relabelling and the zig-zag product, hence by the whole family
  (`isHom_reingoldFamily`); walks are mapped label by label (`IsHom.walkEnd`). The inclusion of a
  set of vertices closed under the rotation map (such as a connected component) is such a map, so
  walks transfer from the family built on that set to the family built on `G₀`; compare
  Reingold's Lemma 3.3 (the transformation acts on each connected component separately).
* `heq_reingoldFamily_square`: started from `H²`, the family is `zigzagFamily H e`, on the vertex
  types `ReingoldVertex K K t = ZigZagFamilyVertex K t`.
* `isNDLambdaGraph_reingoldFamily_gap`: if `H` is a `(|K|, |L|, μ)`-graph with `μ ≤ 1/16` and
  `G₀` has spectral gap `g ≥ 0`, then `G_t` has spectral gap at least `min (1/2, (6/5)^t g)`;
  `isNDLambdaGraph_reingoldFamily_half`: if `g ≥ 1 / N`, then `G_t` is a `(·, ·, 1/2)`-graph for
  every `t ≥ 4 ⌈log₂ N⌉`.
* `exists_walkEnd_reingoldFamily`: if `G₀` has a loop at every vertex, then any two vertices of a
  component of `G₀` are joined in `G_t`, for `t ≥ 4 ⌈log₂ (2 |L|² |V|²)⌉`, by walks of every length
  `m` with `|V| |K|^t < 2^m`, between the vertices whose components in `K` are all equal.

The gap recursion is this file's own: one level maps a spectral gap `γ ≤ 1/2` to at least
`γ (2 - γ)(1 - μ)² ≥ (6/5) γ`, by squaring and the spectral-gap form `IsNDLambdaGraph.zigzag_gap`
of the zig-zag theorem. Reingold's Lemma 3.2 instead shows `λ(G_i) ≤ max(λ(G_{i-1})², 1/2)` for his
eighth powers.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RotationMap

universe u

variable {V V' K L L' : Type*}

/-! ### Morphisms of rotation maps -/

/-- **Morphism of rotation maps.** A map `f` from the vertices of `G'` to those of `G` is a
morphism when following any label from `f v` in `G` leads to `f w` with the label `j`, where
`(w, j)` is the result of following the same label from `v` in `G'`. -/
def IsHom (G' : RotationMap V' L) (G : RotationMap V L) (f : V' → V) : Prop :=
  ∀ v l, G.rot (f v, l) = (f (G'.rot (v, l)).1, (G'.rot (v, l)).2)

variable {G' : RotationMap V' L} {G : RotationMap V L} {f : V' → V}

/-- **Morphisms map walks.** The image of the end of a walk is the end of the walk with the same
labels from the image of the start. -/
theorem IsHom.walkEnd (h : IsHom G' G f) (u : V') (ls : List L) :
    G.walkEnd (f u) ls = f (G'.walkEnd u ls) := by
  induction ls generalizing u with
  | nil => rfl
  | cons l ls ih =>
    rw [walkEnd_cons, walkEnd_cons, h, ih]

/-- **Morphisms commute with squaring.** -/
theorem IsHom.square (h : IsHom G' G f) : IsHom G'.square G.square f := by
  rintro v ⟨i, j⟩
  have h1 := h v i
  have h2 := h (G'.rot (v, i)).1 j
  simp [RotationMap.square, h1, h2]

/-- **Morphisms commute with relabelling.** -/
theorem IsHom.relabel (h : IsHom G' G f) (e : L ≃ L') : IsHom (G'.relabel e) (G.relabel e) f := by
  intro v l
  have h1 := h v (e.symm l)
  simp [RotationMap.relabel, h1]

/-- **Morphisms commute with the zig-zag product.** -/
theorem IsHom.zigzag {G' : RotationMap V' K} {G : RotationMap V K} {f : V' → V} (h : IsHom G' G f)
    (H : RotationMap K L) : IsHom (G'.zigzag H) (G.zigzag H) (Prod.map f id) := by
  rintro ⟨v, k⟩ ⟨i, j⟩
  have h1 := h v (H.rot (k, i)).1
  simp [RotationMap.zigzag, h1]

/-! ### The family -/

section Family

variable {V V' K : Type u}

/-- **Vertex types of the family.** `ReingoldVertex V K t` is `V` for `t = 0` and
`ReingoldVertex V K t × K` for `t + 1`: a vertex of `V` followed by `t` vertices of `K`. -/
def ReingoldVertex (V K : Type u) : ℕ → Type u
  | 0 => V
  | t + 1 => ReingoldVertex V K t × K

/-- The finite-type structure on the vertex types of the family. -/
instance ReingoldVertex.instFintype [Fintype V] [Fintype K] :
    ∀ t, Fintype (ReingoldVertex V K t)
  | 0 => inferInstanceAs (Fintype V)
  | t + 1 => @instFintypeProd _ _ (ReingoldVertex.instFintype t) _

/-- Decidable equality on the vertex types of the family. -/
instance ReingoldVertex.instDecidableEq [DecidableEq V] [DecidableEq K] :
    ∀ t, DecidableEq (ReingoldVertex V K t)
  | 0 => inferInstanceAs (DecidableEq V)
  | t + 1 => @instDecidableEqProd _ _ (ReingoldVertex.instDecidableEq t) _

/-- **Base vertex.** The coordinate in `V` of a vertex of `ReingoldVertex V K t`. -/
def ReingoldVertex.base : (t : ℕ) → ReingoldVertex V K t → V
  | 0, v => v
  | t + 1, x => ReingoldVertex.base t x.1

/-- **Maps of base vertices.** A map `f : V' → V` applied to the base coordinate of a vertex of
`ReingoldVertex V' K t`, the coordinates in `K` kept. -/
def ReingoldVertex.map (f : V' → V) : (t : ℕ) → ReingoldVertex V' K t → ReingoldVertex V K t
  | 0, v => f v
  | t + 1, x => Prod.map (ReingoldVertex.map f t) id x

/-- **Vertex with constant digits.** The vertex of `ReingoldVertex V K t` with base `v` and every
coordinate in `K` equal to `k`. -/
def ReingoldVertex.mk (v : V) (k : K) : (t : ℕ) → ReingoldVertex V K t
  | 0 => v
  | t + 1 => (ReingoldVertex.mk v k t, k)

@[simp]
theorem ReingoldVertex.base_mk (v : V) (k : K) (t : ℕ) :
    ReingoldVertex.base t (ReingoldVertex.mk v k t) = v := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

@[simp]
theorem ReingoldVertex.map_mk (f : V' → V) (v : V') (k : K) (t : ℕ) :
    ReingoldVertex.map f t (ReingoldVertex.mk v k t) = ReingoldVertex.mk (f v) k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (ReingoldVertex.map f t (ReingoldVertex.mk v k t), k) = _
    rw [ih]
    rfl

/-- **Number of vertices of the family.** -/
theorem card_reingoldVertex [Fintype V] [Fintype K] (t : ℕ) :
    Fintype.card (ReingoldVertex V K t) = Fintype.card V * Fintype.card K ^ t := by
  induction t with
  | zero => simp only [pow_zero, mul_one]; rfl
  | succ t ih =>
    change Fintype.card (ReingoldVertex V K t × K) = _
    rw [Fintype.card_prod, ih]
    ring

/-- **A variant of Reingold's transformation.** For a rotation map `G₀` on `V` with labels
`L × L`, a rotation map `H` on `K` with labels `L` and a bijection `e : (L × L) × (L × L) ≃ K`, the
rotation maps `G_0 = G₀` and `G_{t+1} = ((G_t)².relabel e) ⓩ H` on `ReingoldVertex V K t`, each with
labels `L × L`: the recursion of O. Reingold, S. Vadhan and A. Wigderson, Ann. of Math. 155 (2002),
Section 1.2 (`zigzagFamily`, which starts from `G₀ = H²`), started from an arbitrary `G₀` (compare
O. Reingold, J. ACM 55 (2008), Article 17, Definition 3.1, which iterates `(G ⓩ H)^8`). -/
def reingoldFamily (G₀ : RotationMap V (L × L)) (H : RotationMap K L)
    (e : (L × L) × (L × L) ≃ K) : (t : ℕ) → RotationMap (ReingoldVertex V K t) (L × L)
  | 0 => G₀
  | t + 1 => ((reingoldFamily G₀ H e t).square.relabel e).zigzag H

/-- **The vertex types of the zig-zag family.** `ReingoldVertex K K t` and
`ZigZagFamilyVertex K t` are the same type: `K` followed by `t` further factors `K`. -/
theorem reingoldVertex_eq_zigzagFamilyVertex (K : Type u) (t : ℕ) :
    ReingoldVertex K K t = ZigZagFamilyVertex K t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· × K) ih

/-- **The zig-zag family is the family started from `H²`.** `reingoldFamily H.square H e t` and
`zigzagFamily H e t` agree, as rotation maps on the equal types `ReingoldVertex K K t` and
`ZigZagFamilyVertex K t` (`reingoldVertex_eq_zigzagFamilyVertex`). -/
theorem heq_reingoldFamily_square (H : RotationMap K L) (e : (L × L) × (L × L) ≃ K) (t : ℕ) :
    HEq (reingoldFamily H.square H e t) (zigzagFamily H e t) := by
  have step : ∀ (V₁ V₂ : Type u), V₁ = V₂ → ∀ (G₁ : RotationMap V₁ (L × L))
      (G₂ : RotationMap V₂ (L × L)), HEq G₁ G₂ →
        HEq ((G₁.square.relabel e).zigzag H) ((G₂.square.relabel e).zigzag H) := by
    rintro V₁ V₂ rfl G₁ G₂ h
    rw [eq_of_heq h]
  induction t with
  | zero => exact HEq.rfl
  | succ t ih => exact step _ _ (reingoldVertex_eq_zigzagFamilyVertex K t) _ _ ih

variable {G₀ : RotationMap V (L × L)} {H : RotationMap K L} {e : (L × L) × (L × L) ≃ K}

/-- **Walks of the family project to walks in the base graph.** For every walk in `G_t`
there is a walk in `G₀` from the base vertex of its start to the base vertex of its end. -/
theorem exists_walkEnd_base (t : ℕ) (x : ReingoldVertex V K t) (ls : List (L × L)) :
    ∃ ls₀ : List (L × L), G₀.walkEnd (ReingoldVertex.base t x) ls₀ =
      ReingoldVertex.base t ((reingoldFamily G₀ H e t).walkEnd x ls) := by
  induction t generalizing ls with
  | zero => exact ⟨ls, rfl⟩
  | succ t ih =>
    obtain ⟨ls₁, -, h₁⟩ := exists_walkEnd_fst_of_zigzag
      ((reingoldFamily G₀ H e t).square.relabel e) H x ls
    obtain ⟨ls₀, h₀⟩ := ih x.1 ((ls₁.map e.symm).flatMap fun p => [p.1, p.2])
    refine ⟨ls₀, ?_⟩
    change _ = ReingoldVertex.base t (((reingoldFamily G₀ H e t).square.relabel e).zigzag H
      |>.walkEnd x ls).1
    rw [← h₁, walkEnd_relabel, walkEnd_square]
    exact h₀

/-- **The family preserves morphisms.** A morphism `f` from `G₀'` to `G₀` gives morphisms
`ReingoldVertex.map f t` between the `t`-th graphs of the two families. -/
theorem isHom_reingoldFamily {G₀' : RotationMap V' (L × L)} {f : V' → V} (h : IsHom G₀' G₀ f)
    (t : ℕ) :
    IsHom (reingoldFamily G₀' H e t) (reingoldFamily G₀ H e t) (ReingoldVertex.map f t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ((ih.square).relabel e).zigzag H

/-! ### The spectral gap -/

/-- One level of the recursion: if `0 ≤ m ≤ 1/2` and `μ ≤ 1/16`, then
`(1 - (1 - m)²)(1 - μ)² ≥ (6/5) m`. -/
private theorem gap_step {m μ : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 2) (hμ : μ ≤ 1 / 16) :
    6 / 5 * m ≤ (1 - (1 - m) ^ 2) * (1 - μ) ^ 2 := by
  have h1 : (225 / 256 : ℝ) ≤ (1 - μ) ^ 2 := by nlinarith
  have h2 : 3 / 2 * m ≤ 1 - (1 - m) ^ 2 := by nlinarith
  have h3 : 0 ≤ 3 / 2 * m := by positivity
  calc 6 / 5 * m ≤ 3 / 2 * m * (225 / 256) := by nlinarith
    _ ≤ (1 - (1 - m) ^ 2) * (1 - μ) ^ 2 := mul_le_mul h2 h1 (by norm_num) (by nlinarith)

/-- **The spectral gap grows by `6/5` per level until it reaches `1/2`.** If `H` is a
`(|K|, |L|, μ)`-graph with `μ ≤ 1/16` and `G₀` is a `(|V|, |L|², 1 - g)`-graph with `g ≥ 0`, then
`G_t` is a `(|V| |K|^t, |L|², 1 - min (1/2, (6/5)^t g))`-graph. The recursion is this file's own:
squaring and the spectral-gap form of the zig-zag theorem map a gap `γ ≤ 1/2` to at least
`γ (2 - γ)(1 - μ)² ≥ (6/5) γ` (compare O. Reingold, J. ACM 55 (2008), Article 17, Lemma 3.2, where
`λ(G_i) ≤ max(λ(G_{i-1})², 1/2)` for his eighth powers). -/
theorem isNDLambdaGraph_reingoldFamily_gap [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype L] {μ g : ℝ} (hH : H.IsNDLambdaGraph μ) (hμ : μ ≤ 1 / 16)
    (hg : 0 ≤ g) (hG₀ : G₀.IsNDLambdaGraph (1 - g)) (t : ℕ) :
    (reingoldFamily G₀ H e t).IsNDLambdaGraph (1 - min (1 / 2) ((6 / 5) ^ t * g)) := by
  induction t with
  | zero =>
    exact hG₀.mono (by simp only [pow_zero, one_mul]; linarith [min_le_right (1 / 2 : ℝ) g])
  | succ t ih =>
    set m := min (1 / 2 : ℝ) ((6 / 5) ^ t * g) with hm
    have hm0 : 0 ≤ m := le_min (by norm_num) (by positivity)
    have hm2 : m ≤ 1 / 2 := min_le_left _ _
    have h := (ih.square.relabel e).zigzag_gap hH (by linarith)
    refine h.mono ?_
    have hstep := gap_step hm0 hm2 hμ
    have hnext : min (1 / 2 : ℝ) ((6 / 5) ^ (t + 1) * g) ≤ 6 / 5 * m := by
      rcases le_total (1 / 2 : ℝ) ((6 / 5) ^ t * g) with hle | hle
      · rw [hm, min_eq_left hle]
        exact (min_le_left _ _).trans (by norm_num)
      · rw [hm, min_eq_right hle, pow_succ]
        exact (min_le_right _ _).trans_eq (by ring)
    nlinarith

/-- **After `4 ⌈log₂ N⌉` levels the family is a `1/2`-expander.** If `H` is a
`(|K|, |L|, μ)`-graph with `μ ≤ 1/16`, `N ≥ 1` and `G₀` is a `(|V|, |L|², 1 - 1/N)`-graph, then for
every `t ≥ 4 ⌈log₂ N⌉` the graph `G_t` is a `(|V| |K|^t, |L|², 1/2)`-graph (compare O. Reingold,
J. ACM 55 (2008), Article 17, Lemma 3.2: logarithmically many levels make a connected,
non-bipartite graph an expander). -/
theorem isNDLambdaGraph_reingoldFamily_half [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype L] {μ : ℝ} {N : ℕ} (hH : H.IsNDLambdaGraph μ) (hμ : μ ≤ 1 / 16)
    (hN : 0 < N) (hG₀ : G₀.IsNDLambdaGraph (1 - 1 / N)) {t : ℕ} (ht : 4 * Nat.clog 2 N ≤ t) :
    (reingoldFamily G₀ H e t).IsNDLambdaGraph (1 / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := isNDLambdaGraph_reingoldFamily_gap (e := e) hH hμ (by positivity) hG₀ t
  refine h.mono ?_
  -- `(6/5)^t / N ≥ 2^⌈log₂ N⌉ / N ≥ 1`.
  have h65 : (2 : ℝ) ^ Nat.clog 2 N ≤ (6 / 5) ^ t := by
    calc (2 : ℝ) ^ Nat.clog 2 N ≤ ((6 / 5) ^ 4) ^ Nat.clog 2 N :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (6 / 5) ^ (4 * Nat.clog 2 N) := by rw [← pow_mul]
      _ ≤ (6 / 5) ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hN2 : (N : ℝ) ≤ 2 ^ Nat.clog 2 N := by exact_mod_cast Nat.le_pow_clog (by norm_num) N
  have hge : 1 / 2 ≤ (6 / 5 : ℝ) ^ t * (1 / N) := by
    rw [mul_one_div, le_div_iff₀ hNpos]
    nlinarith
  rw [min_eq_left hge]
  norm_num

/-- **Any two vertices of a component are joined by walks of every long enough length.** Let `H`
be a `(|K|, |L|, μ)`-graph with `μ ≤ 1/16` and let `G₀` have a loop at every vertex. If
`N ≥ 2 |L|² |V|²`, `t ≥ 4 ⌈log₂ N⌉` and `|V| |K|^t < 2^m`, then for every `v` reachable from `u` in
`G₀` and every `k : K` there is a walk of length `m` in `G_t` from `(u, k, …, k)` to
`(v, k, …, k)` (compare O. Reingold, J. ACM 55 (2008), Article 17, Lemma 3.3, Proposition 2.3
and the proof of Theorem 4.1). The proof applies `isNDLambdaGraph_of_reachable_of_loop` to the
component of `u`, a set closed under the rotation map, runs the family on it to a `1/2`-graph,
takes a walk from `exists_walk_of_isNDLambdaGraph` and maps it into the family of `G₀`. -/
theorem exists_walkEnd_reingoldFamily [Fintype V] [Fintype K] [DecidableEq K] [Fintype L] {μ : ℝ}
    (hH : H.IsNDLambdaGraph μ) (hμ : μ ≤ 1 / 16) (hloop : ∀ v, ∃ l, G₀.rot (v, l) = (v, l))
    {N t m : ℕ} (hN : 2 * Fintype.card (L × L) * Fintype.card V ^ 2 ≤ N)
    (ht : 4 * Nat.clog 2 N ≤ t) (hm : Fintype.card V * Fintype.card K ^ t < 2 ^ m)
    {u v : V} (huv : G₀.Reachable u v) (k : K) :
    ∃ ls : List (L × L), ls.length = m ∧
      (reingoldFamily G₀ H e t).walkEnd (ReingoldVertex.mk u k t) ls =
        ReingoldVertex.mk v k t := by
  classical
  -- The component of `u` and the rotation map on it.
  let G' : RotationMap {w // G₀.Reachable u w} (L × L) :=
    { rot := fun p => (⟨(G₀.rot (p.1.1, p.2)).1, p.1.2.trans (reachable_rot _ _ _)⟩,
        (G₀.rot (p.1.1, p.2)).2)
      rot_rot := by
        rintro ⟨⟨w, hw⟩, l⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (G₀.rot_rot (w, l))
        exact Prod.ext (Subtype.ext h1) h2 }
  have hhom : IsHom G' G₀ Subtype.val := fun _ _ => Prod.mk.eta.symm
  have hconn' : ∀ a b, G'.Reachable a b := by
    intro a b
    obtain ⟨ls, hls⟩ := a.2.symm.trans b.2
    refine ⟨ls, Subtype.ext ?_⟩
    rw [← hhom.walkEnd]
    exact hls
  have hloop' : ∀ w, ∃ l, G'.rot (w, l) = (w, l) := by
    intro w
    obtain ⟨l, hl⟩ := hloop w.1
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
    exact ⟨l, Prod.ext (Subtype.ext h1) h2⟩
  have : Nonempty {w // G₀.Reachable u w} := ⟨⟨u, Reachable.refl G₀ u⟩⟩
  obtain ⟨l₀, -⟩ := hloop u
  have : Nonempty (L × L) := ⟨l₀⟩
  have hG' := isNDLambdaGraph_of_reachable_of_loop G' hconn' hloop'
  -- Compare the bound for the component with `N`.
  have hL : 0 < Fintype.card (L × L) := Fintype.card_pos
  have hC : 0 < Fintype.card {w // G₀.Reachable u w} := Fintype.card_pos
  have hCV : Fintype.card {w // G₀.Reachable u w} ≤ Fintype.card V := Fintype.card_subtype_le _
  have hNC : 0 < 2 * Fintype.card (L × L) * Fintype.card {w // G₀.Reachable u w} ^ 2 := by
    positivity
  have hNC' : 2 * Fintype.card (L × L) * Fintype.card {w // G₀.Reachable u w} ^ 2 ≤ N :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCV 2)) hN
  have hcast : (2 * (Fintype.card (L × L) : ℝ) * (Fintype.card {w // G₀.Reachable u w} : ℝ) ^ 2) =
      ((2 * Fintype.card (L × L) * Fintype.card {w // G₀.Reachable u w} ^ 2 : ℕ) : ℝ) := by
    push_cast
    ring
  have hG'N : G'.IsNDLambdaGraph (1 - 1 / (N : ℝ)) := by
    refine hG'.mono (sub_le_sub_left (one_div_le_one_div_of_le ?_ ?_) 1)
    · rw [hcast]
      exact_mod_cast hNC
    · rw [hcast]
      exact_mod_cast hNC'
  have hhalf := isNDLambdaGraph_reingoldFamily_half (e := e) hH hμ (hNC.trans_le hNC') hG'N ht
  -- A walk of length `m` in the family of the component.
  have hcard : (1 / 2 : ℝ) ^ m *
      Fintype.card (ReingoldVertex {w // G₀.Reachable u w} K t) < 1 := by
    rw [card_reingoldVertex, one_div_pow, one_div_mul_eq_div, div_lt_one (by positivity)]
    have : Fintype.card {w // G₀.Reachable u w} * Fintype.card K ^ t < 2 ^ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hCV) hm
    exact_mod_cast this
  obtain ⟨ls, hlen, hls⟩ := exists_walk_of_isNDLambdaGraph hhalf hcard
    (ReingoldVertex.mk ⟨u, Reachable.refl G₀ u⟩ k t) (ReingoldVertex.mk ⟨v, huv⟩ k t)
  refine ⟨ls, hlen, ?_⟩
  have := (isHom_reingoldFamily (H := H) (e := e) hhom t).walkEnd
    (ReingoldVertex.mk ⟨u, Reachable.refl G₀ u⟩ k t) ls
  rw [hls, ReingoldVertex.map_mk, ReingoldVertex.map_mk] at this
  exact this

end Family

end MathlibExt.Combinatorics.RotationMap
