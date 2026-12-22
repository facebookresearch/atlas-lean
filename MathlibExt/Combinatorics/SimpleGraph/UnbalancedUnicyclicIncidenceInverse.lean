/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The inverse of an unbalanced unicyclic signed incidence matrix

Index the incidence matrix by vertices and actual edges. A negative sign product around the
unique cycle forces the left kernel to vanish. Transport of the inverse rows across the other
edges then determines every entry, including its dependence on the bidirection.
-/

open Matrix Finset

namespace SimpleGraph.UnicyclicIncidence

variable {V : Type*} {G : SimpleGraph V} {r : V}
private abbrev edgeOf {a b : V} (h : G.Adj a b) : G.edgeSet := ⟨s(a, b), h⟩
private def oneCycle (C : G.Walk r r) := ∀ (v : V) (w : G.Walk v v), w.IsCycle →
  ∀ e, e ∈ C.edges → e ∈ w.edges
private def valid (σ : Sym2 V → ℝ) (N : Matrix V G.edgeSet ℝ) :=
  (∀ i (e : G.edgeSet), i ∉ e.val → N i e = 0) ∧
  ∀ a b (h : G.Adj a b), (N a (edgeOf h)) ^ 2 = 1 ∧ (N b (edgeOf h)) ^ 2 = 1 ∧
    N a (edgeOf h) * N b (edgeOf h) = -σ s(a, b)
private theorem cut_tree {C : G.Walk r r} (sep : oneCycle C) (hc : C.IsCycle) (hg : G.Connected)
    {e : Sym2 V} (he : e ∈ C.edges) : (G.deleteEdges {e}).IsTree := by
  have hn : ¬G.IsBridge e := fun h ↦ h.notMem_edges_of_isCycle hc he
  refine ⟨hg.preconnected.connected_deleteEdges_of_not_isBridge hn, ?_⟩
  intro v w hw
  let incl := G.deleteEdges_le ({e} : Set (Sym2 V))
  have hem := sep v (w.mapLe incl) (hw.mapLe incl) e he
  rw [w.edges_mapLe_eq_edges] at hem
  have := w.edges_subset_edgeSet hem
  simp at this
private theorem cards [Fintype V] [Fintype G.edgeSet] {C : G.Walk r r}
    (hc : C.IsCycle) (sep : oneCycle C) (hg : G.Connected) :
    Fintype.card G.edgeSet = Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil C.edges (C.edges_eq_nil.not.mpr hc.not_nil)
  have h := (cut_tree sep hc hg he).ncard_edgeSet_add_one
  rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one (C.edges_subset_edgeSet he)] at h
  simpa [Nat.card_eq_fintype_card, Set.ncard] using h

private theorem cover (hg : G.Connected) (a b j : V) :
    (G.deleteEdges {s(a, b)}).Reachable j a ∨ (G.deleteEdges {s(a, b)}).Reachable j b := by
  obtain ⟨p⟩ := hg.preconnected j a
  have go {x y : V} (w : G.Walk x y) :
      ((G.deleteEdges {s(a, b)}).Reachable y a ∨ (G.deleteEdges {s(a, b)}).Reachable y b) →
      ((G.deleteEdges {s(a, b)}).Reachable x a ∨ (G.deleteEdges {s(a, b)}).Reachable x b) := by
    induction w with
    | nil => exact id
    | @cons x y z hh w ih =>
      intro h
      by_cases eq : s(x, y) = s(a, b)
      · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl .rfl
        · exact Or.inr .rfl
      · have hd : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨hh, eq⟩
        exact (ih h).imp (hd.reachable.trans ·) (hd.reachable.trans ·)
  exact go p (.inl .rfl)

private def sign (σ : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) := (p.edges.map σ).prod
private theorem carry (σ : Sym2 V → ℝ) (z : V → ℝ) (allowed : Sym2 V → Prop)
    (step : ∀ a b, G.Adj a b → allowed s(a, b) → z b = σ s(a, b) * z a)
    {a b : V} (p : G.Walk a b) (hp : ∀ e ∈ p.edges, allowed e) : z b = sign σ p * z a := by
  induction p with
  | nil => simp [sign]
  | @cons a b c h p ih =>
    rw [ih (fun e he ↦ hp e (List.Mem.tail _ he)), step a b h (hp _ (List.Mem.head _))]
    simp [sign]; ring
private theorem prod_sq {σ : Sym2 V → ℝ} {N : Matrix V G.edgeSet ℝ} (hn : valid σ N)
    {a b : V} (p : G.Walk a b) : sign σ p ^ 2 = 1 := by
  induction p with
  | nil => simp [sign]
  | @cons a b c h p ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hn.2 a b h
    have he : σ s(a, b) ^ 2 = 1 := by rw [← neg_neg (σ _), ← h₃, neg_sq, mul_pow, h₁, h₂, one_mul]
    simpa only [sign, Walk.edges_cons, List.map_cons, List.prod_cons, mul_pow, he, one_mul] using ih

variable [Fintype V] [Fintype G.edgeSet] [DecidableEq V]
omit [Fintype G.edgeSet] [DecidableEq V] in
private theorem endpoints {σ : Sym2 V → ℝ} {N : Matrix V G.edgeSet ℝ} (hn : valid σ N)
    (z : V → ℝ) (a b : V) (h : G.Adj a b) :
    (z ᵥ* N) (edgeOf h) = z a * N a (edgeOf h) + z b * N b (edgeOf h) := by
  classical
  change ∑ i, z i * N i _ = _
  rw [← sum_subset (s₁ := {a, b}) (s₂ := univ) (by simp) (fun i _ hi ↦ by
    have hnm : i ∉ (edgeOf h).val := by simpa [Sym2.mem_iff] using hi
    rw [hn.1 _ _ hnm, mul_zero]), sum_insert (by simpa using h.ne), sum_singleton]
omit [Fintype G.edgeSet] [DecidableEq V] in
private theorem step_zero {σ : Sym2 V → ℝ} {N : Matrix V G.edgeSet ℝ} (hn : valid σ N)
    (z : V → ℝ) {a b : V} (h : G.Adj a b) (hz : (z ᵥ* N) (edgeOf h) = 0) :
    z b = σ s(a, b) * z a := by
  rw [endpoints hn] at hz
  obtain ⟨_, h₂, h₃⟩ := hn.2 a b h
  linear_combination (N b (edgeOf h))*hz - (z b)*h₂ - (z a)*h₃
omit [Fintype G.edgeSet] [DecidableEq V] in
private theorem kernel {σ : Sym2 V → ℝ} {N : Matrix V G.edgeSet ℝ} (hn : valid σ N)
    (C : G.Walk r r) (neg : sign σ C = -1) (hg : G.Connected) (z : V → ℝ)
    (hz : z ᵥ* N = 0) : z = 0 := by
  have go {a b : V} (p : G.Walk a b) := carry σ z (fun _ ↦ True)
    (fun _ _ h _ ↦ step_zero hn z h (congrFun hz _)) p (by simp)
  have hr := go C; rw [neg] at hr
  have hzero : z r = 0 := by linarith
  ext i; obtain ⟨p⟩ := hg.preconnected r i; simpa [hzero] using go p

private theorem two_sided {W : Type*} [Fintype W] [DecidableEq W]
    (N : Matrix V W ℝ) (hc : Fintype.card W = Fintype.card V)
    (hk : ∀ z : V → ℝ, z ᵥ* N = 0 → z = 0) : ∃ X : Matrix W V ℝ, X * N = 1 ∧ N * X = 1 := by
  classical
  let e := Fintype.equivOfCardEq hc
  let B := N.submatrix id e.symm
  have hn : N = B.submatrix id e := by ext i j; simp [B]
  have hb : Function.Injective B.vecMul := by
    intro z y h
    apply sub_eq_zero.mp
    apply hk
    ext j
    have he := congrFun h (e j)
    change (∑ i, z i * N i (e.symm (e j))) = ∑ i, y i * N i (e.symm (e j)) at he
    change (∑ i, (z i - y i) * N i j) = 0
    have he' : ∑ i, z i * N i j = ∑ i, y i * N i j := by simpa using he
    simpa [sub_mul, sum_sub_distrib] using sub_eq_zero.mpr he'
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_injective_iff_isUnit.mp hb)
  refine ⟨B⁻¹.submatrix e id, ?_, ?_⟩
  · rw [hn]; change B⁻¹.submatrix e (Equiv.refl V) * B.submatrix (Equiv.refl V) e = _
    rw [submatrix_mul_equiv, nonsing_inv_mul _ hu, submatrix_one_equiv]
  · rw [hn]; rw [submatrix_mul_equiv, mul_nonsing_inv _ hu]; rfl

omit [Fintype G.edgeSet] in
open scoped Classical in
private theorem formulas {σ : Sym2 V → ℝ} {N : Matrix V G.edgeSet ℝ} (hn : valid σ N)
    (C : G.Walk r r) (hc : C.IsCycle) (neg : sign σ C = -1) (hg : G.Connected)
    (X : Matrix G.edgeSet V ℝ) (hX : X * N = 1) {a b : V} (hab : G.Adj a b) {j : V}
    (p : G.Walk a j) (hp : s(a, b) ∉ p.edges) :
    X (edgeOf hab) j = (if s(a, b) ∈ C.edges then N a (edgeOf hab) / 2 else
      if (G.deleteEdges {s(a, b)}).Reachable r a then 0 else N a (edgeOf hab)) * sign σ p := by
  classical
  let e := edgeOf hab
  let z := X e
  have off {i k : V} (h : G.Adj i k) (neq : s(i, k) ≠ s(a, b)) : z k = σ s(i, k) * z i := by
    apply step_zero hn z h
    have ne : e ≠ edgeOf h := fun q ↦ neq (congrArg Subtype.val q.symm)
    exact (congrArg (fun M : Matrix G.edgeSet G.edgeSet ℝ ↦ M e (edgeOf h)) hX).trans
      (Matrix.one_apply_ne ne)
  have walk {i k : V} (w : G.Walk i k) (h : s(a, b) ∉ w.edges) : z k = sign σ w * z i :=
    carry σ z (· ≠ s(a, b)) (fun _ _ hh hh' ↦ off hh hh') w (fun d hd he ↦ h (he ▸ hd))
  have diag : z a * N a e + z b * N b e = 1 := by
    rw [← endpoints hn z a b hab]
    exact (congrArg (fun M : Matrix G.edgeSet G.edgeSet ℝ ↦ M e e) hX).trans (Matrix.one_apply_eq _)
  obtain ⟨h₁, h₂, h₃⟩ := hn.2 a b hab
  change N a e ^ 2 = 1 at h₁
  change N b e ^ 2 = 1 at h₂
  change N a e * N b e = -σ s(a, b) at h₃
  change z j = _
  rw [walk p hp, mul_comm (sign σ p)]; congr 1
  by_cases onC : s(a, b) ∈ C.edges
  · rw [ite_eq_left onC]
    obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp
      (adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨r, C, hc, onC⟩).2
    have hq' := walk q hq
    have hq₂ := prod_sq hn q
    have hcoeff : (sign σ q * N b e) ^ 2 = 1 := by rw [mul_pow, hq₂, h₂, one_mul]
    have hsum : (N a e + sign σ q * N b e) * z a = 1 := by rw [hq'] at diag; linarith only [diag]
    have heq : sign σ q * N b e = N a e := by
      have hs : (sign σ q * N b e) * (sign σ q * N b e) = N a e * N a e := by
        simpa only [← sq] using hcoeff.trans h₁.symm
      have h := mul_self_eq_mul_self_iff.mp hs
      rcases h with h | h
      · exact h
      · exfalso; rw [h] at hsum; linarith
    rw [heq] at hsum
    linear_combination (N a e / 2) * hsum - z a * h₁
  · rw [ite_eq_right onC]
    have hz₀ : z r = 0 := by have h := walk C onC; rw [neg] at h; linarith
    have hzside {u : V} (hs : (G.deleteEdges {s(a, b)}).Reachable r u) : z u = 0 := by
      obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hs
      simpa [hz₀] using walk q hq
    split_ifs with hside
    · exact hzside hside
    · have hsb := hzside ((cover hg a b r).resolve_left hside)
      rw [hsb, zero_mul, add_zero] at diag
      linear_combination N a e * diag - z a * h₁


open scoped Classical in
/-- **Inverse entries of the incidence matrix of an unbalanced unicyclic signed graph.**

Let $G$ be a finite connected simple graph with unique cycle $C$, of sign product $-1$.
Write $N$ for a real vertex-by-edge incidence matrix: off an edge its column vanishes, and its
endpoint entries $\eta_a,\eta_b\in\{-1,1\}$ satisfy $\eta_a\eta_b=-\sigma(e)$. There are as many
edges as vertices, and $N$ has a two-sided inverse $X$, indexed by edges and vertices.

For $e=\{a,b\}$ on $C$, take the path from $a$ to $j$ after deleting $e$. Then $X_{ej}$ is
$\eta_a/2$ times the product of signs along the path. For $e$ off $C$, the row vanishes in the
component containing $C$. In the other component, take its endpoint $a$ of $e$; then $X_{ej}$
is $\eta_a$ times the path sign from $a$ to $j$. The formulas hold for any walk avoiding $e$
from the chosen endpoint to $j$.

Source: A. Alazemi, M. Anđelić and S. Mallik, *Signed graphs and inverses of their incidence
matrices*, Linear Algebra and its Applications 694 (2024), 78–100,
[DOI](https://doi.org/10.1016/j.laa.2024.04.012), read in
[arXiv:2311.02792v1](https://arxiv.org/pdf/2311.02792v1#page=11), bidirected incidence signs,
pp. 1–2, and Theorem 3.5, (3.3), pp. 11–12 (proof ends on p. 13). The statement for arbitrary
edge-avoiding walks is proved here. -/
public theorem inverse_entries {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hg : G.Connected) {r : V} (C : G.Walk r r) (hc : C.IsCycle)
    (uniq : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.edges.toFinset = C.edges.toFinset)
    (σ : Sym2 V → ℝ) (neg : (C.edges.map σ).prod = -1) (N : Matrix V G.edgeSet ℝ)
    (off : ∀ i (e : G.edgeSet), i ∉ e.val → N i e = 0)
    (ends : ∀ a b (h : G.Adj a b), let e : G.edgeSet := ⟨s(a, b), h⟩
      N a e ^ 2 = 1 ∧ N b e ^ 2 = 1 ∧ N a e * N b e = -σ s(a, b)) :
    Fintype.card G.edgeSet = Fintype.card V ∧ ∃ X : Matrix G.edgeSet V ℝ,
      X * N = 1 ∧ N * X = 1 ∧
      ∀ a b (h : G.Adj a b), let e : G.edgeSet := ⟨s(a, b), h⟩
      (∀ j, (G.deleteEdges {e.val}).Reachable j a ∨ (G.deleteEdges {e.val}).Reachable j b) ∧
      ∀ j (p : G.Walk a j), e.val ∉ p.edges → X e j =
        (if e.val ∈ C.edges then N a e / 2 else
          if (G.deleteEdges {e.val}).Reachable r a then 0 else N a e) * (p.edges.map σ).prod := by
  have sep : oneCycle C := by
    intro v w hw e he
    apply List.mem_toFinset.mp; rw [uniq v w hw]; exact List.mem_toFinset.mpr he
  have eqcard := cards hc sep hg
  have hn : valid σ N := ⟨off, ends⟩
  obtain ⟨X, hl, hr⟩ := two_sided N eqcard (kernel hn C neg hg)
  refine ⟨eqcard, X, hl, hr, ?_⟩
  intro a b h e
  exact ⟨cover hg a b, fun _ p hp ↦ formulas hn C hc neg hg X hl h p hp⟩

end SimpleGraph.UnicyclicIncidence
