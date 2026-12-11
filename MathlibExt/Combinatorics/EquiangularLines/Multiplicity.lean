/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.GraphSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sublinear eigenvalue multiplicity in connected bounded-degree graphs

Fix $\Delta, p \in \mathbb{N}$ and $\mu > 0$. If a connected graph $G$ on $n$ vertices has maximum
degree at most $\Delta$, and every subspace on which $x^\top A_G x > \mu\, x^\top x$ for all
nonzero $x$ has dimension at most $p$ (that is, $A_G$ has at most $p$ eigenvalues greater than
$\mu$), then the multiplicity of $\mu$ as an eigenvalue of $A_G$ is $o(n)$.

This is the form of Theorem 2.2 of Jiang–Tidor–Yao–Zhang–Zhao used in the proof of their main
theorem; the source proves the sharper bound $O_{\Delta,p}(n / \log\log n)$ by the same argument
(deleting an $r_1$-net and the vertices with large local spectral radius, then counting closed
walks of length $2 r_2$), and the $o(n)$ form needs only fixed radii $r_1$, $r_2$.

## Proof outline

With $r = r_1 + r_2$, let $U$ be the set of vertices whose $r$-ball has top eigenvalue above
$\mu$ (at most $p(\Delta+1)^{2r+1}$ of them, by a packing argument), let $N$ be an $r_1$-net of
size at most $n/(r_1+1) + 1$, and let $H$ be $G$ with the edges at $R = N \cup U$ deleted.
Deleting $R$ lowers the multiplicity by at most $|R|$. For $v \notin R$, counting closed walks
of length $2 r_1$ that reach $N$ shows $\lambda_1(H_{r_2}(v))^{2r_1} \le \mu^{2r_1} - 1$
(Lemma 4.3), and the trace bound for $A_H^{2r_2}$ (Lemma 4.4) gives
$\dim\ker(\mu I - A_H) \le (1 - \mu^{-2r_1})^{r_2/r_1}\, n$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Section 4.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

section Helpers

variable {V : Type*} [Fintype V]

/-! ### Symmetric matrices -/

private lemma dot_mulVec_comm_of_symm {M : Matrix V V ℝ} (hM : Mᵀ = M) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- A symmetric matrix whose quadratic form is bounded in absolute value by `Λ` has operator
norm at most `Λ`. -/
private lemma mulVec_dot_le {M : Matrix V V ℝ} (hM : Mᵀ = M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ z, |z ⬝ᵥ (M *ᵥ z)| ≤ Λ * (z ⬝ᵥ z)) (x : V → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ Λ ^ 2 * (x ⬝ᵥ x) := by
  set y := M *ᵥ x with hy
  have hxy : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ y := by rw [dot_mulVec_comm_of_symm hM]
  have key : ∀ s t : ℝ, (s • x + t • y) ⬝ᵥ (M *ᵥ (s • x + t • y)) =
      s ^ 2 * (x ⬝ᵥ (M *ᵥ x)) + 2 * s * t * (y ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
    intro s t
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hxy, ← hy]
    ring
  have nrm : ∀ s t : ℝ, (s • x + t • y) ⬝ᵥ (s • x + t • y) =
      s ^ 2 * (x ⬝ᵥ x) + 2 * s * t * (x ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y) := by
    intro s t
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y x]
    ring
  have hb : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun a _ => mul_self_nonneg (x a)
  rcases hΛ.lt_or_eq with hΛ | hΛ
  · have h1 := (abs_le.mp (h (Λ • x + (1 : ℝ) • y))).2
    have h2 := (abs_le.mp (h (Λ • x + (-1 : ℝ) • y))).1
    rw [key, nrm] at h1 h2
    have : 2 * Λ * (y ⬝ᵥ y) ≤ 2 * Λ * (Λ ^ 2 * (x ⬝ᵥ x)) := by nlinarith
    nlinarith
  · subst hΛ
    have h1 := (abs_le.mp (h ((1 : ℝ) • x + (1 : ℝ) • y))).2
    have h2 := (abs_le.mp (h ((1 : ℝ) • x + (-1 : ℝ) • y))).1
    rw [key] at h1 h2
    nlinarith

/-- Iterating `mulVec_dot_le`: $x^\top M^{2k} x \le \Lambda^{2k} x^\top x$. -/
private lemma dot_pow_mulVec_le [DecidableEq V] {M : Matrix V V ℝ} (hM : Mᵀ = M) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (h : ∀ z, |z ⬝ᵥ (M *ᵥ z)| ≤ Λ * (z ⬝ᵥ z)) (k : ℕ) (x : V → ℝ) :
    x ⬝ᵥ ((M ^ (2 * k)) *ᵥ x) ≤ Λ ^ (2 * k) * (x ⬝ᵥ x) := by
  have h1 : ∀ k : ℕ, ((M ^ k) *ᵥ x) ⬝ᵥ ((M ^ k) *ᵥ x) ≤ Λ ^ (2 * k) * (x ⬝ᵥ x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      calc _ ≤ Λ ^ 2 * ((M ^ k *ᵥ x) ⬝ᵥ (M ^ k *ᵥ x)) := mulVec_dot_le hM hΛ h _
        _ ≤ Λ ^ 2 * (Λ ^ (2 * k) * (x ⬝ᵥ x)) := by gcongr
        _ = _ := by ring
  have hs : (M ^ k)ᵀ = M ^ k := by rw [transpose_pow, hM]
  rw [two_mul, pow_add, ← mulVec_mulVec, dot_mulVec_comm_of_symm hs, ← two_mul]
  exact h1 k

private lemma pow_mulVec_of_mulVec_eq [DecidableEq V] {M : Matrix V V ℝ} {y : V → ℝ} {c : ℝ}
    (h : M *ᵥ y = c • y) (k : ℕ) : (M ^ k) *ᵥ y = c ^ k • y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, ← pow_succ']

private lemma dot_mulVec_eq_sum (X : Matrix V V ℝ) (x y : V → ℝ) :
    x ⬝ᵥ (X *ᵥ y) = ∑ a, ∑ b, x a * y b * X a b := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### Restricting a graph to a vertex set -/

/-- The spanning subgraph of `G` keeping only the edges with both ends in `S`. -/
private def restr (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] in
private lemma restr_le (G : SimpleGraph V) (S : Set V) : restr G S ≤ G := fun _ _ h => h.1

private lemma abs_adjQuad_restr_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [DecidableRel (restr G S).Adj] (z : V → ℝ) :
    |adjQuad (restr G S) z| ≤ topEig G S * (z ⬝ᵥ z) := by
  classical
  set z' : V → ℝ := fun a => if a ∈ S then z a else 0 with hz'
  have hq : adjQuad (restr G S) z = adjQuad G z' := by
    simp only [adjQuad, dot_mulVec_eq_sum, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [restr, hz']
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hab : G.Adj a b <;>
      simp [ha, hb, hab]
  have hsupp : SupportedOn S (fun a => |z' a|) := fun a ha => by simp [hz', ha]
  have hnn : 0 ≤ topEig G S := topEig_nonneg G S
  have hzz : (fun a => |z' a|) ⬝ᵥ (fun a => |z' a|) ≤ z ⬝ᵥ z := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hz']
    split_ifs
    · rw [abs_mul_abs_self]
    · simp [mul_self_nonneg]
  rw [hq]
  calc |adjQuad G z'| ≤ adjQuad G (fun a => |z' a|) := abs_adjQuad_le G z'
    _ ≤ topEig G S * ((fun a => |z' a|) ⬝ᵥ (fun a => |z' a|)) := adjQuad_le_topEig G hsupp
    _ ≤ topEig G S * (z ⬝ᵥ z) := by gcongr

/-! ### Walks -/

omit [Fintype V] in
private lemma support_subset_of_restr {K : SimpleGraph V} {S : Set V} {a b : V}
    (p : (restr K S).Walk a b) (ha : a ∈ S) : ∀ z ∈ p.support, z ∈ S := by
  revert ha
  induction p with
  | nil => intro ha z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
           exact hz ▸ ha
  | cons h p ih =>
    intro ha z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih h.2.2 z hz

private lemma adjMatrix_pow_apply_le_of_le [DecidableEq V] {K L : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel L.Adj] (hKL : K ≤ L) (n : ℕ) (a b : V) :
    (K.adjMatrix ℝ ^ n) a b ≤ (L.adjMatrix ℝ ^ n) a b := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact_mod_cast Fintype.card_le_of_injective
    (fun p : {p : K.Walk a b | p.length = n} =>
      (⟨p.1.mapLe hKL, (SimpleGraph.Walk.length_mapLe hKL p.1).trans p.2⟩ :
        {p : L.Walk a b | p.length = n}))
    (fun p q h => Subtype.ext (SimpleGraph.Walk.map_injective_of_injective
      (f := SimpleGraph.Hom.ofLE hKL) (fun _ _ h => h) a b (congrArg Subtype.val h)))

private lemma adjMatrix_pow_apply_self_add_one_le [DecidableEq V] {K L : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel L.Adj] (hKL : K ≤ L) (n : ℕ) (a : V)
    (q : L.Walk a a) (hq : q.length = n) (hnot : ∀ p : K.Walk a a, q ≠ p.mapLe hKL) :
    (K.adjMatrix ℝ ^ n) a a + 1 ≤ (L.adjMatrix ℝ ^ n) a a := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  have := Fintype.card_lt_of_injective_of_notMem
    (fun p : {p : K.Walk a a | p.length = n} =>
      (⟨p.1.mapLe hKL, (SimpleGraph.Walk.length_mapLe hKL p.1).trans p.2⟩ :
        {p : L.Walk a a | p.length = n}))
    (fun p q h => Subtype.ext (SimpleGraph.Walk.map_injective_of_injective
      (f := SimpleGraph.Hom.ofLE hKL) (fun _ _ h => h) a a (congrArg Subtype.val h)))
    (b := ⟨q, hq⟩) (by rintro ⟨p, hp⟩; exact hnot p.1 (congrArg Subtype.val hp).symm)
  exact_mod_cast Nat.succ_le_of_lt this

omit [Fintype V] in
private lemma exists_closed_walk_pad {K : SimpleGraph V} {u w : V} (c : K.Walk u u)
    (hc : 0 < c.length) (hw : w ∈ c.support) (m : ℕ) :
    ∃ c' : K.Walk u u, c'.length = c.length + 2 * m ∧ w ∈ c'.support := by
  induction m with
  | zero => exact ⟨c, by simp, hw⟩
  | succ m ih =>
    obtain ⟨c', hlen, hw'⟩ := ih
    cases c' with
    | nil => simp at hlen; omega
    | cons h c'' =>
      refine ⟨.cons h (.cons h.symm (.cons h c'')), ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw' ⊢; tauto

/-! ### Deleting a net lowers the local spectral radius (Lemma 4.3) -/

/-- Lemma 4.3 in local form: let `H ≤ G` have no edge at a vertex of `R`, and let every vertex
be within distance `r₁` of `R` in `G`. For `v ∉ R`, the ball of radius `r₂` around `v` in `H` has
$\lambda_1^{2r_1} \le \lambda_1(G_{r_1 + r_2}(v))^{2r_1} - 1$. -/
private lemma topEig_pow_add_one_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G) (R : Set V)
    (hHR : ∀ a b, H.Adj a b → a ∉ R) {r₁ : ℕ}
    (hnet : ∀ u, ∃ w ∈ R, G.edist u w ≤ r₁) (r₂ : ℕ) {v : V} (hv : v ∉ R) :
    topEig H {u | H.edist v u ≤ r₂} ^ (2 * r₁) + 1 ≤
      topEig G {u | G.edist v u ≤ (r₁ + r₂ : ℕ)} ^ (2 * r₁) := by
  classical
  set B : Set V := {u | H.edist v u ≤ r₂} with hB
  set T : Set V := {u | G.edist v u ≤ (r₁ + r₂ : ℕ)} with hT
  have hBR : ∀ u ∈ B, u ∉ R := by
    intro u hu
    have hne : H.edist u v ≠ ⊤ := by
      rw [SimpleGraph.edist_comm]; exact ne_top_of_le_ne_top (ENat.natCast_ne_top r₂) hu
    obtain ⟨p, -⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    cases p with
    | nil => exact hv
    | cons h _ => exact hHR _ _ h
  have hBT : B ⊆ T := by
    intro u hu
    calc G.edist v u ≤ H.edist v u := SimpleGraph.edist_anti hHG
      _ ≤ r₂ := hu
      _ ≤ (r₁ + r₂ : ℕ) := by exact_mod_cast Nat.le_add_left r₂ r₁
  set K := restr H B with hK
  set L := restr G T with hL
  have hKL : K ≤ L := fun a b h => ⟨hHG h.1, hBT h.2.1, hBT h.2.2⟩
  have hvB : v ∈ B := by simp [hB]
  obtain ⟨y, hyS, hy0, hy1, hyq⟩ := exists_nonneg_eq_topEig H ⟨v, hvB⟩
  set lam := topEig H B with hlam
  have heig := mulVec_eq_topEig_smul H hyS (by rw [hyq, hy1, mul_one])
  have hMy : K.adjMatrix ℝ *ᵥ y = lam • y := by
    ext a
    by_cases ha : a ∈ B
    · rw [Pi.smul_apply, smul_eq_mul, ← heig a ha]
      simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ B
      · simp [K, restr, ha, hb]
      · simp [hyS b hb]
    · rw [Pi.smul_apply, hyS a ha, smul_zero]
      simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      exact Finset.sum_eq_zero fun b _ => by simp [K, restr, ha]
  have hpowK : y ⬝ᵥ ((K.adjMatrix ℝ ^ (2 * r₁)) *ᵥ y) = lam ^ (2 * r₁) := by
    rw [pow_mulVec_of_mulVec_eq hMy, dotProduct_smul, hy1, smul_eq_mul, mul_one]
  have hdiag : ∀ u ∈ B,
      (K.adjMatrix ℝ ^ (2 * r₁)) u u + 1 ≤ (L.adjMatrix ℝ ^ (2 * r₁)) u u := by
    intro u hu
    obtain ⟨w, hwR, hw⟩ := hnet u
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top r₁) hw)
    have hplen : p.length ≤ r₁ := by rw [← hp] at hw; exact_mod_cast hw
    have hsuppT : ∀ z ∈ p.support, z ∈ T := by
      intro z hz
      have h1 : G.edist u z ≤ r₁ := (SimpleGraph.edist_le (p.takeUntil z hz)).trans
        (by exact_mod_cast (p.length_takeUntil_le_length hz).trans hplen)
      have h2 : G.edist v u ≤ r₂ := (SimpleGraph.edist_anti hHG).trans hu
      change G.edist v z ≤ ((r₁ + r₂ : ℕ) : ℕ∞)
      calc G.edist v z ≤ G.edist v u + G.edist u z := SimpleGraph.edist_triangle
        _ ≤ r₂ + r₁ := add_le_add h2 h1
        _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by push_cast; ring
    let p' : L.Walk u w := p.transfer L (fun e he => by
      induction e using Sym2.ind with
      | h a b =>
        exact (SimpleGraph.mem_edgeSet L).2 ⟨p.adj_of_mem_edges he,
          hsuppT a (p.fst_mem_support_of_mem_edges he),
          hsuppT b (p.snd_mem_support_of_mem_edges he)⟩)
    have hwB : w ∉ B := fun h => hBR w h hwR
    have huw : u ≠ w := fun h => hwB (h ▸ hu)
    have hlen_pos : 0 < p.length := by
      rcases Nat.eq_zero_or_pos p.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) huw
      · exact h
    set c := p'.append p'.reverse with hc
    have hclen : c.length = 2 * p.length := by
      simp only [hc, p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_transfer]
      ring
    have hwc : w ∈ c.support :=
      (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inl p'.end_mem_support)
    obtain ⟨c', hc'len, hc'w⟩ := exists_closed_walk_pad c (by omega) hwc (r₁ - p.length)
    refine adjMatrix_pow_apply_self_add_one_le hKL _ u c' (by omega) fun p₀ hp₀ => hwB ?_
    refine support_subset_of_restr p₀ hu w ?_
    rw [← SimpleGraph.Walk.support_mapLe_eq_support hKL, ← hp₀]
    exact hc'w
  have hent : ∀ a b, y a * y b * (K.adjMatrix ℝ ^ (2 * r₁)) a b +
      y a * y b * (if a = b then 1 else 0) ≤ y a * y b * (L.adjMatrix ℝ ^ (2 * r₁)) a b := by
    intro a b
    by_cases ha : a ∈ B
    · by_cases hb : b ∈ B
      · have hyy : 0 ≤ y a * y b := mul_nonneg (hy0 a) (hy0 b)
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hyy
        split_ifs with hab
        · subst hab; exact hdiag a ha
        · simpa using adjMatrix_pow_apply_le_of_le hKL _ a b
      · simp [hyS b hb]
    · simp [hyS a ha]
  have hsum : y ⬝ᵥ ((K.adjMatrix ℝ ^ (2 * r₁)) *ᵥ y) + y ⬝ᵥ y ≤
      y ⬝ᵥ ((L.adjMatrix ℝ ^ (2 * r₁)) *ᵥ y) := by
    have hyy : y ⬝ᵥ y = ∑ a, ∑ b, y a * y b * (if a = b then 1 else 0) := by
      simp [dotProduct]
    rw [dot_mulVec_eq_sum, dot_mulVec_eq_sum, hyy, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => hent a b
  have hspec : y ⬝ᵥ ((L.adjMatrix ℝ ^ (2 * r₁)) *ᵥ y) ≤ topEig G T ^ (2 * r₁) * (y ⬝ᵥ y) :=
    dot_pow_mulVec_le (SimpleGraph.transpose_adjMatrix L) (topEig_nonneg G T)
      (fun z => abs_adjQuad_restr_le G T z) r₁ y
  rw [hpowK, hy1] at hsum
  rw [hy1, mul_one] at hspec
  exact le_trans hsum hspec

/-! ### Deleting a vertex set changes the multiplicity by at most its size -/

private lemma mem_ker_iff [DecidableEq V] (A : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ) :
    x ∈ LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - A)) ↔ A *ᵥ x = μ • x := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero, eq_comm]

/-- If `H ≤ G` agrees with `G` away from `R` and has no edge at `R`, then
$\dim\ker(\mu I - A_G) \le \dim\ker(\mu I - A_H) + |R|$. -/
private lemma finrank_ker_le_add [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (R : Finset V) (hHG : H ≤ G) (hHR : ∀ a b, H.Adj a b → a ∉ R)
    (hGH : ∀ a b, G.Adj a b → a ∉ R → b ∉ R → H.Adj a b) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ)))
        + R.card := by
  set KG := LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))
  set KH := LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ))
  let π : (V → ℝ) →ₗ[ℝ] (R → ℝ) := LinearMap.funLeft ℝ ℝ (fun i : R => (i : V))
  let f := π.comp KG.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ R.card :=
    (Submodule.finrank_le _).trans (by simp)
  have hmap : (LinearMap.ker f).map KG.subtype ≤ KH := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : ∀ i ∈ R, (x : V → ℝ) i = 0 := fun i hi => congrFun hx ⟨i, hi⟩
    have hxG := (mem_ker_iff _ μ _).1 x.2
    refine (mem_ker_iff _ μ _).2 ?_
    change H.adjMatrix ℝ *ᵥ (x : V → ℝ) = μ • (x : V → ℝ)
    ext a
    by_cases ha : a ∈ R
    · rw [Pi.smul_apply, hx0 a ha, smul_zero]
      simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      exact Finset.sum_eq_zero fun b _ => by
        have : ¬ H.Adj a b := fun h => hHR a b h ha
        simp [this]
    · rw [← congrFun hxG a]
      simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ R
      · simp [hx0 b hb]
      · have : H.Adj a b ↔ G.Adj a b := ⟨fun h => hHG h, fun h => hGH a b h ha hb⟩
        simp [this]
  have h3 : Module.finrank ℝ (LinearMap.ker f) ≤ Module.finrank ℝ KH := by
    rw [← Submodule.finrank_map_subtype_eq KG (LinearMap.ker f)]
    exact Submodule.finrank_mono hmap
  change Module.finrank ℝ KG ≤ Module.finrank ℝ KH + R.card
  omega

private lemma adjMatrix_pow_apply_self_eq_zero [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a : V} (ha : ∀ b, ¬ H.Adj a b) {k : ℕ} (hk : 1 ≤ k) :
    (H.adjMatrix ℝ ^ k) a a = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_eq_zero fun b _ => by simp [ha b]

/-! ### Nets and balls -/

/-- Lemma 4.2 (in a slightly weaker form): a connected graph on `n` vertices has an `r`-net of
size at most `n / (r + 1) + 1`. -/
private lemma exists_net (G : SimpleGraph V) (hG : G.Connected) (r : ℕ) :
    ∃ N : Finset V, (N.card : ℝ) ≤ Fintype.card V / (r + 1) + 1 ∧
      ∀ u, ∃ w ∈ N, G.edist u w ≤ r := by
  classical
  obtain ⟨w⟩ := hG.nonempty
  have hdesc : ∀ k u, k ≤ G.dist w u → ∃ x, G.dist w x = G.dist w u - k ∧ G.dist x u ≤ k := by
    intro k
    induction k with
    | zero => intro u _; exact ⟨u, by simp, by simp⟩
    | succ k ih =>
      intro u hu
      obtain ⟨x, hx1, hx2⟩ := ih u (by omega)
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x w
      cases p with
      | nil => simp at hx1; omega
      | cons h q =>
        rename_i x'
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
        have h1 : G.dist x' w ≤ q.length := SimpleGraph.dist_le q
        rw [SimpleGraph.dist_comm] at h1
        have h3 : G.dist x' x ≤ 1 := (SimpleGraph.dist_le h.symm.toWalk).trans (by simp)
        have h2 : G.dist w x ≤ G.dist w x' + G.dist x' x := hG.dist_triangle
        have h4 : G.dist x' u ≤ G.dist x' x + G.dist x u := hG.dist_triangle
        exact ⟨x', by omega, by omega⟩
  set d : V → ℕ := fun u => G.dist w u % (r + 1) with hd
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (r + 1))
    (fun i => (Finset.univ.filter (fun u => d u = i)).card) ⟨0, by simp⟩
  have hsum : ∑ j ∈ Finset.range (r + 1), (Finset.univ.filter (fun u => d u = j)).card =
      Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise
      (fun u _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega)))).symm
  have hle : (r + 1) * (Finset.univ.filter (fun u => d u = i)).card ≤ Fintype.card V := by
    have := Finset.card_nsmul_le_sum (Finset.range (r + 1))
      (fun j => (Finset.univ.filter (fun u => d u = j)).card) _ (fun j hj => hmin j hj)
    simpa [hsum] using this
  have hi' : i < r + 1 := Finset.mem_range.1 hi
  refine ⟨insert w (Finset.univ.filter (fun u => d u = i)), ?_, ?_⟩
  · have hc : ((Finset.univ.filter (fun u => d u = i)).card : ℝ) ≤ Fintype.card V / (r + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((r + 1) * (Finset.univ.filter (fun u => d u = i)).card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast hle
      linarith
    have := Finset.card_insert_le w (Finset.univ.filter (fun u => d u = i))
    have : ((insert w (Finset.univ.filter (fun u => d u = i))).card : ℝ) ≤
        (Finset.univ.filter (fun u => d u = i)).card + 1 := by exact_mod_cast this
    linarith
  · intro u
    by_cases hu : G.dist w u < i
    · refine ⟨w, Finset.mem_insert_self _ _, ?_⟩
      rw [← (hG u w).coe_dist_eq_edist, SimpleGraph.dist_comm]
      exact_mod_cast (by omega : G.dist w u ≤ r)
    · set t := G.dist w u with ht
      set m := (t - i) % (r + 1) with hm
      have hm1 : m ≤ t - i := Nat.mod_le _ _
      have hm2 : m < r + 1 := Nat.mod_lt _ (by omega)
      obtain ⟨x, hx1, hx2⟩ := hdesc m u (by omega)
      refine ⟨x, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), ?_⟩
      · have hdm := Nat.mod_add_div (t - i) (r + 1)
        have : G.dist w x = i + (r + 1) * ((t - i) / (r + 1)) := by omega
        simp only [hd, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
      · rw [← (hG u x).coe_dist_eq_edist, SimpleGraph.dist_comm]
        exact_mod_cast (by omega : G.dist x u ≤ r)

/-- Balls of radius `t` in a graph of maximum degree `Δ` have at most `(Δ + 1) ^ t` vertices. -/
private lemma card_ball_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) (t : ℕ) :
    (Finset.univ.filter (fun u => G.edist v u ≤ t)).card ≤ (Δ + 1) ^ t := by
  classical
  induction t with
  | zero =>
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff] at ha hb
    exact ha.symm.trans hb
  | succ t ih =>
    have hsub : Finset.univ.filter (fun u => G.edist v u ≤ (t + 1 : ℕ)) ⊆
        (Finset.univ.filter (fun u => G.edist v u ≤ t)).biUnion
          (fun a => insert a (G.neighborFinset a)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hne : G.edist u v ≠ ⊤ := by
        rw [SimpleGraph.edist_comm]; exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      cases p with
      | nil => exact ⟨_, by simp, Or.inl rfl⟩
      | cons h q =>
        rename_i a
        refine ⟨a, ?_, Or.inr h.symm⟩
        rw [SimpleGraph.edist_comm] at hu
        rw [← hp] at hu
        have hq : q.length ≤ t := by
          simp only [SimpleGraph.Walk.length_cons] at hu; exact_mod_cast (by exact_mod_cast hu :
            q.length + 1 ≤ t + 1) |> Nat.le_of_succ_le_succ
        rw [SimpleGraph.edist_comm]
        exact (SimpleGraph.edist_le q).trans (by exact_mod_cast hq)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Finset.univ.filter (fun u => G.edist v u ≤ t),
          (insert a (G.neighborFinset a)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.univ.filter (fun u => G.edist v u ≤ t), (Δ + 1) := by
        refine Finset.sum_le_sum fun a _ => (Finset.card_insert_le _ _).trans ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hΔ a) 1
      _ = (Finset.univ.filter (fun u => G.edist v u ≤ t)).card * (Δ + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ + 1) ^ t * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (t + 1) := (pow_succ _ _).symm

/-! ### Few vertices with large local spectral radius -/

/-- A family of vectors that is orthonormal and also orthogonal for the adjacency form, with
Rayleigh quotients above `μ`, spans a subspace on which the form exceeds `μ`; hence it has at
most `p` members. -/
private lemma card_le_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℕ} {μ : ℝ}
    (hW : ∀ W : Submodule ℝ (V → ℝ),
      (∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) → Module.finrank ℝ W ≤ p)
    (f : ι → V → ℝ) (t : ι → ℝ) (ht : ∀ i, μ < t i)
    (hdot : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (hquad : ∀ i j, f i ⬝ᵥ (G.adjMatrix ℝ *ᵥ f j) = if i = j then t i else 0) :
    Fintype.card ι ≤ p := by
  classical
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun z => f j ⬝ᵥ z) hg
    simpa [dotProduct_sum, dotProduct_smul, hdot] using this
  rw [← finrank_span_eq_card hli]
  refine hW _ fun x hx hx0 => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  have hxx : (∑ i, c i • f i) ⬝ᵥ (∑ i, c i • f i) = ∑ i, c i ^ 2 := by
    simp [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hdot, sq]
  have hq : adjQuad G (∑ i, c i • f i) = ∑ i, c i ^ 2 * t i := by
    simp only [adjQuad, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, hquad, smul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hxx, hq, Finset.mul_sum]
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by simp [h])
  have hci : 0 < c i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
  exact Finset.sum_lt_sum (fun j _ => by nlinarith [sq_nonneg (c j), ht j])
    ⟨i, Finset.mem_univ _, by nlinarith [ht i]⟩

omit [Fintype V] in
private lemma not_le_edist_of_close {G : SimpleGraph V} {i j a b : V} {r : ℕ}
    (ha : G.edist i a ≤ r) (hb : G.edist j b ≤ r) (hab : G.edist a b ≤ 1) :
    ¬ ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.edist i j := by
  intro h
  have h1 : G.edist i j ≤ ((2 * r + 1 : ℕ) : ℕ∞) :=
    calc G.edist i j ≤ G.edist i a + G.edist a j := SimpleGraph.edist_triangle
      _ ≤ G.edist i a + (G.edist a b + G.edist b j) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ r + (1 + r) := add_le_add ha (add_le_add hab (by rw [SimpleGraph.edist_comm]; exact hb))
      _ = ((2 * r + 1 : ℕ) : ℕ∞) := by push_cast; ring
  have h2 : 2 * r + 2 ≤ 2 * r + 1 := by exact_mod_cast h.trans h1
  omega

omit [Fintype V] in
private lemma natCast_add_two_le {e : ℕ∞} {r : ℕ} (h : ¬ e ≤ ((2 * r + 1 : ℕ) : ℕ∞)) :
    ((2 * r + 2 : ℕ) : ℕ∞) ≤ e := by
  rw [not_le] at h
  calc ((2 * r + 2 : ℕ) : ℕ∞) = ((2 * r + 1 : ℕ) : ℕ∞) + 1 := by push_cast; ring
    _ ≤ e := (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2 h

/-- The vertices whose `r`-ball has top eigenvalue above `μ` number at most
`p (Δ + 1) ^ (2 r + 1)`: a maximal `2(r + 1)`-separated subset of them carries an
`|U₀|`-dimensional subspace on which the adjacency form exceeds `μ`, and its
`(2 r + 1)`-balls cover them. -/
private lemma card_U_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ p : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ)
    {μ : ℝ} (hW : ∀ W : Submodule ℝ (V → ℝ),
      (∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) → Module.finrank ℝ W ≤ p) (r : ℕ) :
    (Finset.univ.filter (fun v => μ < topEig G {u | G.edist v u ≤ r})).card ≤
      p * (Δ + 1) ^ (2 * r + 1) := by
  classical
  set U := Finset.univ.filter (fun v => μ < topEig G {u | G.edist v u ≤ r}) with hUdef
  set P : Finset V → Prop := fun S =>
    S ⊆ U ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.edist a b with hP
  obtain ⟨U₀, hU₀, hmax⟩ := Finset.exists_max_image (U.powerset.filter P) Finset.card
    ⟨∅, by simp [hP]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU₀
  obtain ⟨hU₀U, hsep⟩ := hU₀.2
  have hcover : U ⊆ U₀.biUnion
      (fun a => Finset.univ.filter (fun u => G.edist a u ≤ (2 * r + 1 : ℕ))) := by
    intro u hu
    rw [Finset.mem_biUnion]
    by_cases huU₀ : u ∈ U₀
    · exact ⟨u, huU₀, by simp⟩
    · by_contra hcon
      push Not at hcon
      have hfar : ∀ b ∈ U₀, ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.edist b u := fun b hb =>
        natCast_add_two_le (by simpa using hcon b hb)
      have hPins : P (insert u U₀) := by
        refine ⟨Finset.insert_subset hu hU₀U, ?_⟩
        intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · rw [SimpleGraph.edist_comm]; exact hfar b hb
        · exact hfar a ha
        · exact hsep a ha b hb hab
      have := hmax (insert u U₀) (by
        rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hPins.1, hPins⟩)
      rw [Finset.card_insert_of_notMem huU₀] at this
      omega
  have hex : ∀ i : V, ∃ x : V → ℝ, SupportedOn {u | G.edist i u ≤ r} x ∧ (∀ v, 0 ≤ x v) ∧
      x ⬝ᵥ x = 1 ∧ adjQuad G x = topEig G {u | G.edist i u ≤ r} :=
    fun i => exists_nonneg_eq_topEig G ⟨i, by simp⟩
  choose f hfS hf0 hf1 hfq using hex
  have hU₀p : U₀.card ≤ p := by
    rw [← Fintype.card_coe]
    refine card_le_of_orthogonal G hW (fun i : U₀ => f i)
      (fun i : U₀ => topEig G {u | G.edist (i : V) u ≤ r}) (fun i => ?_) (fun i j => ?_)
      (fun i j => ?_)
    · have := hU₀U i.2
      simpa [hUdef] using this
    · split_ifs with hij
      · subst hij; exact hf1 i
      · have hne : (i : V) ≠ j := fun h => hij (Subtype.ext h)
        simp only [dotProduct]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hia : G.edist i a ≤ r
        · by_cases hja : G.edist j a ≤ r
          · exact absurd (hsep i i.2 j j.2 hne) (not_le_edist_of_close hia hja (by simp))
          · simp [hfS j a hja]
        · simp [hfS i a hia]
    · split_ifs with hij
      · subst hij; exact hfq i
      · have hne : (i : V) ≠ j := fun h => hij (Subtype.ext h)
        rw [dot_mulVec_eq_sum]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hia : G.edist i a ≤ r
        · by_cases hjb : G.edist j b ≤ r
          · by_cases hab : G.Adj a b
            · exact absurd (hsep i i.2 j j.2 hne) (not_le_edist_of_close hia hjb
                ((SimpleGraph.edist_le hab.toWalk).trans (by simp)))
            · simp [hab]
          · simp [hfS j b hjb]
        · simp [hfS i a hia]
  calc U.card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ a ∈ U₀, (Finset.univ.filter (fun u => G.edist a u ≤ (2 * r + 1 : ℕ))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ U₀, (Δ + 1) ^ (2 * r + 1) :=
      Finset.sum_le_sum fun a _ => card_ball_le G hΔ a _
    _ = U₀.card * (Δ + 1) ^ (2 * r + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ p * (Δ + 1) ^ (2 * r + 1) := Nat.mul_le_mul_right _ hU₀p

end Helpers

/-- **Sublinear eigenvalue multiplicity.** Fix $\Delta, p \in \mathbb{N}$, $\mu > 0$ and
$\varepsilon > 0$. There is $n_0$ such that for every connected finite simple graph $G$ with at
least $n_0$ vertices and maximum degree at most $\Delta$, in which every subspace $W$ with
$x^\top A_G x > \mu\, x^\top x$ for all nonzero $x \in W$ has dimension at most $p$, one has
$\dim\ker(\mu I - A_G) \le \varepsilon\, |V(G)|$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Theorem 2.2 (the source proves the bound
$O_{\Delta,p}(n/\log\log n)$; this $o(n)$ form is derived here by the same argument). -/
theorem exists_finrank_ker_le (Δ p : ℕ) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v ≤ Δ) →
      (∀ W : Submodule ℝ (V → ℝ),
        (∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) → Module.finrank ℝ W ≤ p) →
      n₀ ≤ Fintype.card V →
      (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) :
        ℝ) ≤ ε * Fintype.card V := by
  -- radii: `1 / (r₁ + 1) ≤ ε / 4` and `(1 - μ ^ (-2 r₁)) ^ q ≤ ε / 4`, `r₂ = r₁ q`
  obtain ⟨r₁, hr₁1, hr₁⟩ : ∃ r₁ : ℕ, 1 ≤ r₁ ∧ (1 : ℝ) / (r₁ + 1) ≤ ε / 4 := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 4)
    refine ⟨k + 1, by omega, le_trans ?_ hk.le⟩
    gcongr
    linarith
  obtain ⟨q, hq1, hq⟩ : ∃ q : ℕ, 1 ≤ q ∧
      (1 ≤ μ ^ (2 * r₁) → (μ ^ (2 * r₁) - 1) ^ q ≤ ε / 4 * (μ ^ (2 * r₁)) ^ q) := by
    by_cases h1 : 1 ≤ μ ^ (2 * r₁)
    · have ha : 0 < μ ^ (2 * r₁) := by positivity
      obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 4)
        (show (μ ^ (2 * r₁) - 1) / μ ^ (2 * r₁) < 1 by rw [div_lt_one ha]; linarith)
      refine ⟨q + 1, by omega, fun _ => ?_⟩
      have h0 : 0 ≤ (μ ^ (2 * r₁) - 1) / μ ^ (2 * r₁) := div_nonneg (by linarith) ha.le
      have h1' : (μ ^ (2 * r₁) - 1) / μ ^ (2 * r₁) ≤ 1 := (div_le_one ha).2 (by linarith)
      have := (pow_le_pow_of_le_one h0 h1' (Nat.le_succ q)).trans hq.le
      rwa [div_pow, div_le_iff₀ (by positivity)] at this
    · exact ⟨1, le_rfl, fun h => absurd h h1⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℕ, r₂ = r₁ * q := ⟨_, rfl⟩
  have hr₂1 : 1 ≤ 2 * r₂ := by rw [hr₂]; nlinarith
  -- the threshold
  set C : ℝ := 1 + (p : ℝ) * ((Δ : ℝ) + 1) ^ (2 * (r₁ + r₂) + 1) with hC
  refine ⟨⌈4 * C / ε⌉₊, ?_⟩
  intro V _ _ G _ hG hΔ hW hn
  classical
  have hnC : C ≤ ε / 4 * Fintype.card V := by
    have := (Nat.le_ceil (4 * C / ε)).trans (by exact_mod_cast hn :
      (⌈4 * C / ε⌉₊ : ℝ) ≤ Fintype.card V)
    rw [div_le_iff₀ hε] at this
    linarith
  -- (2) an `r₁`-net
  obtain ⟨N, hNcard, hNnet⟩ := exists_net G hG r₁
  -- (1) the vertices with large local spectral radius
  have hU := card_U_le G hΔ hW (r₁ + r₂)
  set U := Finset.univ.filter (fun v => μ < topEig G {u | G.edist v u ≤ (r₁ + r₂ : ℕ)})
    with hUdef
  -- (3) delete `R = N ∪ U`
  set R := N ∪ U with hR
  obtain ⟨H, hHG, hHR, hGH⟩ : ∃ H : SimpleGraph V, H ≤ G ∧ (∀ a b, H.Adj a b → a ∉ R) ∧
      (∀ a b, G.Adj a b → a ∉ R → b ∉ R → H.Adj a b) :=
    ⟨restr G (↑R)ᶜ, restr_le _ _, fun _ _ h => h.2.1, fun _ _ h ha hb => ⟨h, ha, hb⟩⟩
  have hker := finrank_ker_le_add G H R hHG hHR hGH μ
  have hnet : ∀ u, ∃ w ∈ (R : Set V), G.edist u w ≤ r₁ := fun u => by
    obtain ⟨w, hw, hwu⟩ := hNnet u
    exact ⟨w, Finset.mem_coe.2 (Finset.mem_union_left _ hw), hwu⟩
  -- (4) local spectral radii in `H`
  have hdiag : ∀ v, (H.adjMatrix ℝ ^ (2 * r₂)) v v ≤ ε / 4 * (μ ^ (2 * r₁)) ^ q := by
    intro v
    by_cases hv : v ∈ R
    · rw [adjMatrix_pow_apply_self_eq_zero H (fun b h => hHR v b h hv) hr₂1]
      positivity
    · have h43 := topEig_pow_add_one_le G H hHG (R : Set V) hHR hnet r₂ (v := v)
        (by simpa using hv)
      have hvU : v ∉ U := fun h => hv (Finset.mem_union_right _ h)
      have hT : topEig G {u | G.edist v u ≤ (r₁ + r₂ : ℕ)} ≤ μ := by
        simpa [hUdef] using hvU
      have hTa := pow_le_pow_left₀ (topEig_nonneg G _) hT (2 * r₁)
      have hB0 := topEig_nonneg H {u | H.edist v u ≤ r₂}
      have hB0' := pow_nonneg hB0 (2 * r₁)
      have ha1 : 1 ≤ μ ^ (2 * r₁) := by linarith
      calc (H.adjMatrix ℝ ^ (2 * r₂)) v v ≤ topEig H {u | H.edist v u ≤ r₂} ^ (2 * r₂) :=
            adjMatrix_pow_apply_self_le H v r₂
        _ = (topEig H {u | H.edist v u ≤ r₂} ^ (2 * r₁)) ^ q := by
            rw [← pow_mul, hr₂, mul_assoc]
        _ ≤ (μ ^ (2 * r₁) - 1) ^ q := pow_le_pow_left₀ hB0' (by linarith) q
        _ ≤ ε / 4 * (μ ^ (2 * r₁)) ^ q := hq ha1
  -- (5) the multiplicity in `H`
  have hKH : (Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (μ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ))) : ℝ) ≤ ε / 4 * Fintype.card V := by
    have htr := finrank_ker_mul_pow_le_trace H μ r₂
    have hsum : ∑ v, (H.adjMatrix ℝ ^ (2 * r₂)) v v ≤
        (ε / 4 * Fintype.card V) * (μ ^ (2 * r₁)) ^ q := by
      calc _ ≤ ∑ _v : V, ε / 4 * (μ ^ (2 * r₁)) ^ q := Finset.sum_le_sum fun v _ => hdiag v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hμ' : μ ^ (2 * r₂) = (μ ^ (2 * r₁)) ^ q := by rw [← pow_mul, hr₂, mul_assoc]
    rw [hμ'] at htr
    exact le_of_mul_le_mul_right (htr.trans hsum) (by positivity)
  -- (6) counting
  have hRcard : (R.card : ℝ) ≤ N.card + U.card := by exact_mod_cast Finset.card_union_le N U
  have hUcard : (U.card : ℝ) ≤ (p : ℝ) * ((Δ : ℝ) + 1) ^ (2 * (r₁ + r₂) + 1) := by
    exact_mod_cast hU
  have hN' : (N.card : ℝ) ≤ ε / 4 * Fintype.card V + 1 := by
    have : (Fintype.card V : ℝ) / (r₁ + 1) ≤ ε / 4 * Fintype.card V := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg _)
    linarith
  have hfin : (Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) : ℝ) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        (μ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ))) + R.card := by
    exact_mod_cast hker
  have hεn : 0 ≤ ε * Fintype.card V := mul_nonneg hε.le (Nat.cast_nonneg _)
  linarith

end MathlibExt.Combinatorics.EquiangularLines
