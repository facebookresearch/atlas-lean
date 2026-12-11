/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.InformationTheory.Hamming

/-!
# Distance amplification with inner coding and graph routing

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5.2, Definition 11.5.9 and Lemma 11.5.10, pp. 222–224.
-/

public section

namespace Cslib.CodingTheory.CodedGraphAmplification

open Finset Real MathlibExt.Combinatorics.SpectralExpander

variable {V M A Γ : Type*} {B : ℕ} (G : SimpleGraph V)

private abbrev Ports (G : SimpleGraph V) (B : ℕ) := (i : V) → Fin B ≃ G.neighborSet i

private def receive (L : Ports G B) (w : V → Fin B → Γ) (j : V) (i : G.neighborSet j) : Γ :=
  w i.val ((L i.val).symm ⟨j, G.adj_symm i.property⟩)

/-- **Inner coding with port routing.** Let $G$ be a simple graph in which every vertex has $B$
neighbors. For each vertex choose two bijections from the $B$ port indices to its neighbors.
An outer encoder assigns one letter per vertex to a message; an inner encoder turns each
letter into $B$ symbols. Send each inner symbol along its left port. At each destination
collect a tuple in the order given by its right ports.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5.2, Definition 11.5.9 and Lemma 11.5.10, pp. 222–224 (encoder
on the double cover). -/
@[expose] def encode (L R : (v : V) → Fin B ≃ G.neighborSet v) (outer : M → V → A)
    (inner : A → Fin B → Γ) (x : M) (j : V) (b : Fin B) : Γ :=
  let i := R j b
  inner (outer x i.val) ((L i.val).symm ⟨j, G.adj_symm i.property⟩)

/-- **Port routing on an edge.** In a simple graph of degree $B$ with left and right
bijections
between ports and neighbors at each vertex, choose any outer message encoder and any
length-$B$ inner letter encoder. For any message and adjacent vertices $i,j$, the output
symbol at the right port of $j$ facing $i$ equals the inner symbol sent on the left port of
$i$ facing $j$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5.2, Definition 11.5.8, p. 221 (the routing identity is the defining
clause of $G$-mixing; the book defines this over a finite field $\mathbb{F}_q$, and the version here
for arbitrary alphabets is proved here) and Definition 11.5.9, p. 222. -/
theorem encode_at_edge (L R : (v : V) → Fin B ≃ G.neighborSet v) (outer : M → V → A)
    (inner : A → Fin B → Γ) (x : M) {i j : V} (hij : G.Adj i j) :
    encode G L R outer inner x j ((R j).symm ⟨i, G.adj_symm hij⟩) =
      inner (outer x i) ((L i).symm ⟨j, hij⟩) := by
  change receive G L (fun u ↦ inner (outer x u)) j ((R j) ((R j).symm ⟨i,G.adj_symm hij⟩)) = _
  rw [Equiv.apply_symm_apply]
  rfl

variable [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] in
private theorem edges_sum (S T : Finset V) :
    (G.interedges S T).card = ∑ i ∈ S, (T.filter (G.Adj i)).card := by
  simp only [SimpleGraph.interedges_def, card_filter, sum_product]

variable [DecidableEq A] [DecidableEq Γ]

private theorem support_edges (L R : Ports G B) (outer : M → V → A) (inner : A → Fin B → Γ)
    (x y : M) {δ : ℝ} (hinner : ∀ a b, a ≠ b → δ * B ≤ (hammingDist (inner a) (inner b) : ℝ)) :
    let S := univ.filter (fun i ↦ outer x i ≠ outer y i)
    let T := univ.filter (fun j ↦ encode G L R outer inner x j ≠ encode G L R outer inner y j)
    δ * B * S.card ≤ ((G.interedges S T).card : ℝ) := by
  intro S T
  have at_vertex (i : V) (hi : i ∈ S) : δ * B ≤ ((T.filter (G.Adj i)).card : ℝ) := by
    apply (hinner _ _ (mem_filter.mp hi).2).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun k ↦ (L i k).val) _
      (Subtype.val_injective.comp (L i).injective).injOn
    intro k hk
    let j := L i k
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun he ↦ ?_⟩, j.property⟩
    have h := congrFun he ((R j.val).symm ⟨i, G.adj_symm j.property⟩)
    rw [encode_at_edge G L R outer inner x j.property,
      encode_at_edge G L R outer inner y j.property] at h
    exact (mem_filter.mp hk).2 (by simpa only [j, Subtype.coe_eta, Equiv.symm_apply_apply] using h)
  calc _ = ∑ _i ∈ S, δ * B := by simp [mul_comm, nsmul_eq_mul]
       _ ≤ ∑ i ∈ S, ((T.filter (G.Adj i)).card : ℝ) := sum_le_sum at_vertex
       _ = _ := by rw [edges_sum]; push_cast; rfl

private theorem density_bound {d N s t e lam ε δout δin : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hδ : 0 < δout) (hs : δout * N ≤ s) (ht : t ≤ N) (hε : 0 ≤ ε)
    (hlam : lam ≤ ε * √δout) (hedge : δin * d * s ≤ e)
    (hmix : |e - d * s * t / N| ≤ d * lam * √(s * t)) : δin - ε ≤ t / N := by
  have hsp : 0 < s := (mul_pos hδ hN).trans_le hs
  have sq : δout*(s*t) ≤ s^2 := calc
    _ = s*(δout*t) := by ring
    _ ≤ s*(δout*N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hδ.le) hsp.le
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hs hsp.le
  have herr : lam*√(s*t) ≤ ε*s := calc
    _ ≤ (ε*√δout)*√(s*t) := mul_le_mul_of_nonneg_right hlam (sqrt_nonneg _)
    _ = ε*√(δout*(s*t)) := by rw [Real.sqrt_mul hδ.le]; ring
    _ ≤ ε*√(s^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt sq) hε
    _ = _ := by rw [Real.sqrt_sq hsp.le]
  have hm := abs_le.mp hmix |>.2
  have hscaled := mul_le_mul_of_nonneg_left herr hd.le
  have h : d*s*δin ≤ d*s*(t/N+ε) := calc
    _ = δin*d*s := by ring
    _ ≤ e := hedge
    _ ≤ d*s*t/N + d*(lam*√(s*t)) := by rw [← mul_assoc]; linarith only [hm]
    _ ≤ d*s*t/N + d*(ε*s) := add_le_add le_rfl hscaled
    _ = _ := by ring
  linarith [(mul_le_mul_iff_of_pos_left (mul_pos hd hsp)).mp h]

/-- **Distance after graph routing.** Let $G$ be a finite simple graph on $N>0$ vertices of degree
$B>0$, with left and right port orderings at each vertex. Assume its normalized adjacency
operator has norm at most $\rho$ on vectors of coordinate sum zero. The outer encoder
separates distinct messages on at least a fraction $\delta_o>0$ of vertices. The inner encoder
of length $B$ separates distinct outer letters on at least a fraction $\delta_i$ of ports. If
$\varepsilon\ge0$ and $\rho\le\varepsilon\sqrt{\delta_o}$, distinct messages differ on at
least a fraction $\delta_i-\varepsilon$ of right-side tuples after routing. A tuple differs if
any of its ports differs; the letter and symbol alphabets have decidable equality.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5.2, Lemma 11.5.10, pp. 222–224, which states this distance bound
for $\mathbb F_2$-linear codes over $\mathbb F_{2^s}$; the version for arbitrary encoders and
alphabets is proved here. -/
theorem relativeDistance_le_encode [Nonempty V] (L R : (v : V) → Fin B ≃ G.neighborSet v)
    (outer : M → V → A) (inner : A → Fin B → Γ) {ρ ε δo δi : ℝ}
    (hG : IsSpectralExpander G B ρ) (hB : 0 < B) (hδo : 0 < δo) (hε : 0 ≤ ε)
    (hρ : ρ ≤ ε * √δo)
    (ho : ∀ x y, x ≠ y → δo ≤ (hammingDist (outer x) (outer y) : ℝ) / Fintype.card V)
    (hi : ∀ a b, a ≠ b → δi ≤ (hammingDist (inner a) (inner b) : ℝ) / B)
    {x y : M} (hxy : x ≠ y) :
    δi - ε ≤ (hammingDist (encode G L R outer inner x) (encode G L R outer inner y) : ℝ) /
      Fintype.card V := by
  let S := univ.filter fun i ↦ outer x i ≠ outer y i
  let T := univ.filter fun j ↦ encode G L R outer inner x j ≠ encode G L R outer inner y j
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact density_bound hB' hN hδo ((le_div_iff₀ hN).mp (ho _ _ hxy))
    (Nat.cast_le.mpr T.card_le_univ) hε hρ
    (support_edges G L R outer inner x y (fun a b hab ↦ (le_div_iff₀ hB').mp (hi a b hab)))
    (abs_card_interedges_sub_le hG S T)

end Cslib.CodingTheory.CodedGraphAmplification
