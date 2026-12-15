/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.LargeEdges
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Neighbourhoods of edges in linear hypergraphs and Proposition 6.3

Counting facts about the neighbourhood $N_H(e)$ of an edge $e$ of a linear hypergraph $H$, used
in Section 6 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), and the
proof of Proposition 6.3 there.

## Main results

* `IsLinear.sum_card_sub_one_le_of_subset_nbrs`: $\sum_{f \in S} (|f| - 1) \le |e|(n - |e|)$ for
  every set $S \subseteq N_H(e)$.
* `IsLinear.card_le_mul_of_subset_nbrs_inter`: common neighbours of $e$ and $f$ that meet them in
  distinct vertices number at most $|e||f|$.
* `IsLinear.card_large_nbrs_bounds`: the two counting bounds of Proposition 6.3, for every
  linear hypergraph.
* `ErdosFaberLovasz.prop_6_3`: Proposition 6.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

/-- **Neighbours meet in one vertex.** In a linear hypergraph $H$, every $f \in N_H(e)$ meets the
edge $e$ in exactly one vertex. -/
private theorem IsLinear.card_inter_eq_one_of_mem_nbrs (hH : IsLinear H) {e f : Finset V}
    (he : e ∈ H) (hf : f ∈ nbrs H e) : #(f ∩ e) = 1 := by
  rw [mem_nbrs] at hf
  have h1 := hH f hf.1 e he hf.2.1
  have h2 := hf.2.2.card_pos
  omega

/-- **Pairs leaving an edge.** Let $H$ be a linear hypergraph (any two distinct edges share at
most one vertex) on a finite set of $n$ vertices, let $e \in H$, and let $S$ be a set of
neighbours of $e$, that is, of edges $f \in H$ with $f \ne e$ and $f \cap e \ne \emptyset$. Then
$\sum_{f \in S} (|f| - 1) \le |e|(n - |e|)$; both differences are nonnegative, since every
$f \in S$ is nonempty and $|e| \le n$. -/
theorem IsLinear.sum_card_sub_one_le_of_subset_nbrs [Fintype V] (hH : IsLinear H) {e : Finset V}
    (he : e ∈ H) {S : Finset (Finset V)} (hS : S ⊆ nbrs H e) :
    ∑ f ∈ S, (#f - 1) ≤ #e * (Fintype.card V - #e) := by
  have hcard : ∀ f ∈ S, #((f \ e) ×ˢ (f ∩ e)) = #f - 1 := by
    intro f hf
    have h1 := hH.card_inter_eq_one_of_mem_nbrs he (hS hf)
    have h2 := card_sdiff_add_card_inter f e
    rw [card_product, h1]
    omega
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint fun f => (f \ e) ×ˢ (f ∩ e) := by
    intro f hf g hg hfg
    rw [Function.onFun, disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    rw [mem_product, mem_sdiff, mem_inter] at h1 h2
    have huv : u ≠ v := fun h => h1.1.2 (h ▸ h1.2.2)
    have hsub : ({u, v} : Finset V) ⊆ f ∩ g := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨h1.1.1, h2.1.1⟩
      · exact mem_inter.2 ⟨h1.2.1, h2.2.1⟩
    have h3 := card_le_card hsub
    rw [card_pair huv] at h3
    have h4 := hH f (mem_nbrs.1 (hS hf)).1 g (mem_nbrs.1 (hS hg)).1 hfg
    omega
  calc ∑ f ∈ S, (#f - 1) = ∑ f ∈ S, #((f \ e) ×ˢ (f ∩ e)) := (sum_congr rfl hcard).symm
    _ = #(S.biUnion fun f => (f \ e) ×ˢ (f ∩ e)) := (card_biUnion hdisj).symm
    _ ≤ #((univ \ e) ×ˢ e) := card_le_card fun p hp => by
        obtain ⟨f, -, hp⟩ := mem_biUnion.1 hp
        rw [mem_product, mem_sdiff, mem_inter] at hp
        exact mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, hp.1.2⟩, hp.2.2⟩
    _ = #e * (Fintype.card V - #e) := by
        rw [card_product, card_univ_sdiff, mul_comm]

/-- **Common neighbours through distinct vertices.** Let $H$ be a linear hypergraph (any two
distinct edges share at most one vertex) and let $e, f$ be finite sets of vertices, not
necessarily edges of $H$. Let $T$ be a set of edges $g \in H$ each of which is a neighbour of
both $e$ and $f$ ($g \ne e$, $g \ne f$, and $g$ meets both $e$ and $f$) such that $u \ne w$
whenever $u \in g \cap e$ and $w \in g \cap f$. Then $|T| \le |e||f|$. -/
theorem IsLinear.card_le_mul_of_subset_nbrs_inter (hH : IsLinear H) {e f : Finset V}
    {T : Finset (Finset V)} (hT : T ⊆ nbrs H e ∩ nbrs H f)
    (hdist : ∀ g ∈ T, ∀ u ∈ g ∩ e, ∀ w ∈ g ∩ f, u ≠ w) : #T ≤ #e * #f := by
  rw [← card_product]
  refine card_le_card_of_forall_subsingleton (fun g p => p.1 ∈ g ∧ p.2 ∈ g) ?_ ?_
  · intro g hg
    have hge := mem_nbrs.1 (mem_inter.1 (hT hg)).1
    have hgf := mem_nbrs.1 (mem_inter.1 (hT hg)).2
    obtain ⟨u, hu⟩ := hge.2.2
    obtain ⟨w, hw⟩ := hgf.2.2
    exact ⟨(u, w), mem_product.2 ⟨(mem_inter.1 hu).2, (mem_inter.1 hw).2⟩,
      (mem_inter.1 hu).1, (mem_inter.1 hw).1⟩
  · intro p hp g hg g' hg'
    simp only [Set.mem_ofPred_eq] at hg hg'
    by_contra hne
    have hp' := mem_product.1 hp
    have huw : p.1 ≠ p.2 :=
      hdist g hg.1 p.1 (mem_inter.2 ⟨hg.2.1, hp'.1⟩) p.2 (mem_inter.2 ⟨hg.2.2, hp'.2⟩)
    have hsub : ({p.1, p.2} : Finset V) ⊆ g ∩ g' := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hg.2.1, hg'.2.1⟩
      · exact mem_inter.2 ⟨hg.2.2, hg'.2.2⟩
    have h3 := card_le_card hsub
    rw [card_pair huw] at h3
    have h4 := hH g (mem_nbrs.1 (mem_inter.1 (hT hg.1)).1).1 g'
      (mem_nbrs.1 (mem_inter.1 (hT hg'.1)).1).1 hne
    omega

end MathlibExt.Combinatorics.LinearHypergraph

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

/-- The real-number core of Proposition 6.3. -/
private lemma prop63_real {n r α₁ α₂ τ A B S₁ S₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hr : 1 + α₂ < r) (hn : r ≤ n) (hA : 0 ≤ A)
    (h1 : A * ((1 + α₁) * r - 1) ≤ S₁) (h2 : B * (r / (1 + α₂) - 1) ≤ S₂)
    (hS : S₁ + S₂ ≤ r * (n - r)) :
    (1 + α₁) * A + B / (1 + α₂) ≤ n + (1 + α₂) * n / (r - 1 - α₂) ∧
      ((1 - τ) * n ≤ A + B → 0 < α₁ →
        A ≤ (τ + (1 + α₂) * (1 + α₂ * r) / (r - 1 - α₂)) * (n / α₁)) := by
  have hp : 0 < 1 + α₂ := by linarith
  have hd : 0 < r - 1 - α₂ := by linarith
  have hr0 : 0 < r := by linarith
  have hpne := hp.ne'
  have hdne := hd.ne'
  obtain ⟨w, hw0, rfl⟩ : ∃ w, 0 ≤ w ∧ n = w * (r - 1 - α₂) :=
    ⟨n / (r - 1 - α₂), div_nonneg (by linarith) hd.le, (div_mul_cancel₀ n hdne).symm⟩
  have h2' : B * (r - 1 - α₂) ≤ (1 + α₂) * S₂ := by
    have e : B * (r / (1 + α₂) - 1) * (1 + α₂) = B * (r - 1 - α₂) := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right h2 hp.le
    rw [e] at this
    linarith
  have h1' := mul_le_mul_of_nonneg_left h1 hp.le
  have hS' := mul_le_mul_of_nonneg_left hS hp.le
  have G : (1 + α₂) * (A * ((1 + α₁) * r - 1)) + B * (r - 1 - α₂) ≤
      (1 + α₂) * r * (w * (r - 1 - α₂)) := by
    nlinarith [mul_nonneg hp.le (mul_self_nonneg r)]
  have hAB : A + B ≤ (1 + α₂) * r * w := by
    have : (A + B) * (r - 1 - α₂) ≤ (1 + α₂) * r * w * (r - 1 - α₂) := by
      nlinarith [mul_nonneg (mul_nonneg hA hr0.le) hα₁, mul_nonneg (mul_nonneg hA hr0.le) hα₂,
        mul_nonneg (mul_nonneg (mul_nonneg hA hr0.le) hα₁) hα₂]
    exact le_of_mul_le_mul_right this hd
  have hi : (1 + α₁) * A + B / (1 + α₂) ≤ w * (r - 1 - α₂) + (1 + α₂) * w := by
    have e : ((1 + α₁) * A + B / (1 + α₂)) * ((1 + α₂) * r) =
        (1 + α₂) * r * (1 + α₁) * A + r * B := by
      field_simp
    refine le_of_mul_le_mul_right ?_ (mul_pos hp hr0)
    rw [e]
    have := mul_le_mul_of_nonneg_left hAB hp.le
    nlinarith
  have e1 : (1 + α₂) * (w * (r - 1 - α₂)) / (r - 1 - α₂) = (1 + α₂) * w := by
    field_simp
  refine ⟨by rw [e1]; exact hi, fun hτ' hα₁' => ?_⟩
  have e2 : (τ + (1 + α₂) * (1 + α₂ * r) / (r - 1 - α₂)) * (w * (r - 1 - α₂) / α₁) =
      (τ * w * (r - 1 - α₂) + (1 + α₂) * (1 + α₂ * r) * w) / α₁ := by
    field_simp
  rw [e2, le_div_iff₀ hα₁']
  have hi' : (1 + α₂) * ((1 + α₁) * A) + B ≤
      (1 + α₂) * (w * (r - 1 - α₂)) + (1 + α₂) * ((1 + α₂) * w) := by
    have e : (1 + α₂) * ((1 + α₁) * A + B / (1 + α₂)) = (1 + α₂) * ((1 + α₁) * A) + B := by
      field_simp
    have := mul_le_mul_of_nonneg_left hi hp.le
    rw [e] at this
    linarith
  nlinarith [mul_nonneg hα₂ hA, mul_nonneg (mul_nonneg hα₁ hα₂) hA,
    mul_nonneg (mul_nonneg hw0 (sq_nonneg α₂)) hr0.le]

/-- **Counting large neighbours of an edge.** Let $\alpha_1, \alpha_2 \ge 0$ and $\tau$ be
real numbers, let $H$ be a linear hypergraph (any two distinct edges share at most one vertex) on
a finite set of $n$ vertices, and let $e \in H$ with $r = |e| > 1 + \alpha_2$. Write $N(e)$ for
the set of neighbours of $e$, the edges $f \in H$ with $f \ne e$ and $f \cap e \ne \emptyset$,
and let $m_1 = |\{f \in N(e) : |f| \ge (1 + \alpha_1) r\}|$ and
$m_2 = |\{f \in N(e) : (1 + \alpha_1) r > |f| \ge r/(1 + \alpha_2)\}|$. Then (i)
$(1 + \alpha_1) m_1 + m_2/(1 + \alpha_2) \le n + (1 + \alpha_2) n/(r - 1 - \alpha_2)$, and (ii) if
$m_1 + m_2 \ge (1 - \tau) n$ and $\alpha_1 > 0$, then
$m_1 \le (\tau + (1 + \alpha_2)(1 + \alpha_2 r)/(r - 1 - \alpha_2)) \, n/\alpha_1$.

This is Proposition 6.3 of Kang, Kelly, Kühn, Methuku and Osthus without its assumptions
$\tau \ge 0$ and that every edge has at least $1 + \alpha_2$ vertices (this general form is
derived here).

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.3. -/
theorem _root_.MathlibExt.Combinatorics.LinearHypergraph.IsLinear.card_large_nbrs_bounds
    {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} (hH : IsLinear H)
    (α₁ α₂ τ : ℝ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {e : Finset V} (he : e ∈ H)
    (her : 1 + α₂ < (e.card : ℝ)) :
    let n : ℝ := Fintype.card V
    let r : ℝ := e.card
    let m₁ : ℝ := ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ)).card
    let m₂ : ℝ := ((nbrs H e).filter fun f =>
      (f.card : ℝ) < (1 + α₁) * r ∧ r / (1 + α₂) ≤ (f.card : ℝ)).card
    (1 + α₁) * m₁ + m₂ / (1 + α₂) ≤ n + (1 + α₂) * n / (r - 1 - α₂) ∧
      ((1 - τ) * n ≤ m₁ + m₂ → 0 < α₁ →
        m₁ ≤ (τ + (1 + α₂) * (1 + α₂ * r) / (r - 1 - α₂)) * (n / α₁)) := by
  intro n r m₁ m₂
  have hdisj : Disjoint ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ))
      ((nbrs H e).filter fun f => (f.card : ℝ) < (1 + α₁) * r ∧ r / (1 + α₂) ≤ (f.card : ℝ)) :=
    disjoint_filter.2 fun f _ h1 h2 => absurd h1 (not_le.2 h2.1)
  have hsub : ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ)) ∪
      ((nbrs H e).filter fun f => (f.card : ℝ) < (1 + α₁) * r ∧ r / (1 + α₂) ≤ (f.card : ℝ)) ⊆
      nbrs H e := union_subset (filter_subset _ _) (filter_subset _ _)
  have hnat := hH.sum_card_sub_one_le_of_subset_nbrs he hsub
  have he' : #e ≤ Fintype.card V := card_le_univ e
  have hcast : ∑ f ∈ ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ)) ∪
      ((nbrs H e).filter fun f => (f.card : ℝ) < (1 + α₁) * r ∧ r / (1 + α₂) ≤ (f.card : ℝ)),
      ((f.card : ℝ) - 1) ≤ r * (n - r) := by
    rw [show r * (n - r) = ((#e * (Fintype.card V - #e) : ℕ) : ℝ) by
      rw [Nat.cast_mul, Nat.cast_sub he']]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hnat)
    rw [Nat.cast_sum]
    refine sum_congr rfl fun f hf => ?_
    have h1 : 1 ≤ #f :=
      (Finset.Nonempty.mono inter_subset_left (mem_nbrs.1 (hsub hf)).2.2).card_pos
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [sum_union hdisj] at hcast
  have hS1 : m₁ * ((1 + α₁) * r - 1) ≤
      ∑ f ∈ (nbrs H e).filter (fun f => (1 + α₁) * r ≤ (f.card : ℝ)), ((f.card : ℝ) - 1) := by
    have := card_nsmul_le_sum ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ))
      (fun f => (f.card : ℝ) - 1) ((1 + α₁) * r - 1) fun f hf => by
        linarith [(mem_filter.1 hf).2]
    rwa [nsmul_eq_mul] at this
  have hS2 : m₂ * (r / (1 + α₂) - 1) ≤
      ∑ f ∈ (nbrs H e).filter (fun f => (f.card : ℝ) < (1 + α₁) * r ∧
        r / (1 + α₂) ≤ (f.card : ℝ)), ((f.card : ℝ) - 1) := by
    have := card_nsmul_le_sum ((nbrs H e).filter fun f => (f.card : ℝ) < (1 + α₁) * r ∧
        r / (1 + α₂) ≤ (f.card : ℝ))
      (fun f => (f.card : ℝ) - 1) (r / (1 + α₂) - 1) fun f hf => by
        linarith [(mem_filter.1 hf).2.2]
    rwa [nsmul_eq_mul] at this
  exact prop63_real hα₁ hα₂ her (show (#e : ℝ) ≤ Fintype.card V by exact_mod_cast he')
    (Nat.cast_nonneg _) hS1 hS2 hcast

/-- **Neighbours of an edge by size.** Let $\alpha_1, \alpha_2, \tau \ge 0$ be real numbers,
let $H$ be a linear hypergraph (any two distinct edges share at most one vertex) on a finite set
of $n$ vertices all of whose edges have at least $1 + \alpha_2$ vertices, and let $e \in H$ with
$r = |e| > 1 + \alpha_2$. Write $N(e)$ for the set of neighbours of $e$, the edges $f \in H$ with
$f \ne e$ and $f \cap e \ne \emptyset$, and let
$m_1 = |\{f \in N(e) : |f| \ge (1 + \alpha_1) r\}|$ and
$m_2 = |\{f \in N(e) : (1 + \alpha_1) r > |f| \ge r/(1 + \alpha_2)\}|$. Then (i)
$(1 + \alpha_1) m_1 + m_2/(1 + \alpha_2) \le n + (1 + \alpha_2) n/(r - 1 - \alpha_2)$, and (ii) if
$m_1 + m_2 \ge (1 - \tau) n$ and $\alpha_1 > 0$, then
$m_1 \le (\tau + (1 + \alpha_2)(1 + \alpha_2 r)/(r - 1 - \alpha_2)) \, n/\alpha_1$.

The proof uses neither $\tau \ge 0$ nor the lower bound on edge sizes; the general form without
them is proved in this file.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.3. -/
theorem prop_6_3 : Prop63Statement := by
  intro α₁ α₂ τ hα₁ hα₂ _ V _ _ H hH _ e he her
  exact hH.card_large_nbrs_bounds α₁ α₂ τ hα₁ hα₂ he her

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
