/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# How many adjacency bits certify connectivity?

An inspected set of unordered pairs is itself a simple graph: on those pairs the input must
remain unchanged, while outside them either answer is allowed. For a positive input one can keep
only a spanning tree. For a negative input a component boundary certifies disconnection. Two
cliques show why every pair across a balanced cut may have to be inspected.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January
2007 web draft, Definition 11.7 and Example 11.9, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace SimpleGraph.QueryCertificate

open Finset

variable {V : Type*}

/-- **Forcing connectivity by inspecting unordered pairs.**
A mask $Q$ certifies the connectivity answer for an undirected simple graph $G$ on the same
vertex set if every other graph agreeing on the adjacency bits of $Q$ gives the same answer.
A pair in $Q$ is a query regardless of whether its answer is yes or no; loops are not queries.

Source: Arora and Barak, 8 January 2007 draft, Definition 11.7 and Example 11.9, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Here the certificate is represented by a
query mask and the fixed input graph rather than a sequence of inspected input bits. -/
@[expose] def Certifies (G Q : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, H ⊓ Q = G ⊓ Q → (H.Connected ↔ G.Connected)

private def cut (A : Finset V) : SimpleGraph V where
  Adj u v := ¬(u ∈ A ↔ v ∈ A)
  symm := ⟨fun _ _ h he ↦ h he.symm⟩
  loopless := ⟨fun _ h ↦ h Iff.rfl⟩

private theorem within {A : Finset V} {a b : V} (h : a ∈ A ↔ b ∈ A) :
    (cut A)ᶜ.Reachable a b := by
  classical
  by_cases he : a = b
  · subst b; exact .rfl
  · exact ((compl_adj (cut A) a b).2 ⟨he, fun hn ↦ hn h⟩).reachable

private theorem disconnected {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    ¬(cut A)ᶜ.Connected := by
  intro hc
  have h := ((cut A)ᶜ.reachable_iff_reflTransGen a b).mp (hc a b)
  apply hb
  clear hb hc
  induction h with
  | refl => exact ha
  | tail _ adj ih =>
    classical
    exact (Classical.not_not.mp ((compl_adj ..).mp adj).2).mp ih

private theorem cut_card [Fintype V] (A : Finset V) :
    Nat.card (cut A).edgeSet = A.card * (Fintype.card V - A.card) := by
  classical
  let f (p : V × V) := s(p.1,p.2)
  have hinj : Set.InjOn f ↑(A ×ˢ Aᶜ) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    obtain ⟨ha,hb⟩ := mem_product.mp hp; obtain ⟨hc,hd⟩ := mem_product.mp hq
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (mem_compl.mp hb hc).elim
  have he : (A ×ˢ Aᶜ).image f = (cut A).edgeFinset := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro hp; obtain ⟨⟨u,v⟩, huv, heq⟩ := mem_image.mp hp
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact fun h ↦ mem_compl.mp hv (h.mp hu)
        · exact fun h ↦ mem_compl.mp hv (h.mpr hu)
      · intro h; by_cases ha : a ∈ A
        · have hb : b ∉ A := fun hb ↦ h (iff_of_true ha hb)
          exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,mem_compl.mpr hb⟩,rfl⟩
        · have hb : b ∈ A := by by_contra hn; exact h (iff_of_false ha hn)
          exact mem_image.mpr ⟨(b,a), mem_product.mpr ⟨hb,mem_compl.mpr ha⟩,Sym2.eq_swap⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← he, card_image_of_injOn hinj,
    card_product, card_compl]

private theorem edge_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    Nat.card H.edgeSet ≤ Nat.card G.edgeSet :=
  Nat.card_le_card_of_injective _ (Set.inclusion_injective (edgeSet_subset_edgeSet.mpr h))

/-- **Positive connectivity certificates have minimum size $n-1$.**
If an undirected simple graph on $n$ vertices is connected, there exists an inspection mask of
exactly $n-1$ unordered pairs fixing that answer, and every valid mask has at least that many
pairs. The lower bound also applies to mixed certificates that inspect nonedges as well as edges.

Source: Arora and Barak, 8 January 2007 draft, Example 11.9, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the spanning-tree count
for positive inputs. Here the proof also treats the one-vertex graph and arbitrary masks. -/
theorem connected_minimum [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    IsLeast {z | ∃ Q, Certifies G Q ∧ Nat.card Q.edgeSet = z} (Fintype.card V - 1) := by
  obtain ⟨T, hle, ht⟩ := hc.exists_isTree_le
  constructor
  · refine ⟨T, fun H he ↦ ⟨fun _ ↦ hc, fun _ ↦ Connected.mono ?_ ht.connected⟩, ?_⟩
    · rw [inf_eq_right.mpr hle] at he
      exact he ▸ inf_le_left
    · have h := ht.ncard_edgeSet_add_one
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := V)] at h; omega
  · rintro _ ⟨Q,hq,rfl⟩
    have h := ((hq (G ⊓ Q) (by simp)).mpr hc).card_vert_le_card_edgeSet_add_one
    have hm := edge_mono (G := Q) (H := G ⊓ Q) inf_le_right
    rw [Nat.card_eq_fintype_card (α := V)] at h; omega

private theorem cert_cut {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A)
    {G : SimpleGraph V} (hg : G ≤ (cut A)ᶜ) : Certifies G (cut A) := by
  intro H he
  have le_neg {K : SimpleGraph V} (hk : K ⊓ cut A = ⊥) : K ≤ (cut A)ᶜ := by
    intro x y hxy; refine (compl_adj ..).2 ⟨hxy.ne, fun hcut ↦ ?_⟩
    have h : (K ⊓ cut A).Adj x y := ⟨hxy,hcut⟩; rw [hk] at h; exact h
  have hi : G ⊓ cut A = ⊥ := le_antisymm ((inf_le_inf_right _ hg).trans (by simp)) bot_le
  exact iff_of_false (fun hc ↦ disconnected ha hb (Connected.mono (le_neg (he.trans hi)) hc))
    (fun hc ↦ disconnected ha hb (Connected.mono hg hc))

private theorem tight {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A)
    {Q : SimpleGraph V} (hq : Certifies (cut A)ᶜ Q) : cut A ≤ Q := by
  classical
  intro x y hc
  by_contra hn
  have bridge : ((cut A)ᶜ ⊔ Qᶜ).Adj x y := Or.inr ((compl_adj ..).2 ⟨hc.ne, hn⟩)
  have side (z w : V) (h : z ∈ A ↔ w ∈ A) : ((cut A)ᶜ ⊔ Qᶜ).Reachable z w :=
    (within h).mono le_sup_left
  have main : ((cut A)ᶜ ⊔ Qᶜ).Connected := by
    let _ : Nonempty V := ⟨x⟩
    refine ⟨fun u v ↦ ?_⟩
    have path (w : V) : ((cut A)ᶜ ⊔ Qᶜ).Reachable x w := by
      by_cases hs : x ∈ A ↔ w ∈ A
      · exact side x w hs
      · apply bridge.reachable.trans (side y w ?_); change ¬(_ ↔ _) at hc; tauto
    exact (path u).symm.trans (path v)
  apply disconnected ha hb
  exact (hq _ (by simp [inf_sup_right])).mp main

/-- **Worst-case negative connectivity certificates.**
With $n\ge2$ vertices every disconnected undirected simple graph has a mask of at most
$\lfloor n^2/4\rfloor$ pairs certifying disconnection. Some disconnected graph on that very
vertex set requires at least this many queries in every certificate. The witness is the union
of two disjoint cliques of sizes $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$.

Source: Arora and Barak, 8 January 2007 draft, Example 11.9, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source counts absent edges across a
cut and gives two equal cliques attaining $n^2/4$. The floor for odd $n$ and the sharp lower
bound against masks of mixed answers are proved here. -/
theorem disconnected_worst [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (∀ G : SimpleGraph V, ¬G.Connected → ∃ Q, Certifies G Q ∧
      Nat.card Q.edgeSet ≤ Fintype.card V ^ 2 / 4) ∧
    (∃ G : SimpleGraph V, ¬G.Connected ∧ ∀ Q, Certifies G Q →
      Fintype.card V ^ 2 / 4 ≤ Nat.card Q.edgeSet) := by
  classical
  let n := Fintype.card V
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro G hc
    have h : ¬G.Preconnected := fun hp ↦ hc ⟨hp⟩
    obtain ⟨a, hall⟩ := not_forall.mp h
    obtain ⟨b, hab⟩ := not_forall.mp hall
    let A := univ.filter (G.Reachable a)
    have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _, .rfl⟩
    have hb : b ∉ A := fun h ↦ hab (mem_filter.mp h).2
    have hg : G ≤ (cut A)ᶜ := by
      intro x y he; refine (compl_adj ..).2 ⟨he.ne, fun h ↦ h ?_⟩
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨fun t ↦ t.trans he.reachable, fun t ↦ t.trans he.symm.reachable⟩
    refine ⟨cut A, cert_cut ha hb hg, ?_⟩
    rw [cut_card]; apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hle := A.card_le_univ
    zify [hle]; nlinarith [sq_nonneg (2 * (A.card : ℤ) - (Fintype.card V : ℤ))]
  · obtain ⟨A, _, he⟩ := exists_subset_card_eq (s := (univ : Finset V))
      (n := n / 2) (by rw [card_univ]; exact Nat.div_le_self ..)
    have hn' : 2 ≤ n := hn
    have hap : 0 < A.card := by omega
    have hbp : 0 < Aᶜ.card := by rw [card_compl,he]; change 0 < n - n / 2; omega
    obtain ⟨a,ha⟩ := card_pos.mp hap; obtain ⟨b,hb⟩ := card_pos.mp hbp
    refine ⟨(cut A)ᶜ, disconnected ha (mem_compl.mp hb), fun Q hq ↦ ?_⟩
    have hm := edge_mono (tight ha (mem_compl.mp hb) hq)
    rw [cut_card, he] at hm; apply le_trans ?_ hm
    change n ^ 2 / 4 ≤ n / 2 * (n - n / 2)
    obtain ⟨d, hd | hd⟩ := Nat.even_or_odd' n
    · rw [hd, show 2*d/2 = d by omega, show 2*d-d = d by omega,
        show (2*d)^2 = 4*(d*d) by ring]; omega
    · rw [hd, show (2*d+1)/2 = d by omega, show 2*d+1-d = d+1 by omega,
        show (2*d+1)^2 = 4*(d*(d+1))+1 by ring]; omega

/-- **Exact worst-input certificate complexity of connectivity.**
On a fixed set of $n\ge2$ vertices the least budget sufficient to certify every undirected
simple graph's connectivity answer is $\lfloor n^2/4\rfloor$ inspected unordered pairs.
The certificate can depend on the entire input; this is not a decision-tree query bound.

Source: Arora and Barak, 8 January 2007 draft, Example 11.9, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source concludes $n^2/4$ from a
balanced cut with two equal sides. Here the integer formula includes odd vertex counts. -/
theorem exact_budget [Fintype V] (hn : 2 ≤ Fintype.card V) :
    IsLeast {z | ∀ G : SimpleGraph V, ∃ Q, Certifies G Q ∧ Nat.card Q.edgeSet ≤ z}
      (Fintype.card V ^ 2 / 4) := by
  classical
  obtain ⟨upper, ⟨G₀, _, lower⟩⟩ := disconnected_worst hn
  constructor
  · intro G
    by_cases hc : G.Connected
    · obtain ⟨T,ht,hsize⟩ := (connected_minimum hc).1
      refine ⟨T,ht,hsize.le.trans ((Nat.le_div_iff_mul_le (by decide)).mpr ?_)⟩
      zify [show 1 ≤ Fintype.card V by omega]
      nlinarith [sq_nonneg ((Fintype.card V : ℤ) - 2)]
    · exact upper G hc
  · intro z hz
    obtain ⟨Q,hq,hsize⟩ := hz G₀
    exact (lower Q hq).trans hsize

end SimpleGraph.QueryCertificate
