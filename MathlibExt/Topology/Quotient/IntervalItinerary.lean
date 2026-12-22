/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The endpoint-step path in `hop` adapts the witness in `Specializes.joinedIn` from
Mathlib/Topology/Connected/PathConnected.lean (Mathlib).
Copyright (c) 2020 Patrick Massot. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Patrick Massot
-/

module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! # Finite-step quotient maps from the unit interval -/

public noncomputable section

open Set Function Topology unitInterval

namespace IntervalItinerary

variable {Y : Type*}

private lemma cell_open (g : I → Y) (u m v : Y) (h0 : g 0 = u) (h1 : g 1 = v)
    (hg : ∀ t ∈ Ioo (0 : I) 1, g t = m) (S : Set Y) :
    IsOpen (g ⁻¹' S) ↔ (u ∈ S ∨ v ∈ S → m ∈ S) := by
  have hd : Dense (Ioo (0 : I) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo zero_ne_one]; exact Icc_bot_top
  constructor
  · intro ho hend
    have hn : (g ⁻¹' S).Nonempty := hend.elim
      (fun h ↦ ⟨0, show g 0 ∈ S from h0.symm ▸ h⟩)
      (fun h ↦ ⟨1, show g 1 ∈ S from h1.symm ▸ h⟩)
    obtain ⟨t, hs, ht⟩ := hd.inter_open_nonempty _ ho hn
    exact hg t ht ▸ hs
  · intro h
    by_cases hm : m ∈ S
    · apply isClosed_compl_iff.mp
      apply Set.Finite.isClosed
      refine ((finite_singleton (0 : I)).insert 1).subset ?_
      intro t ht
      by_contra hn
      have hi : t ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne bot_le (by aesop), lt_of_le_of_ne le_top (by aesop)⟩
      exact ht (show g t ∈ S from hg t hi ▸ hm)
    · have he : g ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        by_cases hzero : t = 0
        · subst t; exact hm (h (.inl (h0 ▸ ht)))
        by_cases hone : t = 1
        · subst t; exact hm (h (.inr (h1 ▸ ht)))
        exact hm (hg t ⟨lt_of_le_of_ne bot_le (Ne.symm hzero), lt_of_le_of_ne le_top hone⟩ ▸ ht)
      rw [he]; exact isOpen_empty

/-- **The incidence test for the quotient topology of a labeled interval.**

Cover the unit interval by finitely many continuously parametrized copies of the unit interval.
Let a function $f$ to a set of labels be constant, with label $m_i$, on the image of the open
part of each copy $i$. The inverse image of a set of labels $S$ is open exactly when, for every
copy, membership in $S$ of either endpoint label implies $m_i\in S$. Thus for a surjection this
describes the quotient topology. Copies may overlap and labels may repeat.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.3, p. 114, which asks about one partition of the interval into three pieces. -/
theorem incidence {ι : Type*} [Finite ι] (e : ι → C(I, I)) (hc : ∀ t, ∃ i, t ∈ range (e i))
    (f : I → Y) (m : ι → Y) (hm : ∀ i t, t ∈ Ioo (0 : I) 1 → f (e i t) = m i) (S : Set Y) :
    IsOpen (f ⁻¹' S) ↔ ∀ i, f (e i 0) ∈ S ∨ f (e i 1) ∈ S → m i ∈ S := by
  let q : (Σ _ : ι, I) → I := fun z ↦ e z.1 z.2
  have cq : Continuous q := continuous_sigma (fun i ↦ (e i).continuous)
  have hq : IsQuotientMap q := .of_surjective_continuous (by
    intro t; obtain ⟨i, u, rfl⟩ := hc t; exact ⟨⟨i,u⟩, rfl⟩) cq
  rw [← (isCoinducing_iff.mp hq.isCoinducing) (f ⁻¹' S), isOpen_sigma_iff]
  exact forall_congr' fun i ↦ cell_open (fun t ↦ f (e i t)) _ _ _ rfl rfl (hm i) S

/-- **Finite-step maps on the real unit interval.**

A function on $[0,1]$ is finite-step if finitely many strictly increasing continuous interval
parametrizations cover $[0,1]$ and it is constant on each parametrized open interval. The
values at their endpoints need not be the values on either adjacent open interval.

Source: Defined here for the generalization of the three-piece quotient example posed as an
exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.3, p. 114. -/
@[expose]
def FiniteStep (f : I → Y) : Prop :=
  ∃ E : Finset C(I, I), (∀ t, ∃ e ∈ E, t ∈ range e) ∧
    ∀ e ∈ E, StrictMono e ∧ ∃ y, ∀ t ∈ Ioo (0 : I) 1, f (e t) = y

private lemma one_step {f : I → Y} {m : Y} (h : ∀ t ∈ Ioo (0 : I) 1, f t = m) : FiniteStep f := by
  classical
  refine ⟨{ContinuousMap.id I}, fun t ↦ ⟨_, Finset.mem_singleton_self _, t, rfl⟩, ?_⟩
  intro e he; obtain rfl := Finset.mem_singleton.mp he; exact ⟨strictMono_id, m, h⟩

private def left : C(I, I) :=
  ⟨fun t ↦ ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

private def right : C(I, I) :=
  ⟨fun t ↦ ⟨(t + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

private lemma mono_l : StrictMono left := fun _ _ h ↦ (div_lt_div_iff_of_pos_right zero_lt_two).2 h
private lemma mono_r : StrictMono right :=
  fun _ _ h ↦ (div_lt_div_iff_of_pos_right zero_lt_two).2
    (add_lt_add_left (show (_ : ℝ) < _ from h) 1)

private lemma halves (t : I) : (∃ u, left u = t) ∨ ∃ u, right u = t := by
  by_cases h : (t : ℝ) ≤ 1/2
  · exact .inl ⟨⟨2*t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩,
      Subtype.ext (by dsimp [left]; ring)⟩
  · exact .inr ⟨⟨2*t-1, two_mul_sub_one_mem_iff.2 ⟨(not_le.mp h).le, t.2.2⟩⟩,
      Subtype.ext (by dsimp [right]; ring)⟩

variable [TopologicalSpace Y] {x y z : Y}

private lemma trans_l (p : Path x y) (q : Path y z) (t : I) : (p.trans q) (left t) = p t := by
  rw [← (p.trans q).extend_extends', Path.extend_trans_of_le_half, ← p.extend_extends' t]
  · congr 1; change 2 * ((t : ℝ) / 2) = t; ring
  · change (t : ℝ) / 2 ≤ 1/2; linarith [t.2.2]

private lemma trans_r (p : Path x y) (q : Path y z) (t : I) : (p.trans q) (right t) = q t := by
  rw [← (p.trans q).extend_extends', Path.extend_trans_of_half_le, ← q.extend_extends' t]
  · congr 1; change 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring
  · change 1/2 ≤ ((t : ℝ) + 1) / 2; linarith [t.2.1]

private lemma step_trans {p : Path x y} {q : Path y z} (hp : FiniteStep p) (hq : FiniteStep q) :
    FiniteStep (p.trans q) := by
  classical
  obtain ⟨E, hE, a⟩ := hp; obtain ⟨F, hF, b⟩ := hq
  refine ⟨E.image left.comp ∪ F.image right.comp, ?_, ?_⟩
  · intro t; rcases halves t with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨e, he, u, rfl⟩ := hE t
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), u, rfl⟩
    · obtain ⟨e, he, u, rfl⟩ := hF t
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), u, rfl⟩
  · intro k hk; rcases Finset.mem_union.mp hk with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hm, v, hv⟩ := a e he
      exact ⟨mono_l.comp hm, v, fun t ht ↦ (trans_l p q (e t)).trans (hv t ht)⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hm, v, hv⟩ := b e he
      exact ⟨mono_r.comp hm, v, fun t ht ↦ (trans_r p q (e t)).trans (hv t ht)⟩

private lemma trans_open {p : Path x y} {q : Path y z} {S : Set Y}
    (h : IsOpen ((p.trans q) ⁻¹' S)) : IsOpen (p ⁻¹' S) ∧ IsOpen (q ⁻¹' S) := by
  have hl : left ⁻¹' ((p.trans q) ⁻¹' S) = p ⁻¹' S := by ext t; simp [trans_l]
  have hr : right ⁻¹' ((p.trans q) ⁻¹' S) = q ⁻¹' S := by ext t; simp [trans_r]
  exact ⟨hl ▸ h.preimage left.continuous, hr ▸ h.preimage right.continuous⟩

-- The same two-valued path as in Specializes.joinedIn, retaining its open-cell values.
private def hop (h : x ⤳ y) : Path x y where
  toFun := Set.piecewise ({1} : Set I) (fun _ ↦ y) (fun _ ↦ x)
  continuous_toFun := isClosed_singleton.continuous_piecewise_of_specializes
    continuous_const continuous_const (fun _ ↦ h)
  source' := by simp
  target' := by simp

private lemma hop_inner (h : x ⤳ y) (t : I) (ht : t ∈ Ioo (0 : I) 1) : hop h t = x := by
  simp [hop, Set.piecewise, ht.2.ne]

private lemma hop_rev_inner (h : x ⤳ y) (t : I) (ht : t ∈ Ioo (0 : I) 1) : (hop h).symm t = x := by
  apply hop_inner h (unitInterval.symm t)
  change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
  constructor <;> linarith [show 0 < (t : ℝ) from ht.1, show (t : ℝ) < 1 from ht.2]

private lemma travel [Finite Y] [PreconnectedSpace Y] (a b : Y) :
    ∃ p : Path a b, FiniteStep p := by
  let S := {v : Y | ∃ p : Path a v, FiniteStep p}
  have stay : a ∈ S := ⟨Path.refl a, one_step (m := a) (fun _ _ ↦ rfl)⟩
  have move {v w : Y} (hv : v ∈ S) (p : Path v w) (hp : FiniteStep p) : w ∈ S := by
    obtain ⟨q, hq⟩ := hv; exact ⟨q.trans p, step_trans hq hp⟩
  have cl : IsClopen S := ⟨isOpen_compl_iff.mp (isOpen_iff_forall_specializes.mpr
    fun v w h (hw : w ∉ S) (hv : v ∈ S) ↦ hw (move hv (hop h) (one_step (hop_inner h)))),
    isOpen_iff_forall_specializes.mpr fun _ _ h hw ↦
      move hw (hop h).symm (one_step (hop_rev_inner h))⟩
  change b ∈ S
  rw [cl.eq_univ ⟨a, stay⟩]; trivial

private abbrev Edge (Y : Type*) [TopologicalSpace Y] := {v : Y × Y // v.1 ⤳ v.2}

private lemma collect [Finite Y] [PreconnectedSpace Y] (a : Y) (E : Finset (Edge Y)) :
    ∃ p : Path a a, FiniteStep p ∧ ∀ e ∈ E, e.val.1 ∈ range p ∧
      ∀ S : Set Y, IsOpen (p ⁻¹' S) → e.val.2 ∈ S → e.val.1 ∈ S := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨Path.refl a, one_step (m := a) (fun _ _ ↦ rfl), by simp⟩
  | insert e _ _ ih =>
    obtain ⟨p, hp, hE⟩ := ih
    obtain ⟨q, hq⟩ := travel a e.val.1
    obtain ⟨r, hr⟩ := travel e.val.2 a
    let k := hop e.prop
    let v := q.trans (k.trans r)
    refine ⟨v.trans p, step_trans (step_trans hq (step_trans (one_step (hop_inner e.prop)) hr)) hp,
      ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · constructor
      · rw [Path.trans_range, show v = q.trans (k.trans r) from rfl, Path.trans_range]
        exact .inl (.inl ⟨1, q.target⟩)
      · intro S ho hj
        have hh := (trans_open (p := k) (q := r) (trans_open (trans_open ho).1).2).1
        exact (cell_open k _ _ _ k.source k.target (hop_inner j.prop) S).mp hh (.inr hj)
    · obtain ⟨hm, hs⟩ := hE j hj
      exact ⟨Path.trans_range v p ▸ Or.inr hm, fun S ho ↦ hs S (trans_open ho).2⟩

/-- **Which finite spaces are finite-step quotients of the interval?**

A finite topological space $Y$ is nonempty and connected if and only if there is a quotient map
from the ordinary closed unit interval onto $Y$ that is constant between finitely many cuts.
No separation assumption is imposed on $Y$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.3, p. 114. The problem asks about one three-piece partition, not which spaces
can be realized. -/
theorem realization_iff (Y : Type*) [TopologicalSpace Y] [Finite Y] :
    ConnectedSpace Y ↔ ∃ f : I → Y, IsQuotientMap f ∧ FiniteStep f := by
  classical
  constructor
  · intro h
    let a := Classical.choice (inferInstance : Nonempty Y)
    let := Fintype.ofFinite (Edge Y)
    obtain ⟨p, hp, hall⟩ := collect a (Finset.univ : Finset (Edge Y))
    refine ⟨p, ⟨isCoinducing_iff.mpr ?_, ?_⟩, hp⟩
    · intro S
      exact ⟨fun ho ↦ isOpen_iff_forall_specializes.mpr fun x y hxy ↦
        (hall ⟨(x,y), hxy⟩ (Finset.mem_univ _)).2 S ho, fun ho ↦ ho.preimage p.continuous⟩
    · intro x; exact (hall ⟨(x,x), specializes_rfl⟩ (Finset.mem_univ _)).1
  · rintro ⟨f, hf, _⟩; exact hf.surjective.connectedSpace hf.continuous

/-- **Specialization in a quotient read from its interval itinerary.**

Suppose finitely many continuously parametrized intervals cover $[0,1]$ and a function $f$ has
one constant label $m_i$ on each parametrized open interval. Give the labels the quotient
topology, and suppose $f$ is onto. Draw arrows from $m_i$ to each of its two endpoint labels.
A label $x$ specializes to $y$ (every open neighborhood of $y$ contains $x$) exactly when a
finite directed walk leads from $x$ to $y$. A walk of length zero is allowed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.3, p. 114, which treats only a particular three-piece partition. -/
theorem specializes_iff_reachable {ι : Type*} [Finite ι]
    (e : ι → C(I, I)) (hc : ∀ t, ∃ i, t ∈ range (e i)) {f : I → Y} (hf : IsQuotientMap f)
    (m : ι → Y) (hm : ∀ i t, t ∈ Ioo (0 : I) 1 → f (e i t) = m i) (x y : Y) :
    x ⤳ y ↔ Relation.ReflTransGen (fun u v ↦ ∃ i, m i = u ∧ (f (e i 0) = v ∨ f (e i 1) = v))
      x y := by
  let r (u v : Y) := ∃ i, m i = u ∧ (f (e i 0) = v ∨ f (e i 1) = v)
  have ho (S : Set Y) : IsOpen S ↔ ∀ i, f (e i 0) ∈ S ∨ f (e i 1) ∈ S → m i ∈ S :=
    ((isCoinducing_iff.mp hf.isCoinducing) S).symm.trans (incidence e hc f m hm S)
  constructor
  · intro h
    let S := {z | Relation.ReflTransGen r z y}
    have hs : IsOpen S := (ho S).mpr fun i hi ↦ hi.elim
      (fun h0 ↦ Relation.ReflTransGen.head (show r _ _ from ⟨i, rfl, .inl rfl⟩) h0)
      (fun h1 ↦ Relation.ReflTransGen.head (show r _ _ from ⟨i, rfl, .inr rfl⟩) h1)
    exact h.mem_open hs (show y ∈ S from .refl)
  · intro h; induction h with
    | refl => exact specializes_rfl
    | tail _ h ih =>
      apply ih.trans
      obtain ⟨i, rfl, rfl | rfl⟩ := h <;>
        apply specializes_iff_forall_open.mpr <;> intro S hS hi
      · exact (ho S).mp hS i (.inl hi)
      · exact (ho S).mp hS i (.inr hi)

omit [TopologicalSpace Y] in
/-- **The quotient topology for three consecutive right-closed pieces.**

Cut the unit interval at $a<b<1$. Label $[0,a]$ by $u$, $(a,b]$ by $v$, and $(b,1]$ by $w$.
The inverse image of a label set $S$ is open exactly when $u\in S$ implies $v\in S$ and $v\in S$
implies $w\in S$. The labels need not be distinct.

Source: The example with three distinct labels and cuts at one third and two thirds is posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.3, p. 114. The arbitrary cuts and labels are a generalization. -/
theorem three_pieces (a b : I) (hab : a < b) (hb : b < 1) (u v w : Y) (S : Set Y) :
    IsOpen ((fun t : I ↦ if t ≤ a then u else if t ≤ b then v else w) ⁻¹' S) ↔
      (u ∈ S → v ∈ S) ∧ (v ∈ S → w ∈ S) := by
  let f (t : I) := if t ≤ a then u else if t ≤ b then v else w
  change IsOpen (f ⁻¹' S) ↔ _
  constructor
  · intro h
    have follows (l r : I) (hl : l < r) (hx : f l ∈ S) : ∃ t ∈ Ioo l r, f t ∈ S := by
      have hc : l ∈ closure (Ioo l r) := by rw [closure_Ioo hl.ne]; exact ⟨le_rfl, hl.le⟩
      obtain ⟨t, ht, hs⟩ := mem_closure_iff_nhds.mp hc _ (h.mem_nhds hx)
      exact ⟨t, hs, ht⟩
    constructor
    · intro hu; obtain ⟨t, ht, hs⟩ := follows a b hab (by simpa [f] using hu)
      simpa [f, not_le.mpr ht.1, ht.2.le] using hs
    · intro hv; obtain ⟨t, ht, hs⟩ := follows b 1 hb (by simpa [f, not_le.mpr hab] using hv)
      simpa [f, not_le.mpr (hab.trans ht.1), not_le.mpr ht.1] using hs
  · rintro ⟨huv, hvw⟩
    by_cases hu : u ∈ S
    · have he : f ⁻¹' S = univ := by
        ext t; change f t ∈ S ↔ True
        unfold f; split_ifs <;> tauto
      rw [he]; exact isOpen_univ
    by_cases hv : v ∈ S
    · have he : f ⁻¹' S = Ioi a := by
        ext t; change f t ∈ S ↔ a < t
        unfold f; split_ifs <;> simp_all
      rw [he]; exact isOpen_Ioi
    by_cases hw : w ∈ S
    · have he : f ⁻¹' S = Ioi b := by
        ext t; change f t ∈ S ↔ b < t
        unfold f; split_ifs with h k
        · exact iff_of_false hu (not_lt_of_ge (h.trans hab.le))
        · exact iff_of_false hv (not_lt_of_ge k)
        · exact iff_of_true hw (not_le.mp k)
      rw [he]; exact isOpen_Ioi
    · have he : f ⁻¹' S = ∅ := by
        ext t; change f t ∈ S ↔ False
        unfold f; split_ifs <;> tauto
      rw [he]; exact isOpen_empty

end IntervalItinerary
