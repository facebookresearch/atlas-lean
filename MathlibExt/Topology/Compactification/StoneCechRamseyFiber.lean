/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.StoneCechProduct
public import MathlibExt.SetTheory.Ultrafilter.PairHomogeneity
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # The diagonal fibers of the discrete Stone–Čech square -/

public noncomputable section

open Set Filter Function MetaMathlibExt

namespace StoneCechProduct

private abbrev up := {z : ℕ × ℕ | z.1 < z.2}
private abbrev down := {z : ℕ × ℕ | z.2 < z.1}
private abbrev tie := diagonal ℕ
private abbrev fiber (p : Ultrafilter ℕ) := marginals ⁻¹' {(p,p)}

private lemma square_mem {p : Ultrafilter ℕ} {w : Ultrafilter (ℕ × ℕ)} (hw : w ∈ fiber p)
    {H : Set ℕ} (hH : H ∈ p) : H ×ˢ H ∈ w := by
  have eq : marginals w = (p,p) := hw
  have h₁ : w.map Prod.fst = p := congrArg Prod.fst eq
  have h₂ : w.map Prod.snd = p := congrArg Prod.snd eq
  exact inter_mem (show Prod.fst ⁻¹' H ∈ w from (show H ∈ w.map Prod.fst from h₁.symm ▸ hH))
    (show Prod.snd ⁻¹' H ∈ w from (show H ∈ w.map Prod.snd from h₂.symm ▸ hH))

private lemma square_hit (p : Ultrafilter ℕ) (R : Set (ℕ × ℕ)) :
    (∃ w ∈ fiber p, R ∈ w) ↔ ∀ H ∈ p, ∃ x ∈ H, ∃ y ∈ H, (x,y) ∈ R := by
  change (∃ w, marginals w = (p,p) ∧ R ∈ w) ↔ _
  rw [rectangle_iff]; constructor
  · exact fun h H hH ↦ h H hH H hH
  · intro h A hA B hB; obtain ⟨x,hx,y,hy,hr⟩ := h (A ∩ B) (inter_mem hA hB)
    exact ⟨x,hx.1,y,hy.2,hr⟩

private abbrev flip (w : Ultrafilter (ℕ × ℕ)) := w.map Prod.swap
private lemma flip_mem {p : Ultrafilter ℕ} {w : Ultrafilter (ℕ × ℕ)} (hw : w ∈ fiber p) :
    flip w ∈ fiber p := by
  change marginals (flip w) = (p,p); have h : marginals w = (p,p) := hw
  exact Prod.ext (by simpa [marginals, flip, comp_def] using congrArg Prod.snd h)
    (by simpa [marginals, flip, comp_def] using congrArg Prod.fst h)

private lemma flip_twice (w : Ultrafilter (ℕ × ℕ)) : flip (flip w) = w := by
  simp [flip,comp_def]

private lemma separate {u v : Ultrafilter (ℕ × ℕ)} {A B : Set (ℕ × ℕ)} (hA : A ∈ u)
    (hB : B ∈ v) (hd : Disjoint A B) : u ≠ v := by
  rintro rfl; obtain ⟨z,ha,hb⟩ := u.nonempty_of_mem (inter_mem hA hB)
  exact disjoint_left.mp hd ha hb

private lemma tie_up : Disjoint tie up := by
  rw [disjoint_left]; rintro ⟨a,b⟩ (h : a = b) (h' : a < b); omega
private lemma tie_down : Disjoint tie down := by
  rw [disjoint_left]; rintro ⟨a,b⟩ (h : a = b) (h' : b < a); omega
private lemma up_down : Disjoint up down := by
  rw [disjoint_left]; rintro ⟨a,b⟩ (h : a < b); exact h.not_gt

private lemma sectors {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ cofinite) :
    ∃ d ∈ fiber p, tie ∈ d ∧ ∃ u ∈ fiber p, up ∈ u := by
  let d := p.map fun i ↦ (i,i)
  refine ⟨d,?_,?_,(square_hit p up).mpr ?_⟩
  · change marginals d = (p,p); simp [marginals,d,comp_def]
  · change ∀ᶠ i : ℕ in (p : Filter ℕ), (i,i) ∈ tie
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  · intro H hH; obtain ⟨x,hx⟩ := p.nonempty_of_mem hH
    have ht : Ioi x ∈ p := hp (by rw [Nat.cofinite_eq_atTop]; exact Ioi_mem_atTop x)
    obtain ⟨y,hy,hl⟩ := p.nonempty_of_mem (inter_mem hH ht); exact ⟨x,hx,y,hy,hl⟩

private lemma diag_unique {p : Ultrafilter ℕ} {w : Ultrafilter (ℕ × ℕ)} (hw : w ∈ fiber p)
    (h : tie ∈ w) : w = p.map (fun i ↦ (i,i)) := by
  have eq : w.map Prod.fst = p := congrArg Prod.fst (show marginals w = (p,p) from hw)
  rw [← eq, Ultrafilter.map_map]; conv_lhs => rw [← Ultrafilter.map_id w]
  apply Ultrafilter.coe_injective; apply Filter.map_congr
  filter_upwards [h] with z hz; exact Prod.ext rfl (show z.1 = z.2 from hz).symm

private lemma unique_up {p : Ultrafilter ℕ}
    (hr : IsRamseyUltrafilter p) {u v : Ultrafilter (ℕ × ℕ)} (hu : u ∈ fiber p) (hv : v ∈ fiber p)
    (uu : up ∈ u) (vv : up ∈ v) : u = v := by
  apply Ultrafilter.eq_of_le; intro R hR
  obtain ⟨H,hH, h | h⟩ := (isRamseyUltrafilter_iff_pairs p).mp hr R
  · exact mem_of_superset (inter_mem (square_mem hu hH) uu) fun z hz ↦ h z.1 hz.1.1 z.2 hz.1.2 hz.2
  · obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hlt,hm⟩ :=
      v.nonempty_of_mem (inter_mem (square_mem hv hH) (inter_mem vv hR))
    exact (h x hx y hy hlt hm).elim

-- A coloring with no homogeneous member has witnesses of both colors in every large square.
private lemma split_up {p : Ultrafilter ℕ}
    (hr : ¬ IsRamseyUltrafilter p) : ∃ u ∈ fiber p, up ∈ u ∧ ∃ v ∈ fiber p, up ∈ v ∧ u ≠ v := by
  rw [isRamseyUltrafilter_iff_pairs p] at hr; push Not at hr
  obtain ⟨R,h⟩ := hr
  have aux (C : Set (ℕ × ℕ)) (hC : ∀ H ∈ p, ∃ x ∈ H, ∃ y ∈ H, x < y ∧ (x,y) ∈ C) :
      ∃ w ∈ fiber p, up ∈ w ∧ C ∈ w := by
    obtain ⟨w,hw,hm⟩ := (square_hit p (up ∩ C)).mpr hC
    exact ⟨w,hw,mem_of_superset hm inter_subset_left,mem_of_superset hm inter_subset_right⟩
  obtain ⟨u,hu,hup,hy⟩ := aux R (fun H hH ↦ (h H hH).2)
  obtain ⟨v,hv,hvp,hn⟩ := aux Rᶜ (fun H hH ↦ (h H hH).1)
  exact ⟨u,hu,hup,v,hv,hvp,separate hy hn disjoint_compl_right⟩

/-- **A non-Ramsey diagonal fiber has at least five points.**

If a free ultrafilter $p$ on the natural numbers is not Ramsey, the Stone–Čech square has
at least five points over $(p,p)$. An upper triangular coloring that cannot be made constant
on any member of $p$ gives two distinct increasing lifts. Transposition gives two decreasing
lifts, and the diagonal lift is different from all four.

Source: Derived here. N. Dobrinen and S. Navarro Flores,
[*Ramsey degrees of ultrafilters, pseudointersection numbers, and the tools of topological
Ramsey spaces*](https://arxiv.org/pdf/1911.09225v1), arXiv:1911.09225v1 (2019), §1, equation (1),
p. 1, gives the classical partition relation; it is not a statement about Stone–Čech fibers. -/
theorem five_of_not_ramsey (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ cofinite)
    (hn : ¬ IsRamseyUltrafilter p) : 5 ≤ (marginals ⁻¹' {(p,p)}).encard := by
  obtain ⟨d,hd,dt,_⟩ := sectors hp
  obtain ⟨u,hu,uu,v,hv,vv,uv⟩ := split_up hn
  have fu : down ∈ flip u := uu
  have fv : down ∈ flip v := vv
  let T : Set (Ultrafilter (ℕ × ℕ)) := {u,v,flip u,flip v}
  have ne : flip u ≠ flip v := fun h ↦ uv (by simpa only [flip_twice] using congrArg flip h)
  have size : T.encard = 4 := encard_eq_four.mpr ⟨u,v,flip u,flip v,uv,separate uu fu up_down,
    separate uu fv up_down,separate vv fu up_down,separate vv fv up_down,ne,rfl⟩
  have dn : d ∉ T := by
    simp only [T, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨separate dt uu tie_up,separate dt vv tie_up,separate dt fu tie_down,
      separate dt fv tie_down⟩
  have sub : insert d T ⊆ fiber p := insert_subset hd <| insert_subset hu <| insert_subset hv <|
    insert_subset (flip_mem hu) (singleton_subset_iff.mpr (flip_mem hv))
  have bound := encard_le_encard sub
  rw [encard_insert_of_notMem dn, size] at bound
  change 5 ≤ (fiber p).encard; norm_num at bound ⊢; exact bound

/-- **Exactly three points over a free diagonal ultrafilter.**

For a free ultrafilter $p$ on $\mathbb N$, the fiber over $(p,p)$ of the comparison
$\beta(\mathbb N^2)\to(\beta\mathbb N)^2$ has at least three points. Its cardinality is
exactly three if and only if $p$ is Ramsey. The three possible order regions are the diagonal,
the strictly increasing pairs and the strictly decreasing pairs. This is conditional on $p$;
no existence of a free Ramsey ultrafilter is asserted.

Source: Fiber criterion derived here. N. Dobrinen and S. Navarro Flores,
[*Ramsey degrees of ultrafilters, pseudointersection numbers, and the tools of topological
Ramsey spaces*](https://arxiv.org/pdf/1911.09225v1), arXiv:1911.09225v1 (2019), §1, equation (1),
p. 1, recalls the classical homogeneous-set formulation, not the Stone–Čech comparison. -/
theorem three_iff_ramsey (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ cofinite) :
    3 ≤ (marginals ⁻¹' {(p,p)}).encard ∧
    ((marginals ⁻¹' {(p,p)}).encard = 3 ↔ IsRamseyUltrafilter p) := by
  classical
  obtain ⟨d,hd,dt,u,hu,uu⟩ := sectors hp
  let v := flip u
  have hv := flip_mem hu
  have vv : down ∈ v := uu
  have du := separate dt uu tie_up; have dv := separate dt vv tie_down
  have uv := separate uu vv up_down
  let T : Set (Ultrafilter (ℕ × ℕ)) := {d,u,v}
  have sub : T ⊆ fiber p := insert_subset hd (insert_subset hu (singleton_subset_iff.mpr hv))
  have esize : T.encard = 3 := encard_eq_three.mpr ⟨d,u,v,du,dv,uv,rfl⟩
  change 3 ≤ (fiber p).encard ∧ ((fiber p).encard = 3 ↔ _)
  refine ⟨esize ▸ encard_le_encard sub, ?_⟩
  constructor
  · intro h; by_contra hn
    have bad := five_of_not_ramsey p hp hn; change 5 ≤ (fiber p).encard at bad
    rw [h] at bad; norm_num at bad
  · intro h; suffices fiber p = T by simpa only [this] using esize
    apply Subset.antisymm _ sub; intro w hw
    rcases w.mem_or_compl_mem tie with ht | ht
    · exact .inl ((diag_unique hw ht).trans (diag_unique hd dt).symm)
    rcases w.mem_or_compl_mem up with hl | hl
    · exact .inr (.inl (unique_up h hw hu hl uu))
    · have hdw : down ∈ w := mem_of_superset (inter_mem ht hl) fun z ⟨ht',hl'⟩ ↦
        lt_of_le_of_ne (le_of_not_gt hl') (Ne.symm ht')
      have eq := unique_up h (flip_mem hw) hu (show up ∈ flip w from hdw) uu
      exact .inr (.inr (by simpa [v, flip_twice] using congrArg flip eq))

end StoneCechProduct
