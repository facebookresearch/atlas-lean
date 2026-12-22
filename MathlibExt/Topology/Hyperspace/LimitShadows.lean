/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.InverseLimit
public import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.ENat
import Mathlib.Tactic

/-! # Detecting finite capacity and connectedness from coordinate images -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace VietorisLimit

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {X : ι → Type*}

section Sets

variable (g : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i)
local notation "L" => InverseLimit.carrier g
local notation "π(" i ")" => (fun x : L ↦ Subtype.val x i)

private lemma finite_stage (S : Set L) (hs : S.Finite) : ∃ i, InjOn π(i) S := by
  classical
  have tough (a b : L) : ∃ i, a ≠ b → π(i) a ≠ π(i) b := by
    by_cases h : a = b; · exact ⟨Classical.arbitrary _,fun e ↦ (e h).elim⟩
    obtain ⟨i,hi⟩ : ∃ i, a.val i ≠ b.val i := by
      by_contra! eq; exact h (Subtype.ext (funext eq))
    exact ⟨i,fun _ ↦ hi⟩
  choose idx hi using tough
  obtain ⟨j,hj⟩ := ((hs.prod hs).image (fun p : L × L ↦ idx p.1 p.2)).bddAbove
  refine ⟨j,fun a ha b hb eq ↦ ?_⟩; by_contra ne
  have le := hj (mem_image_of_mem (fun p : L × L ↦ idx p.1 p.2)
    (show (a,b) ∈ S ×ˢ S from ⟨ha,hb⟩))
  exact hi a b ne (((a.prop le).symm.trans (congrArg (g le) eq)).trans (b.prop le))

/-- **A uniform finite bound is detected by the coordinate shadows.**

For any set of compatible threads over a nonempty directed preorder and any natural number
$n$, the set has at most $n$ points if and only if each of its coordinate images has at most
$n$ points. The same bound is required at every stage. This test does not require a topology,
compactness, or surjective transition maps.

Source: Finite-witness consequence derived here for the compatible families described in D. Hofmann,
R. Neves and P. Nora, [*Limits in categories of Vietoris
coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017), Theorem 3.39, p. 17, on
compact Vietoris limits. -/
theorem capacity (S : Set L) (n : ℕ) : S.encard ≤ n ↔ ∀ i, (π(i) '' S).encard ≤ n := by
  refine ⟨fun h i ↦ (encard_image_le _ _).trans h,fun h ↦ ?_⟩
  by_contra! lt
  have succ : ((n+1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_succ]; exact ENat.natCast_add_one_le_iff.mpr lt
  obtain ⟨B,hB,card⟩ := exists_subset_encard_eq succ
  have fin := finite_of_encard_le_coe card.le
  obtain ⟨i,inj⟩ := finite_stage g B fin
  have hh := (encard_le_encard (image_mono (f := π(i)) hB)).trans (h i)
  rw [inj.encard_image,card,Nat.cast_le] at hh; omega

end Sets

variable [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
variable (f : ∀ ⦃i j : ι⦄, i ≤ j → C(X j, X i))
local notation "L" => InverseLimit.carrier (fun _ _ h x ↦ f h x)
local notation "Sh" =>
  InverseLimit.carrier (fun _ _ h ↦ Compacts.map (f h) (ContinuousMap.continuous (f h)))
local notation "π(" i ")" => (fun x : L ↦ Subtype.val x i)

private lemma separate (A B : Compacts L) (hab : Disjoint (A : Set L) B) :
    ∃ i, Disjoint (π(i) '' (A : Set L)) (π(i) '' (B : Set L)) := by
  obtain ⟨i,V,_,ha,hb⟩ := compact_cylinder f A B.isCompact.isClosed.isOpen_compl
    (disjoint_left.mp hab)
  refine ⟨i,disjoint_left.mpr ?_⟩; rintro _ ⟨a,ha',rfl⟩ ⟨b,hb',e⟩
  exact hb (show π(i) b ∈ V from e ▸ ha ha') hb'

/-- **Connectedness of a compact set is detected by its shadows.**

A compact set in a nonempty directed inverse limit of Hausdorff spaces is connected if and
only if all its coordinate images are connected. Here connected sets must be nonempty.
No compactness or connectedness of the ambient spaces is required.

Source: Connectedness test derived here in the setting of D. Hofmann, R. Neves and P. Nora, [*Limits
in categories of Vietoris coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2
(2017), Theorem 3.39, p. 17, on preservation of codirected limits by the compact Vietoris functor.
-/
theorem connected (K : Compacts L) : IsConnected (K : Set L) ↔
    ∀ i, IsConnected ((shadows f K).val i : Set (X i)) := by
  have cp (i : ι) : Continuous π(i) := (continuous_apply i).comp continuous_subtype_val
  refine ⟨fun h i ↦ h.image _ (cp i).continuousOn,fun h ↦ ⟨?_,?_⟩⟩
  · obtain ⟨_,x,hx,_⟩ := (h (Classical.arbitrary ι)).nonempty; exact ⟨x,hx⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed).mpr
  intro U V hu hv hcv hd
  let A : Compacts L := ⟨(K : Set L) ∩ U,K.isCompact.inter_right hu⟩
  let B : Compacts L := ⟨(K : Set L) ∩ V,K.isCompact.inter_right hv⟩
  have dj : Disjoint (A : Set L) B := hd.mono inter_subset_right inter_subset_right
  obtain ⟨i,hi⟩ := separate f A B dj
  have cover : π(i) '' (K : Set L) ⊆ (π(i) '' (A : Set L)) ∪ (π(i) '' (B : Set L)) := by
    rintro _ ⟨x,hx,rfl⟩; rcases hcv hx with hU | hV
    · exact Or.inl ⟨x,⟨hx,hU⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hV⟩,rfl⟩
  have either := (isPreconnected_iff_subset_of_fully_disjoint_closed
    ((K.isCompact.image (cp i)).isClosed)).mp (h i).2 _ _ (A.isCompact.image (cp i)).isClosed
    (B.isCompact.image (cp i)).isClosed cover hi
  rcases either with left | right
  · left; intro x hx; exact (hcv hx).resolve_right fun hv' ↦ disjoint_left.mp hi
      (left (mem_image_of_mem _ hx)) ⟨x,⟨hx,hv'⟩,rfl⟩
  · right; intro x hx; exact (hcv hx).resolve_left fun hu' ↦ disjoint_left.mp hi
      ⟨x,⟨hx,hu'⟩,rfl⟩ (right (mem_image_of_mem _ hx))

/-- **The Vietoris comparison restricts to subcontinua.**

For a nonempty directed inverse system of Hausdorff spaces, the space of nonempty compact
connected subsets of the limit is homeomorphic to the compatible compact families whose
members are all connected. The comparison still sends a continuum to its actual coordinate
images, with the subspace topologies on both sides.

Source: Restriction derived here from the compact Vietoris theorem of Zenor, as reported by D.
Hofmann, R. Neves and P. Nora, [*Limits in categories of Vietoris
coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017), Theorem 3.39, p. 17. -/
theorem continuum_model [InverseSystem (fun i j (h : i ≤ j) x ↦ f h x)] :
    ∃ e : {K : Compacts L // IsConnected (K : Set L)} ≃ₜ
        {A : Sh // ∀ i, IsConnected (A.val i : Set (X i))},
      ∀ K, (e K).val = shadows f K.val := by
  obtain ⟨h,hh,_⟩ := reconstruction f
  exact ⟨h.subtype (fun K ↦ by rw [hh]; exact connected f K),fun K ↦ hh K.val⟩

end VietorisLimit
