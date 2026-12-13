/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Tape tolls with a largest-crossing refund -/

@[expose] public section
namespace FreePeak
open Finset

/-- **A seek pays its crossed tolls except the largest one.**
The empty seek costs zero. Repeated maxima are distinct sites, so just one of
their tolls is waived.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The refund tariff is local. Defined here. -/
def bill {I : Type*} (w : I → Nat) (S : Finset I) := (∑ i ∈ S,w i)-S.sup w

/-- **Cap an edge toll at the largest competing toll in the same monitored segment.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered addresses. The clipped toll is local. Defined here. -/
def clip {I : Type*} [DecidableEq I] (w : I → Nat) (P : Finset I) (i : I) :=
  min (w i) ((P.erase i).sup w)

/-- **Prefix and suffix bills determine the complete peak ambiguity of overlapping tape panels.**
In each ordered panel observe how much the bill increases when a site is added
at the end of the preceding prefix and at the start of the following suffix.
A rival fits exactly when it meets every panel's clipped lower bounds and, in
each panel, at most one entry exceeds its clip, at a site of maximal clip. Thus
overlapping panels can fix a peak or forbid raising two individually possible peaks
at once. Every fit also agrees on every sub-seek inside a panel, not just the
observed marginal bills. Sites outside all panels are unrestricted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
ordered tape setting. The overlapping refund inverse is local. Proved here. -/
theorem panels {I J : Type*} [LinearOrder I] (P : J → Finset I) (w v : I → Nat) :
    let gain := fun u i S => bill u (insert i S)-bill u S
    let arms := fun j i => ((P j).filter (· < i),(P j).filter (i < ·))
    let valid := ∀ j,∀ i ∈ P j,clip w (P j) i≤v i ∧ (clip w (P j) i<v i →
      ∀ z ∈ P j,z≠i → v z=clip w (P j) z ∧ v z≤clip w (P j) i)
    ((∀ j,∀ i ∈ P j,∀ S ∈ [(arms j i).1,(arms j i).2],gain w i S=gain v i S) ↔ valid) ∧
      (valid ↔ ∀ j,∀ S⊆P j,bill w S=bill v S) := by
  intro gain arms valid
  have supSum (u : I → Nat) (S : Finset I) : S.sup u≤∑ j ∈ S,u j :=
    Finset.sup_le (fun _ m => single_le_sum (fun _ _ => Nat.zero_le _) m)
  have marg u i (S : Finset I) (out : i ∉ S) : gain u i S=min (u i) (S.sup u) := by
    dsimp [gain,bill]; rw [sum_insert out,sup_insert]; have :=supSum u S
    change u i+_ - max _ _ - _ = _; omega
  have localCap u j i : clip u (P j) i=max (gain u i (arms j i).1) (gain u i (arms j i).2) := by
    have eq : (P j).erase i=(arms j i).1 ∪ (arms j i).2 := by
      ext z; simp only [arms,mem_erase,mem_union,mem_filter]
      rcases lt_trichotomy z i with e|e|e <;> grind
    rw [clip,eq,sup_union,marg _ _ _ (by simp [arms]),marg _ _ _ (by simp [arms])]
    change min _ (max _ _) = _; omega
  have own (u : I → Nat) p i (hi : i ∈ p) : clip u p i≤u i ∧ (clip u p i<u i →
      ∀ z ∈ p,z≠i → u z=clip u p z ∧ u z≤clip u p i) := by
    refine ⟨min_le_left ..,?_⟩; intro strict z zm zi
    have zl := le_sup (f:=u) (mem_erase.mpr ⟨zi,zm⟩)
    have il := le_sup (f:=u) (mem_erase.mpr ⟨zi.symm,hi⟩); dsimp [clip] at strict ⊢; omega
  have waive (u : I → Nat) S i (im : i ∈ S) (peak : ∀ x ∈ S,u x≤u i) :
      bill u S=∑ j ∈ S.erase i,u j := by
    have mx : S.sup u=u i := le_antisymm (Finset.sup_le peak) (le_sup im)
    have eq:=sum_erase_add S u im; dsimp [bill]; rw [mx]; omega
  have preserve (S : Finset I) (u b : I → Nat) (low : ∀ i ∈ S,b i≤u i)
      (one : ∀ i ∈ S,b i<u i → ∀ z ∈ S,z≠i → u z=b z ∧ u z≤b i) : bill u S=bill b S := by
    by_cases act : ∃ i ∈ S,b i<u i
    · obtain ⟨i,im,more⟩:=act; have near:=one i im more
      have pu j (jm : j ∈ S) : u j≤u i := by
        by_cases e : j=i; · simp [e]
        exact (near j jm e).2.trans more.le
      have pb j (jm : j ∈ S) : b j≤b i := by
        by_cases e : j=i; · simp [e]
        exact (low j jm).trans (near j jm e).2
      rw [waive _ _ _ im pu,waive _ _ _ im pb]; apply sum_congr rfl; intro j jh
      exact (near _ (mem_erase.mp jh).2 (mem_erase.mp jh).1).1
    · push Not at act; have eq j (m : j ∈ S) := le_antisymm (act j m) (low j m)
      dsimp [bill]; rw [sum_congr rfl eq]; congr 1
      exact le_antisymm (Finset.sup_le (fun j m => (eq j m).le.trans (le_sup m)))
        (Finset.sup_le (fun j m => (eq j m).ge.trans (le_sup m)))
  have all (ok : valid) j S (sub : S⊆P j) : bill w S=bill v S := by
    have eq (u : I → Nat) (law : ∀ i ∈ P j,clip w (P j) i≤u i ∧ (clip w (P j) i<u i →
        ∀ z ∈ P j,z≠i → u z=clip w (P j) z ∧ u z≤clip w (P j) i)) :
        bill u S=bill (clip w (P j)) S :=
      preserve S u _ (fun i m => (law i (sub m)).1)
        (fun i m h z zm => (law i (sub m)).2 h z (sub zm))
    exact (eq w (own w (P j))).trans (eq v (ok j)).symm
  have toArms (h : ∀ j,∀ S⊆P j,bill w S=bill v S) j i (im : i ∈ P j) S
      (m : S ∈ [(arms j i).1,(arms j i).2]) : gain w i S=gain v i S := by
    have which : S=(arms j i).1 ∨ S=(arms j i).2 := by simpa using m
    have sm : S⊆P j := by rcases which with rfl|rfl <;> exact filter_subset ..
    dsimp [gain]; rw [h _ _ sm,h _ _ (insert_subset im sm)]
  have invert (test : ∀ j,∀ i ∈ P j,∀ S ∈ [(arms j i).1,(arms j i).2],
      gain w i S=gain v i S) : valid := by
    have eq j i (im : i ∈ P j) : clip w (P j) i=clip v (P j) i := by
      rw [localCap,localCap,test j i im _ (by simp),test j i im _ (by simp)]
    intro j i im; rw [eq _ _ im]; obtain ⟨low,one⟩:=own v (P j) i im
    exact ⟨low,fun h z zm ne => ⟨(one h z zm ne).1.trans (eq _ _ zm).symm,(one h z zm ne).2⟩⟩
  exact ⟨⟨invert,fun v => toArms (all v)⟩,⟨all,fun e => invert (toArms e)⟩⟩

/-- **The possible sets of peaks above the least fit form an explicit conflict graph.**
Over finitely many monitored panels, take the greatest clipped measurement available at each edge,
or zero when it
is uncovered. This is itself a full fit and is no larger than any fit. Raising
a set of its entries by one preserves every bill precisely when every entry is
individually raisable and no two share a monitored panel. Thus overlapping
experiments impose both individual pins and genuine mutual exclusions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed motion. The least fit and joint peak criterion are local. Proved here. -/
theorem peaks {I J : Type*} [LinearOrder I] [Fintype J] (P : J → Finset I) (w : I → Nat) :
    let base := fun i => (univ.filter (fun j => i ∈ P j)).sup (fun j => clip w (P j) i)
    let fits := fun v => ∀ j,∀ S⊆P j,bill w S=bill v S
    let lift := fun (U : Finset I) i => base i+if i ∈ U then 1 else 0
    fits base ∧ (∀ v,fits v → ∀ i,base i≤v i) ∧ ∀ U : Finset I,fits (lift U) ↔
      (∀ i ∈ U,fits (lift {i})) ∧ ∀ j,(U ∩ P j).card≤1 := by
  classical
  intro base fits lift
  have below i : base i≤w i := Finset.sup_le (fun _ _ => min_le_left ..)
  have floor j i (m : i ∈ P j) : clip w (P j) i≤base i :=
    le_sup (s:=univ.filter (fun t => i ∈ P t)) (f:=fun t => clip w (P t) i)
      (mem_filter.mpr ⟨mem_univ j,m⟩)
  have between (v u : I → Nat) (ok : fits v) (lo : ∀ i,base i≤u i) (hi : ∀ i,u i≤v i) : fits u := by
    have law:=(panels P w v).2.2 ok; apply (panels P w u).2.1; intro j i m
    refine ⟨(floor j i m).trans (lo i),?_⟩; intro rise z zm ne
    obtain ⟨eq,cap⟩:=(law j i m).2 (rise.trans_le (hi i)) z zm ne
    exact ⟨le_antisymm ((hi z).trans eq.le) ((floor j z zm).trans (lo z)),(hi z).trans cap⟩
  have baseFits := between w base (fun _ _ _ => rfl) (fun _ => le_rfl) below
  refine ⟨baseFits,?_,?_⟩
  · intro u ok i; apply Finset.sup_le; intro j mem
    exact ((panels P w u).2.2 ok j i (mem_filter.mp mem).2).1
  · intro U; constructor
    · intro ok; constructor
      · intro i m; apply between (lift U) _ ok <;>
          intro z <;> dsimp [lift] <;> split_ifs <;> simp_all
      · intro j; apply card_le_one.mpr; intro a am b bm
        obtain ⟨au,ap⟩:=mem_inter.mp am; obtain ⟨bu,bp⟩:=mem_inter.mp bm; by_contra ne
        have law := (panels P w (lift U)).2.2 ok; have af:=floor j a ap; have bf:=floor j b bp
        have ax : clip w (P j) a<lift U a := by simpa [lift,au] using Nat.lt_succ_of_le af
        have e:=(law j a ap).2 ax b bp (Ne.symm ne); simp [lift,bu] at e; omega
    · rintro ⟨each,sparse⟩; apply (panels P w (lift U)).2.1; intro j i m
      have same (z : I) (zp : z ∈ P j) (a : I) (am : a ∈ U ∩ P j) : lift U z=lift {a} z := by
        have eq : z ∈ U ↔ z=a :=
          ⟨fun zm => card_le_one.mp (sparse j) z (mem_inter.mpr ⟨zm,zp⟩) a am,
          fun h => h ▸ (mem_inter.mp am).1⟩
        simp [lift,eq]
      by_cases live : (U ∩ P j).Nonempty
      · obtain ⟨a,am⟩:=live
        have law := (panels P w (lift {a})).2.2 (each a (mem_inter.mp am).1) j i m
        rw [same i m a am]; exact ⟨law.1,fun h z zm ne => (same z zm a am) ▸ law.2 h z zm ne⟩
      · have eq z (zm : z ∈ P j) : lift U z=base z := by
          have out : z ∉ U := fun mm => live ⟨z,mem_inter.mpr ⟨mm,zm⟩⟩; simp [lift,out]
        have law:=(panels P w base).2.2 baseFits j i m; rw [eq i m]
        exact ⟨law.1,fun h z zm ne => (eq z zm) ▸ law.2 h z zm ne⟩

end FreePeak
