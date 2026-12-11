/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Filter
open scoped Topology

private lemma shiftedRight (j : ℕ) : Tendsto (fun m : ℕ =>
    ((2*m).choose (m+j):ℝ)/((2*m).choose m:ℝ)) atTop (𝓝 1) := by
  have center m : (0:ℝ)<(2*m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m≤2*m)
  induction j with
  | zero => simp [(center _).ne']
  | succ j ih =>
    have grow : Tendsto (fun m : ℕ => (m:ℝ)+j+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have rat := (tendsto_const_nhds.div_atTop (a := 2*(j:ℝ)+1) grow).const_sub (1:ℝ)
    have h := ih.mul rat
    convert h.congr' ((eventually_ge_atTop j).mono fun m hm => ?_) using 1
    · norm_num
    · have e := Nat.choose_succ_right_eq (2*m) (m+j)
      rw [show 2*m-(m+j)=m-j by omega] at e
      have er : ((2*m).choose (m+j+1):ℝ)*((m:ℝ)+j+1)=((2*m).choose (m+j):ℝ)*(m-j:ℕ) := by
        exact_mod_cast e
      rw [Nat.cast_sub hm] at er; rw [show m+(j+1)=m+j+1 by omega]
      field_simp [(center m).ne']; nlinarith only [er]

private lemma shifted (z : ℤ) : Tendsto (fun m : ℕ =>
    ((2*m).choose ((m:ℤ)+z).toNat:ℝ)/((2*m).choose m:ℝ)) atTop (𝓝 1) := by
  cases z with
  | ofNat j =>
    apply (shiftedRight j).congr; intro m
    change _= ((2*m).choose ((m:ℤ)+(j:ℤ)).toNat:ℝ)/((2*m).choose m:ℝ)
    rw [← Nat.cast_add,Int.toNat_natCast]
  | negSucc j =>
    apply (shiftedRight (j+1)).congr'; filter_upwards [eventually_ge_atTop (j+1)] with m hm
    rw [← Nat.choose_symm (show m+(j+1)≤2*m by omega),
      show 2*m-(m+(j+1))=((m:ℤ)+Int.negSucc j).toNat by omega]

/-- **Each fixed change near the middle layer contributes one majority's worth of influence.**
In $2m+1$ bits, a change between weights $r$ and $r+1$ contributes
$(2m+1)\binom{2m}{r}/2^{2m}$ to the total influence. Count each crossing by its
coordinate and the set of other true bits. If eventually the changes are at $m+j$
for a fixed finite set of integer offsets $j$, total influence divided by the central
single-change contribution tends to the number of offsets. This is an odd-dimensional
comparison, not an extremal bound on arbitrary polynomial threshold functions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.41, p. 139, referring to the symmetric candidate on p. 133.
It asks for that rule’s influence asymptotics, not an extremality proof. For odd input
dimensions the relative asymptotic for a fixed finite pattern of changes at fixed offsets from
the middle layer and the finite binomial formula are proved here; global extremality is not
claimed. -/
theorem central_layer_influence_ratio :
    let cuts (m : ℕ) (f : ℕ → Bool) := (range (2*m+1)).filter fun r => f r≠f (r+1)
    let I (m : ℕ) (f : ℕ → Bool) := (∑ i : Fin (2*m+1),
      ∑ S∈(univ.erase i).powerset,if f S.card≠f (S.card+1) then (1:ℝ) else 0)/(2:ℝ)^(2*m)
    let M := fun m : ℕ => (2*(m:ℝ)+1)*((2*m).choose m:ℝ)/(2:ℝ)^(2*m)
    (∀ m f, I m f=(2*(m:ℝ)+1)*(∑ r∈cuts m f, ((2*m).choose r:ℝ))/(2:ℝ)^(2*m)) ∧
      ∀ (J : Finset ℤ) (f : ℕ → ℕ → Bool),
        (∀ᶠ m in atTop, cuts m (f m)=J.image (fun j => ((m:ℤ)+j).toNat)) →
        Tendsto (fun m => I m (f m)/M m) atTop (𝓝 (J.card:ℝ)) := by
  classical
  intro cuts I M
  have exactI m f : I m f=(2*(m:ℝ)+1)*(∑ r∈cuts m f, ((2*m).choose r:ℝ))/(2:ℝ)^(2*m) := by
    have edge (i : Fin (2*m+1)) : (∑ S∈(univ.erase i).powerset,
        if f S.card≠f (S.card+1) then (1:ℝ) else 0)=∑ r∈cuts m f,((2*m).choose r:ℝ) := by
      rw [sum_powerset_apply_card (fun r => if f r≠f (r+1) then (1:ℝ) else 0)]
      have hc : (univ.erase i).card=2*m := by simp
      rw [hc]; dsimp only [cuts]; rw [sum_filter]; apply sum_congr rfl
      intro r _; split_ifs <;> simp
    dsimp only [I]; simp_rw [edge,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl
  refine ⟨exactI,?_⟩; intro J f eventually
  have h := tendsto_finsetSum J (fun j _ => shifted j)
  have eq : ∀ᶠ m in atTop,(∑ j∈J, ((2*m).choose ((m:ℤ)+j).toNat:ℝ)/((2*m).choose m:ℝ))=
      I m (f m)/M m := by
    filter_upwards [eventually,eventually_ge_atTop (J.sup Int.natAbs)] with m he big
    have lb j (hj : j∈J) : 0≤(m:ℤ)+j := by
      have b := (le_sup (f := Int.natAbs) hj).trans big; omega
    have nj : (0:ℝ)<(2*m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m≤2*m)
    rw [exactI,he,sum_image,← sum_div]
    · dsimp only [M]; field_simp
    · intro a ha b hb e; change ((m:ℤ)+a).toNat=((m:ℤ)+b).toNat at e
      have := lb a ha; have := lb b hb; omega
  simpa using h.congr' eq

end MathlibExt.Complexity
