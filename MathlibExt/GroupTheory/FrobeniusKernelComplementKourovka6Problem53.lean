/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import MathlibExt.GroupTheory.FrobeniusGroupShared
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Embedding in a Frobenius kernel (Kourovka Notebook Problem 6.53)

Every group embeds in the kernel of a Frobenius group. The witness in the proof has an infinite
cyclic complement acting by shifts on group-valued sequences that are the identity below some
bound. The proof solves the shift-difference equation to show that every element outside the
kernel has a unique kernel conjugator taking it into the complement.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 6.53 (V. P. Shunkov):
  <https://arxiv.org/html/1401.0300v49#p1655>.
* V. V. Bludov, *On Frobenius groups*, Siberian Mathematical Journal 38 (1997), no. 6,
  1054–1056, first result (zbMATH review Zbl 0941.20027): <https://doi.org/10.1007/BF02675933>.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusGroupShared

/-- **Frobenius groups from unique kernel conjugators.** Let `F` be a nontrivial normal subgroup
with nontrivial complement `H`. If each element outside `F` can be conjugated into `H` by a unique
element of `F`, then `F` and `H` are the kernel and complement of a Frobenius group. -/
theorem IsFrobeniusGroup.of_unique_kernel_conjugator {G : Type*} [Group G] {F H : Subgroup G}
    (hF : F.Normal) (hFH : F.IsComplement' H) (hF₀ : F ≠ ⊥) (hH₀ : H ≠ ⊥)
    (huniq : ∀ x ∉ F, ∃! f : F, (f : G)⁻¹ * x * f ∈ H) : IsFrobeniusGroup F H := by
  have hinf : F ⊓ H = ⊥ := hFH.disjoint.eq_bot
  have eq_one {x : G} (hxF : x ∈ F) (hxH : x ∈ H) : x = 1 := by
    have hx : x ∈ F ⊓ H := ⟨hxF, hxH⟩
    rwa [hinf, Subgroup.mem_bot] at hx
  refine ⟨hF, hinf, hFH.sup_eq_top, hF₀, hH₀, ?_, ?_⟩
  · intro g hg
    refine le_antisymm (fun x hx => ?_) bot_le
    apply Subgroup.mem_bot.mpr
    by_contra hx₁
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx.2
    change g * y * g⁻¹ = x at he
    obtain ⟨⟨f, k⟩, hfk, -⟩ := (Subgroup.isComplement'_def.mp hFH).existsUnique g
    change (f : G) * k = g at hfk
    have hfx : (f : G)⁻¹ * x * f ∈ H := by
      rw [← he, ← hfk, mul_inv_rev]
      have h : (f : G)⁻¹ * ((f : G) * k * y * ((k : G)⁻¹ * (f : G)⁻¹)) * f =
          (k : G) * y * (k : G)⁻¹ := by group
      rw [h]
      exact H.mul_mem (H.mul_mem k.property hy) (H.inv_mem k.property)
    obtain ⟨f₀, _, hf₀⟩ := huniq x (fun hxF => hx₁ (eq_one hxF hx.1))
    have h1 : (1 : F) = f₀ := hf₀ 1 (by simpa using hx.1)
    have hff : f = 1 := (hf₀ f hfx).trans h1.symm
    exact hg (by rw [← hfk, hff]; simp)
  · intro x
    constructor
    · rintro ⟨hx, hx₁⟩ g h
      obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp h
      change g * y * g⁻¹ = x at he
      have hyF : y ∈ F := by
        have he' : g⁻¹ * x * (g⁻¹)⁻¹ = y := by
          rw [← he]
          group
        exact he' ▸ hF.conj_mem x hx g⁻¹
      exact hx₁ (by simpa [eq_one hyF hy] using he.symm)
    · intro hx
      refine ⟨?_, ?_⟩
      · by_contra h
        obtain ⟨f, hf, -⟩ := huniq x h
        apply hx f
        refine ⟨(f : G)⁻¹ * x * f, hf, ?_⟩
        change (f : G) * ((f : G)⁻¹ * x * f) * (f : G)⁻¹ = x
        group
      · rintro rfl
        exact hx 1 (Subgroup.one_mem _)

end MathlibExt.GroupTheory.FrobeniusGroupShared

namespace Int

/-- **Multiplicative shift difference.** For a group-valued sequence on the integers,
multiply it pointwise by the inverse of its translate by `n`. -/
def mulShiftDifference {C : Type*} [Group C] (n : ℤ) (u : ℤ → C) : ℤ → C :=
  u * (fun i => u (i - n))⁻¹

/-- **Value of the multiplicative shift difference.** At index `i`, multiply the value of the
sequence at `i` by the inverse of its value at `i - n`, in that order. -/
theorem mulShiftDifference_apply {C : Type*} [Group C] (n : ℤ) (u : ℤ → C) (i : ℤ) :
    mulShiftDifference n u i = u i * (u (i - n))⁻¹ := rfl

end Int

namespace MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

open SemidirectProduct
open scoped Pointwise
open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)

/-- Kourovka 6.53 (V. P. Shunkov), first answer: every group embeds into the kernel of some
Frobenius group. -/
def everyGroupEmbedsInFrobeniusKernel : Prop :=
  ∀ (K : Type) [Group K], ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧
    ∃ ι : K →* G, Function.Injective ι ∧ ι.range ≤ F

private def leftBounded (C : Type*) [Group C] : Subgroup (ℤ → C) where
  carrier := {f | ∃ m : ℤ, ∀ i < m, f i = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨min m n, fun i hi => by simp [hm i (hi.trans_le (min_le_left ..)),
      hn i (hi.trans_le (min_le_right ..))]⟩
  inv_mem' := by
    rintro f ⟨m, hm⟩
    exact ⟨m, fun i hi => by simp [hm i hi]⟩

variable {C : Type*} [Group C]

private def translate (n : ℤ) (f : leftBounded C) : leftBounded C :=
  ⟨fun i => f.val (i - n), by
    obtain ⟨m, hm⟩ := f.property
    exact ⟨m + n, fun i hi => hm _ (by omega)⟩⟩

private def shift : Multiplicative ℤ →* MulAut (leftBounded C) where
  toFun n :=
    { toFun := translate n.toAdd
      invFun := translate (-n.toAdd)
      left_inv := fun f => Subtype.ext (funext fun i => by
        change f.val (i - -n.toAdd - n.toAdd) = f.val i
        exact congrArg f.val (by omega))
      right_inv := fun f => Subtype.ext (funext fun i => by
        change f.val (i - n.toAdd - -n.toAdd) = f.val i
        exact congrArg f.val (by omega))
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    refine Subtype.ext (funext fun i => ?_)
    change f.val (i - 0) = f.val i
    rw [sub_zero]
  map_mul' n m := by
    apply MulEquiv.ext
    intro f
    refine Subtype.ext (funext fun i => ?_)
    change f.val (i - (n.toAdd + m.toAdd)) = f.val (i - n.toAdd - m.toAdd)
    exact congrArg f.val (by omega)

private def difference (n : ℤ) (u : leftBounded C) : leftBounded C :=
  ⟨Int.mulShiftDifference n u.val, (u * (shift (Multiplicative.ofAdd n) u)⁻¹).property⟩

private lemma difference_apply (n : ℤ) (u : leftBounded C) (i : ℤ) :
    (difference n u).val i = u.val i * (u.val (i - n))⁻¹ :=
  Int.mulShiftDifference_apply n u.val i

-- Set the solution to 1 below m and work forward by steps of n.
private def solveDifference (f : ℤ → C) (m n : ℤ) (hn : 0 < n) (i : ℤ) : C :=
  (measure (fun j : ℤ => (j - m + 1).toNat)).wf.fix
    (fun j rec => if hj : j < m then 1 else f j * rec (j - n) (by
      change (j - n - m + 1).toNat < (j - m + 1).toNat
      omega)) i

private lemma solveDifference_eq (f : ℤ → C) (m n : ℤ) (hn : 0 < n) (i : ℤ) :
    solveDifference f m n hn i =
      if i < m then 1 else f i * solveDifference f m n hn (i - n) := by
  conv_lhs => rw [solveDifference, WellFounded.fix_eq]
  by_cases hi : i < m
  · rw [dite_eq_left hi, ite_eq_left hi]
  · rw [dite_eq_right hi, ite_eq_right hi]
    rfl

private lemma difference_bijective_pos {n : ℤ} (hn : 0 < n) :
    Function.Bijective (difference (C := C) n) := by
  constructor
  · intro u v h
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := v.property
    let m := min a b
    have agree (i : ℤ) : u.val i = v.val i := by
      induction hk : (i - m + 1).toNat using Nat.strong_induction_on generalizing i with
      | ind k ih =>
        by_cases hi : i < m
        · rw [ha i (hi.trans_le (min_le_left ..)), hb i (hi.trans_le (min_le_right ..))]
        · have he := congrFun (congrArg Subtype.val h) i
          have hprev : u.val (i - n) = v.val (i - n) := ih _ (by omega) (i - n) rfl
          rw [difference_apply, difference_apply, hprev] at he
          exact mul_right_cancel he
    exact Subtype.ext (funext agree)
  · intro f
    obtain ⟨m, hm⟩ := f.property
    let u : leftBounded C := ⟨solveDifference f.val m n hn,
      ⟨m, fun i hi => (solveDifference_eq f.val m n hn i).trans (ite_eq_left hi)⟩⟩
    refine ⟨u, Subtype.ext (funext fun i => ?_)⟩
    rw [difference_apply, mul_inv_eq_iff_eq_mul]
    change solveDifference f.val m n hn i = f.val i * solveDifference f.val m n hn (i - n)
    by_cases hi : i < m
    · rw [solveDifference_eq f.val m n hn i, ite_eq_left hi, hm i hi, one_mul,
        solveDifference_eq, ite_eq_left (by omega)]
    · rw [solveDifference_eq f.val m n hn i, ite_eq_right hi]

private lemma difference_bijective {n : ℤ} (hn : n ≠ 0) :
    Function.Bijective (difference (C := C) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · let e := (shift (C := C) (Multiplicative.ofAdd n)).toEquiv
    have hb := (e.bijective.comp inv_involutive.bijective).comp
      (difference_bijective_pos (C := C) (n := -n) (by omega))
    convert hb using 1
    funext u
    refine Subtype.ext (funext fun i => ?_)
    change _ = ((difference (-n) u).val (i - n))⁻¹
    rw [difference_apply, difference_apply, show i - n - -n = i by omega, mul_inv_rev, inv_inv]
  · exact difference_bijective_pos h

private def delta (i : ℤ) : C →* leftBounded C :=
  (MonoidHom.mulSingle (fun _ : ℤ => C) i).codRestrict (leftBounded C) fun c =>
    ⟨i, fun _ hj => by
      rw [MonoidHom.mulSingle_apply]
      exact Pi.mulSingle_eq_of_ne (M := fun _ : ℤ => C) hj.ne c⟩

private lemma delta_injective (i : ℤ) : Function.Injective (delta (C := C) i) := by
  intro a b h
  have h' := congrArg (fun f : leftBounded C => f.val i) h
  change Pi.mulSingle (M := fun _ : ℤ => C) i a i =
    Pi.mulSingle (M := fun _ : ℤ => C) i b i at h'
  simpa using h'

private abbrev ShiftGroup (C : Type*) [Group C] := (leftBounded C) ⋊[shift] Multiplicative ℤ

private lemma shift_frobenius [Nontrivial C] :
    IsFrobeniusGroup ((rightHom : ShiftGroup C →* Multiplicative ℤ).ker)
      ((inr : Multiplicative ℤ →* ShiftGroup C).range) := by
  let F := (rightHom : ShiftGroup C →* Multiplicative ℤ).ker
  let H := (inr : Multiplicative ℤ →* ShiftGroup C).range
  have hF (g : ShiftGroup C) : g ∈ F ↔ g.right = 1 := Iff.rfl
  have hH (g : ShiftGroup C) : g ∈ H ↔ g.left = 1 := by
    constructor
    · rintro ⟨n, rfl⟩
      exact left_inr n
    · intro h
      exact ⟨g.right, SemidirectProduct.ext h.symm (right_inr g.right)⟩
  let f (u : leftBounded C) : F := ⟨inl u, (hF _).mpr (right_inl u)⟩
  have hf (x : F) : f x.val.left = x := by
    apply Subtype.ext
    exact SemidirectProduct.ext (left_inl _) ((right_inl _).trans ((hF _).mp x.property).symm)
  apply IsFrobeniusGroup.of_unique_kernel_conjugator (MonoidHom.normal_ker _)
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · refine disjoint_iff_inf_le.mpr fun g hg => ?_
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext ((hH g).mp hg.2) ((hF g).mp hg.1))
    · apply Set.eq_univ_of_forall
      intro g
      exact Set.mem_mul.mpr ⟨inl g.left, (f g.left).property, inr g.right,
        ⟨g.right, rfl⟩, inl_left_mul_inr_right g⟩
  · let : Nontrivial (leftBounded C) := (delta_injective (C := C) 0).nontrivial
    rw [Subgroup.ne_bot_iff_exists_ne_one]
    obtain ⟨u, hu⟩ := exists_ne (1 : leftBounded C)
    exact ⟨f u, fun h => hu (congrArg (fun x : F => x.val.left) h)⟩
  · rw [Subgroup.ne_bot_iff_exists_ne_one]
    let z := Multiplicative.ofAdd (1 : ℤ)
    refine ⟨⟨inr z, ⟨z, rfl⟩⟩, fun h => ?_⟩
    exact (by decide : z ≠ 1) (by simpa using congrArg (fun x : H => x.val.right) h)
  · intro x hx
    have hne : x.right.toAdd ≠ 0 := fun h => hx ((hF _).mpr (Multiplicative.toAdd.injective h))
    have hd := difference_bijective (C := C) hne
    obtain ⟨u, hu⟩ := hd.2 x.left
    have hiff (v : leftBounded C) :
        (f v : ShiftGroup C)⁻¹ * x * (f v : ShiftGroup C) ∈ H ↔
          difference x.right.toAdd v = x.left := by
      change (inl v : ShiftGroup C)⁻¹ * x * inl v ∈ H ↔ difference x.right.toAdd v = x.left
      change _ ↔ v * (shift x.right v)⁻¹ = x.left
      rw [hH, ← map_inv, mul_left, mul_left, mul_right, left_inl, right_inl, map_one,
        MulAut.one_apply, one_mul, mul_assoc, inv_mul_eq_iff_eq_mul, mul_one,
        mul_inv_eq_iff_eq_mul, eq_comm, left_inl]
    refine ⟨f u, (hiff u).mpr hu, fun y hy => ?_⟩
    have he : y.val.left = u := hd.1 ((hiff _).mp (hf y ▸ hy) |>.trans hu.symm)
    rw [← hf y, he]

/-- **Every group embeds in a Frobenius kernel (Kourovka 6.53).** Every group embeds into the
kernel of some Frobenius group, the first answer of the Kourovka Archive to Problem 6.53
(V. P. Shunkov), <https://arxiv.org/html/1401.0300v49#p1655>. Source: V. V. Bludov,
*On Frobenius groups*, Siberian Mathematical Journal 38 (1997), no. 6, 1054–1056,
first result (zbMATH review Zbl 0941.20027), <https://doi.org/10.1007/BF02675933>. -/
public theorem everyGroupEmbedsInFrobeniusKernel_holds : everyGroupEmbedsInFrobeniusKernel := by
  intro K _
  let C := K × Multiplicative ℤ
  let e : K →* ShiftGroup C := inl.comp ((delta (C := C) 0).comp (MonoidHom.inl _ _))
  refine ⟨ShiftGroup C, inferInstance, rightHom.ker, inr.range, shift_frobenius, e,
    inl_injective.comp ((delta_injective 0).comp (fun _ _ h => congrArg Prod.fst h)), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker]
  exact rightHom_inl _

end MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted
