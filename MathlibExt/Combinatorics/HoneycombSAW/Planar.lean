/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Turning
import MathlibExt.Combinatorics.HoneycombSAW.Umlauf

/-!
# Winding of loops and of walks in a parallelogram

Planar input for the parafermionic observable: the winding of a simple loop closed at a vertex
that a self-avoiding walk from the boundary reaches, and the winding of self-avoiding walks
from the bottom of a parallelogram to each of its sides.

The parallelogram `InPara T L` is `0 ≤ y < T`, `-L ≤ x ≤ L` in lattice coordinates. Walks
start at the origin, entered from `below`.

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge
open Umlauf

/-- A simple loop through `v`, closed by a self-avoiding walk from the origin in the upper
half-plane that reaches `v`, winds once, with the sign opposite to the walk's turn at `v`. -/
theorem loop_winding (pre rest : List HoneycombVertex) (v w₁ : HoneycombVertex)
    (hsaw : IsSAWList (pre ++ v :: w₁ :: rest))
    (hhead : (pre ++ v :: w₁ :: rest).head? = some origin)
    (hy : ∀ u ∈ pre ++ v :: w₁ :: rest, 0 ≤ u.y)
    (hlen : 1 ≤ rest.length)
    (hclose : Adjacent ((w₁ :: rest).getLast (List.cons_ne_nil _ _)) v) :
    cycleWinding (v :: w₁ :: rest) =
      -6 * turn ((below :: pre).getLast (List.cons_ne_nil _ _)) v w₁ := by
  have hcv : (v :: w₁ :: rest).IsChain Adjacent := List.IsChain.right_of_append hsaw.2
  -- no triangles: the loop has at least four vertices
  have hlen2 : 2 ≤ rest.length := by
    rcases rest with _ | ⟨z, _ | ⟨z', rest⟩⟩
    · simp at hlen
    · exfalso
      have h1 : Adjacent v w₁ := List.IsChain.rel hcv
      have h2 : Adjacent w₁ z := List.IsChain.rel hcv.tail
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hclose
      have s1 := side_ne_of_adj h1
      have s2 := side_ne_of_adj h2
      have s3 := side_ne_of_adj hclose
      revert s1 s2 s3
      cases v.side <;> cases w₁.side <;> cases z.side <;> simp
    · simp
  obtain ⟨l, y, z, rfl⟩ := exists_eq_append_pair hlen2
  have hzv : Adjacent z v := by simpa using hclose
  have hbel : below ∉ pre ++ v :: w₁ :: (l ++ [y, z]) := fun h ↦ by
    have := hy below h
    rw [below_y] at this
    omega
  have hsaw' : IsSAWList (below :: (pre ++ v :: w₁ :: (l ++ [y, z]))) := by
    refine ⟨List.nodup_cons.mpr ⟨hbel, hsaw.1⟩, List.isChain_cons.mpr ⟨?_, hsaw.2⟩⟩
    intro b hb
    rw [hhead] at hb
    cases hb
    exact below_adj_origin
  exact loop_core hsaw' hy hzv

/-- The parallelogram $0 \le y < T$, $-L \le x \le L$. -/
def InPara (T L : ℕ) (v : HoneycombVertex) : Prop :=
  0 ≤ v.y ∧ v.y < T ∧ -(L : ℤ) ≤ v.x ∧ v.x ≤ L

/-- Self-avoiding walks from the origin inside the parallelogram. -/
def ParaWalk (T L : ℕ) (l : List HoneycombVertex) : Prop :=
  IsSAWList l ∧ l.head? = some origin ∧ ∀ v ∈ l, InPara T L v

private theorem exit_saw {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l)
    {z e : HoneycombVertex} (hz : l.getLast? = some z) (hze : Adjacent z e) (he : e ∉ l)
    (hbe : below ≠ e) : IsSAWList (below :: (l ++ [e])) := by
  obtain ⟨⟨hnd, hc⟩, hhead, hin⟩ := hl
  have hbl : below ∉ l := fun h ↦ by
    have := (hin below h).1
    rw [below_y] at this
    omega
  refine ⟨List.nodup_cons.mpr ⟨?_, ?_⟩, List.isChain_cons.mpr ⟨?_, ?_⟩⟩
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hbl, hbe⟩
  · exact List.nodup_append.mpr ⟨hnd, by simp, fun a ha b hb ↦ by
      simp only [List.mem_singleton] at hb
      rintro rfl
      exact he (hb ▸ ha)⟩
  · intro b hb
    have hne : l ≠ [] := by rintro rfl; simp at hz
    rw [List.head?_append_of_ne_nil _ hne, hhead] at hb
    cases hb
    exact below_adj_origin
  · rw [List.isChain_append]
    refine ⟨hc, by simp, ?_⟩
    intro a ha b hb
    rw [hz] at ha
    cases ha
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← hb]
    exact hze

private theorem head_of_paraWalk {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l)
    (hne : l ≠ []) : l.head hne = origin := by
  have := hl.2.1
  rw [List.head?_eq_some_head hne] at this
  exact Option.some_injective _ this

private theorem cb_nonneg_of_para {T L : ℕ} {u : HoneycombVertex} (h : InPara T L u) : 0 ≤ cb u :=
  cb_nonneg h.1

theorem winding_exit_top {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {i : ℤ}
    (hz : l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩) :
    winding (below :: (l ++ [⟨i, T, false⟩])) = 0 := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  set z : HoneycombVertex := ⟨i, (T : ℤ) - 1, true⟩ with hzdef
  set e : HoneycombVertex := ⟨i, T, false⟩ with hedef
  have hze : Adjacent z e := ⟨2, by simp [step, hzdef, hedef]⟩
  have he : e ∉ l := fun h ↦ by
    have := (hl.2.2 e h).2.1
    simp [hedef] at this
  have hbe : below ≠ e := by simp [below, hedef]
  have hsaw := exit_saw hl hz hze he hbe
  have hcb : ∀ u ∈ l, 0 ≤ cb u ∧ cb u ≤ cb e - 2 := by
    intro u hu
    obtain ⟨h0, h1, -, -⟩ := hl.2.2 u hu
    simp only [cb, hedef]
    split_ifs <;> omega
  have key := hopf_exit hne hsaw Complex.I_ne_zero Complex.I_ne_zero
    (fun y hy ↦ im_nonneg_halfplane (by
      rw [cb_below]
      rcases List.mem_append.mp hy with hy | hy
      · have := (hcb y hy).1; omega
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [cb, hedef]
        omega))
    (fun y hy ↦ im_nonneg_halfplane (by
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [cb_below]
        simp only [cb, hedef]
        omega
      · have := (hcb y hy).2; omega))
  rw [head_of_paraWalk hl hne, getLast_of_getLast? hz hne, dir_below_origin] at key
  have hup : dir z e = ⟨0, Real.sqrt 3⟩ := by
    apply Complex.ext <;> simp [dir_re, dir_im, ca, cb, hzdef, hedef] <;> ring
  rw [hup, arg_div_I_of_up (by positivity)] at key
  have : (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) = 0 := by rw [key]; ring
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.mp this).resolve_right hpi

theorem winding_exit_bottom {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l)
    {i : ℤ} (hi : i ≠ 0) (hz : l.getLast? = some ⟨i, 0, false⟩) :
    winding (below :: (l ++ [⟨i, -1, true⟩])) = if i < 0 then 3 else -3 := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  set z : HoneycombVertex := ⟨i, 0, false⟩ with hzdef
  set e : HoneycombVertex := ⟨i, -1, true⟩ with hedef
  have hze : Adjacent z e := ⟨2, by simp [step, hzdef, hedef]⟩
  have he : e ∉ l := fun h ↦ by
    have := (hl.2.2 e h).1
    simp [hedef] at this
  have hbe : below ≠ e := by simp [below, hedef, Ne.symm hi]
  have hsaw := exit_saw hl hz hze he hbe
  have hcbe : cb e = -2 := by simp [cb, hedef]
  have key := hopf_exit hne hsaw Complex.I_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (fun y hy ↦ im_nonneg_halfplane (by
      rw [cb_below]
      rcases List.mem_append.mp hy with hy | hy
      · have := cb_nonneg_of_para (hl.2.2 y hy); omega
      · simp only [List.mem_singleton] at hy
        subst hy; omega))
    (fun y hy ↦ im_nonpos_halfplane (by
      rw [hcbe]
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [cb_below]
      · have := cb_nonneg_of_para (hl.2.2 y hy); omega))
  rw [head_of_paraWalk hl hne, getLast_of_getLast? hz hne, dir_below_origin,
    arg_div_I_of_up (by positivity)] at key
  have hdown : dir z e = ⟨0, -Real.sqrt 3⟩ := by
    apply Complex.ext
    · simp [dir_re, ca, cb, hzdef, hedef]
    · simp [dir_im, cb, hzdef, hedef]
      ring
  have hD1 : dir below e / Complex.I = ⟨0, -(3 * i)⟩ := by
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp [dir_re, dir_im, ca, cb, below, hedef]
  have hD2 : dir below e / -Complex.I = ⟨0, 3 * i⟩ := by
    rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]
    apply Complex.ext <;> simp [dir_re, dir_im, ca, cb, below, hedef]
  rw [hdown, arg_div_neg_I_of_down (by positivity), hD1, hD2] at key
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  split_ifs with hneg
  · have h1 : (0 : ℝ) < -(3 * i) := by
      have : (i : ℝ) < 0 := by exact_mod_cast hneg
      linarith
    have h2 : (3 * i : ℝ) < 0 := by linarith
    rw [arg_up h1, arg_down h2] at key
    have : (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) =
        ((3 : ℤ) : ℝ) * (Real.pi / 3) := by
      rw [key]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hpi this
  · have hpos : (0 : ℝ) < i := by
      have : 0 < i := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hi)
      exact_mod_cast this
    have h1 : -(3 * i : ℝ) < 0 := by linarith
    have h2 : (0 : ℝ) < 3 * i := by linarith
    rw [arg_down h1, arg_up h2] at key
    have : (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) =
        ((-3 : ℤ) : ℝ) * (Real.pi / 3) := by
      rw [key]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hpi this

theorem winding_exit_left {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {j : ℤ}
    (hz : l.getLast? = some ⟨-(L : ℤ), j, false⟩) :
    winding (below :: (l ++ [⟨-(L : ℤ) - 1, j, true⟩])) = 1 := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  set z : HoneycombVertex := ⟨-(L : ℤ), j, false⟩ with hzdef
  set e : HoneycombVertex := ⟨-(L : ℤ) - 1, j, true⟩ with hedef
  have hzl : z ∈ l := by
    rw [← getLast_of_getLast? hz hne]; exact List.getLast_mem hne
  have hj : 0 ≤ j := (hl.2.2 z hzl).1
  have hze : Adjacent z e := ⟨1, by simp [step, hzdef, hedef]⟩
  have he : e ∉ l := fun h ↦ by
    have := (hl.2.2 e h).2.2.1
    simp [hedef] at this
  have hbe : below ≠ e := by
    simp only [below, hedef, ne_eq, HoneycombVertex.mk.injEq, not_and]
    intro h; omega
  have hsaw := exit_saw hl hz hze he hbe
  have h₁ : ∀ y ∈ l ++ [e], |Complex.arg (dir below y / Complex.I)| ≤ Real.pi / 2 :=
    fun y hy ↦ im_nonneg_halfplane (by
      rw [cb_below]
      rcases List.mem_append.mp hy with hy | hy
      · have := cb_nonneg_of_para (hl.2.2 y hy); omega
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [cb, hedef]
        omega)
  have h₂ : ∀ y ∈ below :: l, |Complex.arg (dir y e / nL)| ≤ Real.pi / 2 :=
    fun y hy ↦ halfplane_nL (by
      rcases List.mem_cons.mp hy with rfl | hy
      · simp only [ca, below, hedef]
        omega
      · have hx := (hl.2.2 y hy).2.2.1
        simp only [ca, hedef]
        split_ifs <;> omega)
  have key := hopf_exit hne hsaw Complex.I_ne_zero nL_ne_zero h₁ h₂
  rw [head_of_paraWalk hl hne, getLast_of_getLast? hz hne, dir_below_origin,
    arg_div_I_of_up (by positivity)] at key
  have hze' : dir z e = nL := by
    apply Complex.ext
    · simp [dir_re, ca, cb, hzdef, hedef, nL]
      ring
    · simp [dir_im, cb, hzdef, hedef, nL]
  rw [hze', div_self nL_ne_zero, Complex.arg_one] at key
  have hadd := arg_div_eq_add_of_halfplanes (dir_ne_zero hbe) nL_ne_zero Complex.I_ne_zero
    (h₁ e (by simp)) (h₂ below (by simp))
    (by rw [arg_nL_div_I, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  rw [hadd, arg_nL_div_I] at key
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  have : (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) = ((1 : ℤ) : ℝ) * (Real.pi / 3) := by
    rw [key]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ hpi this

theorem winding_exit_right {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {j : ℤ}
    (hz : l.getLast? = some ⟨(L : ℤ), j, true⟩) :
    winding (below :: (l ++ [⟨(L : ℤ) + 1, j, false⟩])) = -2 := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  set z : HoneycombVertex := ⟨(L : ℤ), j, true⟩ with hzdef
  set e : HoneycombVertex := ⟨(L : ℤ) + 1, j, false⟩ with hedef
  have hzl : z ∈ l := by
    rw [← getLast_of_getLast? hz hne]; exact List.getLast_mem hne
  have hj : 0 ≤ j := (hl.2.2 z hzl).1
  have hze : Adjacent z e := ⟨1, by simp [step, hzdef, hedef]⟩
  have he : e ∉ l := fun h ↦ by
    have := (hl.2.2 e h).2.2.2
    simp [hedef] at this
  have hbe : below ≠ e := by simp [below, hedef]
  have hsaw := exit_saw hl hz hze he hbe
  have h₁ : ∀ y ∈ l ++ [e], |Complex.arg (dir below y / Complex.I)| ≤ Real.pi / 2 :=
    fun y hy ↦ im_nonneg_halfplane (by
      rw [cb_below]
      rcases List.mem_append.mp hy with hy | hy
      · have := cb_nonneg_of_para (hl.2.2 y hy); omega
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [cb, hedef]
        omega)
  have h₂ : ∀ y ∈ below :: l, |Complex.arg (dir y e / nR)| ≤ Real.pi / 2 :=
    fun y hy ↦ halfplane_nR (by
      rcases List.mem_cons.mp hy with rfl | hy
      · simp only [ca, below, hedef]
        omega
      · have hx := (hl.2.2 y hy).2.2.2
        simp only [ca, hedef]
        split_ifs <;> omega)
  have key := hopf_exit hne hsaw Complex.I_ne_zero nR_ne_zero h₁ h₂
  rw [head_of_paraWalk hl hne, getLast_of_getLast? hz hne, dir_below_origin,
    arg_div_I_of_up (by positivity)] at key
  have hze' : dir z e = nR := by
    apply Complex.ext
    · simp [dir_re, ca, cb, hzdef, hedef, nR]
      ring
    · simp [dir_im, cb, hzdef, hedef, nR]
  rw [hze', div_self nR_ne_zero, Complex.arg_one] at key
  have hadd := arg_div_eq_add_of_halfplanes (dir_ne_zero hbe) nR_ne_zero Complex.I_ne_zero
    (h₁ e (by simp)) (h₂ below (by simp))
    (by rw [arg_nR_div_I, abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  rw [hadd, arg_nR_div_I] at key
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  have : (winding (below :: (l ++ [e])) : ℝ) * (Real.pi / 3) =
      ((-2 : ℤ) : ℝ) * (Real.pi / 3) := by
    rw [key]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ hpi this

end Combinatorics.HoneycombSAW
