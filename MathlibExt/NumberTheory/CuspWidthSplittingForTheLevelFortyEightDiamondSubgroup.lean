/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Cusp-width splitting for the level-forty-eight diamond subgroup -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def H : List ℕ :=
  [1, 17, 31, 47]

private def act (u : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (u * x.1 % 48, u * x.2 % 48)

private def code (x : ℕ × ℕ) : ℕ :=
  48 * x.1 + x.2

private def tag (x : ℕ × ℕ) : ℕ :=
  min (min (code x) (code (act 17 x))) (min (code (act 31 x)) (code (act 47 x)))

private def domain : List (ℕ × ℕ) :=
  (List.range 48).flatMap fun c ↦ (List.range 48).map (fun d ↦ (c, d))

private def raw : List (ℕ × ℕ) :=
  domain.filter fun x ↦ (x.1.gcd x.2).gcd 48 == 1

private def rep : List (ℕ × ℕ) :=
  raw.filter (fun x ↦ code x == tag x)

private def Sop (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.2, (48 - x.1) % 48)

private def Rop (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.2, (x.2 + 48 - x.1) % 48)

private def Tn (n : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1, (x.2 + n * x.1) % 48)

private def width (x : ℕ × ℕ) : ℕ :=
  ((List.range' 1 48).find? (fun n ↦ tag (Tn n x) == tag x)).getD 0

private def cong (x : ℕ × ℕ) : ℕ :=
  ((List.range' 1 48).find?
        (fun n ↦ n * x.1 ^ 2 % 48 == 0 && H.contains ((1 + n * x.1 * x.2) % 48))).getD
    0

private def ds : List ℕ :=
  [1, 2, 3, 4, 6, 8, 12, 16, 24, 48]

private def mult : List ℕ :=
  [4, 2, 4, 2, 2, 2, 2, 4, 2, 4]

private def pOrbit (x : ℕ × ℕ) : Bool :=
  decide ((H.map (fun u ↦ act u x)).Nodup) &&
    (H.map (fun u ↦ act u x)).any (fun y ↦ code y == tag x)

private theorem xx : raw.all pOrbit = true := by decide +kernel

private theorem orbitProof (x : ℕ × ℕ) (hx : x ∈ raw) :
    (H.map (fun u ↦ act u x)).Nodup ∧ ∃ y ∈ H.map (fun u ↦ act u x), code y = tag x := by
  have h := List.all_eq_true.mp xx x hx; unfold pOrbit at h;
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true a, ?_⟩; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp b;
  exact ⟨y, hy, eq_of_beq e⟩

private theorem stable : raw.all (fun x ↦ H.all (fun u ↦ tag (act u x) == tag x)) = true := by
  decide +kernel

private theorem sr :
    rep.all
        (fun x ↦
          decide
            (tag (Sop x) ≠ tag x ∧
              tag (Sop (Sop x)) = tag x ∧
                tag (Rop x) ≠ tag x ∧ tag (Rop (Rop (Rop x))) = tag x)) =
      true :=
  by decide +kernel

private def fast (x : ℕ × ℕ) :=
  48 / (x.1.gcd 48)

private theorem ws : rep.all (fun x ↦ width x == fast x && cong x == width x) = true := by
  decide +kernel

private theorem numW (x : ℕ × ℕ) (hx : x ∈ rep) : width x = fast x ∧ cong x = width x := by
  have h := List.all_eq_true.mp ws x hx; simpa only [Bool.and_eq_true_iff, beq_iff_eq] using h

private theorem histogram :
    ds.map (fun w ↦ rep.countP (fun x ↦ fast x == w)) = List.zipWith (· * ·) ds mult := by
  decide +kernel

private theorem countfun (l : List (ℕ × ℕ)) (f g : (ℕ × ℕ) → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, h a List.mem_cons_self,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]

private theorem summary :
    raw.length = 1536 ∧
      rep.length = 384 ∧
        (∀ x ∈ raw,
            (H.map (fun u ↦ act u x)).Nodup ∧ ∃ y ∈ H.map (fun u ↦ act u x), code y = tag x) ∧
          (∀ x ∈ raw, ∀ u ∈ H, tag (act u x) = tag x) ∧
            (∀ x ∈ rep,
                tag (Sop x) ≠ tag x ∧
                  tag (Sop (Sop x)) = tag x ∧
                    tag (Rop x) ≠ tag x ∧ tag (Rop (Rop (Rop x))) = tag x) ∧
              (∀ x ∈ rep, width x = 48 / (x.1.gcd 48) ∧ cong x = width x) ∧
                ds.map (fun w ↦ rep.countP (fun x ↦ width x == w)) =
                    List.zipWith (· * ·) ds mult ∧
                  mult.sum = 28 ∧ (List.zipWith (· * ·) ds mult).sum = 384 := by
  refine
    ⟨by decide +kernel, by decide +kernel, orbitProof, ?_, ?_, numW, ?_, by decide, by decide⟩
  · intro x hx u hu;
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp stable x hx) u hu)
  · intro x hx; exact of_decide_eq_true (List.all_eq_true.mp sr x hx)
  · have e (w : ℕ) : rep.countP (fun x ↦ width x == w) = rep.countP (fun x ↦ fast x == w) :=
      countfun _ _ _ fun x hx ↦ by rw [(numW x hx).1]
    simp_rw [e]; exact histogram

private theorem domainBounds {x : ℕ × ℕ} (hx : x ∈ raw) : x.1 < 48 ∧ x.2 < 48 := by
  obtain ⟨c, hc, d⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1;
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp d; exact ⟨List.mem_range.mp hc, List.mem_range.mp hf⟩

private theorem codinj {a b : ℕ × ℕ} (l : a.2 < 48) (r : b.2 < 48) (h : code a = code b) :
    a = b := by unfold code at h; apply Prod.ext <;> omega

private theorem scale (u v : ℕ) (x : ℕ × ℕ) : act v (act u x) = act (v * u % 48) x := by
  rcases x with ⟨a, b⟩; simp [act, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

private theorem equality (x y : ℕ × ℕ) (hx : x ∈ raw) (hy : y ∈ raw) :
    tag x = tag y ↔ ∃ u ∈ H, act u x = y := by
  constructor
  · intro z; obtain ⟨px, hpx, xv⟩ := (orbitProof x hx).2;
    obtain ⟨py, hpy, yv⟩ := (orbitProof y hy).2
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpy
    have pt :=
      codinj (Nat.mod_lt _ (by decide) : (act u x).2 < 48)
        (Nat.mod_lt _ (by decide) : (act v y).2 < 48) (xv.trans (z.trans yv.symm))
    have gp : ∀ u ∈ H, ∀ v ∈ H, v * u % 48 ∈ H ∧ v * v % 48 = 1 := by decide +kernel
    obtain ⟨mem, inv⟩ := gp u hu v hv; refine ⟨v * u % 48, mem, ?_⟩;
    have e := congrArg (act v) pt; rw [scale, scale, inv] at e; have b := domainBounds hy;
    simpa [act, Nat.mod_eq_of_lt b.1, Nat.mod_eq_of_lt b.2] using e
  · rintro ⟨u, hu, rfl⟩;
    exact (eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp stable x hx) u hu)).symm

private theorem translate (n : ℕ) (x : ℕ × ℕ) : Tn (n + 1) x = Tn 1 (Tn n x) := by
  simp [Tn, Nat.succ_mul, Nat.add_assoc, Nat.mod_add_mod]

/-- **Cusp-width splitting for the level-forty-eight diamond subgroup**

Let $H=\{1,17,31,47\}$ act by scaling primitive pairs $(c,d)$ modulo 48. The 1536
pairs give 384 classes. Right multiplication by
$S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$
gives 192 two-cycles of $S$ and 128 three-cycles of $ST$, without fixed points.
The width is the first $n>0$ with $(c,d+nc)$ in the original class. Equivalently
$nc^2=0$ and $1+ncd\in H$ modulo 48. For widths $1,2,3,4,6,8,12,16,24,48$, the
numbers of cycles are $4,2,4,2,2,2,2,4,2,4$, respectively. There are 28 cusps;
the widths with multiplicities sum to 384. With the coset-surface genus formula this
gives genus $1+384/12-28/2=19$.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=23),
§1.4, Algorithm 1.19 and Example 1.20, pp. 8–10. The level-48 profile is derived here. -/
public theorem cusp_width_splitting_for_the_level_forty_eight_diamond_subgroup :
    let H : List ℕ := [1, 17, 31, 47]
    let act (u : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (u * x.1 % 48, u * x.2 % 48)
    let code (x : ℕ × ℕ) : ℕ := 48 * x.1 + x.2
    let tag (x : ℕ × ℕ) : ℕ :=
      min (min (code x) (code (act 17 x))) (min (code (act 31 x)) (code (act 47 x)))
    let domain : List (ℕ × ℕ) :=
      (List.range 48).flatMap fun c ↦ (List.range 48).map (fun d ↦ (c, d))
    let raw : List (ℕ × ℕ) := domain.filter fun x ↦ (x.1.gcd x.2).gcd 48 == 1
    let rep : List (ℕ × ℕ) := raw.filter (fun x ↦ code x == tag x)
    let Sop (x : ℕ × ℕ) : ℕ × ℕ := (x.2, (48 - x.1) % 48)
    let Rop (x : ℕ × ℕ) : ℕ × ℕ := (x.2, (x.2 + 48 - x.1) % 48)
    let Tn (n : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1, (x.2 + n * x.1) % 48)
    let width (x : ℕ × ℕ) : ℕ :=
      ((List.range' 1 48).find? (fun n ↦ tag (Tn n x) == tag x)).getD 0
    let cong (x : ℕ × ℕ) : ℕ :=
      ((List.range' 1 48).find?
            (fun n ↦ n * x.1 ^ 2 % 48 == 0 && H.contains ((1 + n * x.1 * x.2) % 48))).getD
        0
    let ds : List ℕ := [1, 2, 3, 4, 6, 8, 12, 16, 24, 48]
    let mult : List ℕ := [4, 2, 4, 2, 2, 2, 2, 4, 2, 4]
    raw.length = 1536 ∧
      rep.length = 384 ∧
        (∀ x ∈ raw,
            (H.map (fun u ↦ act u x)).Nodup ∧ ∃ y ∈ H.map (fun u ↦ act u x), code y = tag x) ∧
          (∀ x ∈ raw, ∀ u ∈ H, tag (act u x) = tag x) ∧
            (∀ x ∈ rep,
                tag (Sop x) ≠ tag x ∧
                  tag (Sop (Sop x)) = tag x ∧
                    tag (Rop x) ≠ tag x ∧ tag (Rop (Rop (Rop x))) = tag x) ∧
              (∀ x ∈ rep, width x = 48 / (x.1.gcd 48) ∧ cong x = width x) ∧
                ds.map (fun w ↦ rep.countP (fun x ↦ width x == w)) =
                    List.zipWith (· * ·) ds mult ∧
                  mult.sum = 28 ∧
                    (List.zipWith (· * ·) ds mult).sum = 384 ∧
                      (∀ x ∈ raw, ∀ y ∈ raw, tag x = tag y ↔ ∃ u ∈ H, act u x = y) ∧
                        (∀ n x, Tn (n + 1) x = Tn 1 (Tn n x)) ∧
                          (∀ g : ℤ,
                            12 * g = 12 + (rep.length : ℤ) - 6 * (mult.sum : ℤ) → g = 19) := by
  intro H act code tag domain raw rep Sop Rop Tn width cong ds mult
  obtain ⟨a, b, c, d, e, f, g, h, j⟩ := summary;
  refine ⟨a, b, c, d, e, f, g, h, j, fun x hx y hy ↦ equality x y hx hy, translate, ?_⟩
  intro dim z; have r : (rep.length : ℤ) = 384 := by exact_mod_cast b
  have m : (mult.sum : ℤ) = 28 := by exact_mod_cast h
  rw [r, m] at z; omega

end MetaMathlibExt
