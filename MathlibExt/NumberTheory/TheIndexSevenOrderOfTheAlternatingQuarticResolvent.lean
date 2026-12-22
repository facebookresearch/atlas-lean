/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic

/-!
# The cubic order of the alternating quartic resolvent
-/

namespace QuarticResolventOrder
open Polynomial Algebra AdjoinRoot

private noncomputable abbrev g : ℤ[X] :=
  X ^ 3 - 2 * X ^ 2 - 5 * X - 1

private abbrev A :=
  AdjoinRoot g

private noncomputable abbrev t : A :=
  root g

private noncomputable abbrev r : A :=
  t ^ 2 - t - 3

private noncomputable abbrev O :=
  Algebra.adjoin ℤ ({ r } : Set A)

private lemma rel : t ^ 3 - 2 * t ^ 2 - 5 * t - 1 = 0 := by
  have e := AdjoinRoot.eval₂_root g
  simpa [g, eval₂_sub, eval₂_mul, eval₂_pow] using e

private lemma sq : r ^ 2 = 9 + 7 * t := by dsimp [r]; linear_combination t * rel

private lemma cube : r ^ 3 - 3 * r ^ 2 - 16 * r - 1 = 0 := by
  rw [pow_succ r 2, sq]
  dsimp [r]; linear_combination 7 * rel

private lemma span (x : A) : ∃ a b c : ℤ, x = a + b * t + c * t ^ 2 := by
  let pb := powerBasis' (show g.Monic by unfold g; monicity!)
  have dim : pb.dim = 3 := by rw [powerBasis'_dim]; unfold g; compute_degree!
  let B := pb.basis.reindex (finCongr dim)
  have bv (i : Fin 3) : B i = t ^ i.val := by simp [B, pb]
  refine ⟨B.repr x 0, B.repr x 1, B.repr x 2, ?_⟩; have e := B.sum_repr x
  rw [Fin.sum_univ_three] at e; simpa [bv, zsmul_eq_mul] using e.symm

private noncomputable def ev (n : ZMod 7) (h : n ^ 3 - 2 * n ^ 2 - 5 * n - 1 = 0) :
    A →+* ZMod 7 :=
  lift (Int.castRingHom _) n (by simpa [g, eval₂_sub, eval₂_mul, eval₂_pow] using h)

private noncomputable abbrev f :=
  ev 3 (by decide)

private noncomputable abbrev j :=
  ev 5 (by decide)

private lemma et (n : ZMod 7) (h : n ^ 3 - 2 * n ^ 2 - 5 * n - 1 = 0) : ev n h t = n :=
  lift_root _

private lemma eqev (x : A) (h : x ∈ O) : f x = j x := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = r := hx; simp only [r, map_sub, map_pow, map_ofNat, et]
    decide
  | algebraMap n => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

private lemma glue (a b c : ℤ) :
    f (a + b * t + c * t ^ 2) = j (a + b * t + c * t ^ 2) ↔ 7 ∣ b + c := by
  simp only [map_add, map_mul, map_intCast, map_pow, et]
  have dvd := ZMod.intCast_zmod_eq_zero_iff_dvd (b + c) 7
  norm_num only [Nat.cast_ofNat, Int.cast_add] at dvd; rw [← dvd]
  generalize (a : ZMod 7) = x; generalize (b : ZMod 7) = y; generalize (c : ZMod 7) = z
  exact
    (by decide :
        ∀ x y z : ZMod 7, x + y * 3 + z * 3 ^ 2 = x + y * 5 + z * 5 ^ 2 ↔ y + z = 0)
      x y z

private lemma coeff (a b c : ℤ) : (a + b * t + c * t ^ 2) ∈ O ↔ 7 ∣ b + c := by
  refine ⟨fun h => (glue ..).mp (eqev _ h), ?_⟩; rintro ⟨k, e⟩
  have rr : r ∈ O := Algebra.subset_adjoin rfl
  have sub := O.sub_mem (O.pow_mem rr 2) (O.intCast_mem 9)
  have u : (7 : A) * t ∈ O := by convert sub using 1; rw [sq]; ring
  have z :=
    O.add_mem (O.add_mem (O.intCast_mem (a + 3 * c)) (O.mul_mem (O.intCast_mem c) rr))
      (O.mul_mem (O.intCast_mem k) u)
  convert z using 1; push_cast; dsimp [r]; have d := congrArg (fun n : ℤ => (n : A)) e
  push_cast at d; linear_combination t * d

private lemma iffmem (x : A) : x ∈ O ↔ f x = j x := by
  obtain ⟨a, b, c, rfl⟩ := span x
  exact (coeff ..).trans (glue ..).symm

private noncomputable abbrev pair :=
  (f.prod j).toAddMonoidHom

private noncomputable abbrev delta :=
  f.toAddMonoidHom - j.toAddMonoidHom

private lemma onto : Function.Surjective pair := by
  rintro ⟨x, y⟩; let c : ZMod 7 := 4 * (y - x); let b : ZMod 7 := x - 3 * c
  refine ⟨(b.val : A) + (c.val : A) * t, ?_⟩; apply Prod.ext
  · change f (_ + _ * _) = x
    simp only [map_add, map_mul, map_natCast, et, ZMod.natCast_zmod_val]; dsimp [b]; ring
  · change j (_ + _ * _) = y
    simp only [map_add, map_mul, map_natCast, et, ZMod.natCast_zmod_val]; dsimp [b, c]
    exact (by decide : ∀ x y : ZMod 7, x - 3 * (4 * (y - x)) + 4 * (y - x) * 5 = y) x y

private lemma idx {G H : Type*} [AddGroup G] [AddGroup H] (h : G →+ H)
    (s : Function.Surjective h) : h.ker.index = Nat.card H := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr s]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

private lemma indexO : O.toSubring.toAddSubgroup.index = 7 := by
  have e : O.toSubring.toAddSubgroup = delta.ker := by
    ext x
    change x ∈ O ↔ f x - j x = 0; rw [iffmem, sub_eq_zero]
  have s : Function.Surjective delta := by
    intro x; obtain ⟨y, hy⟩ := onto (x, 0)
    have a := congrArg Prod.fst hy; have b := congrArg Prod.snd hy; change f y = x at a
    change j y = 0 at b; exact ⟨y, by change f y - j y = x; rw [a, b, sub_zero]⟩
  rw [e, idx _ s, Nat.card_zmod]

private lemma cond (x : A) : (∀ y : A, x * y ∈ O) ↔ pair x = 0 := by
  constructor
  · intro h; have a := eqev _ (h 1); have b := eqev _ (h t); simp only [mul_one] at a
    simp only [map_mul, et, a] at b
    have z : j x = 0 := (by decide : ∀ v : ZMod 7, v * 3 = v * 5 → v = 0) _ b
    exact Prod.ext (a.trans z) z
  · intro h y; apply (iffmem _).mpr; have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h; change f x = 0 at a; change j x = 0 at b
    rw [map_mul, map_mul, a, b, zero_mul, zero_mul]

private lemma pairing {R : Type*} [CommRing R] (a b c d : R) (h1 : a + b + c + d = 0)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 3)
    (h3 : a * b * c + a * b * d + a * c * d + b * c * d = -7) (h4 : a * b * c * d = 4)
    (y : R) :
    (y - (a * b + c * d)) * (y - (a * c + b * d)) * (y - (a * d + b * c)) =
      y ^ 3 - 3 * y ^ 2 - 16 * y - 1 := by
  let S := a + b + c + d; let T := a * b + a * c + a * d + b * c + b * d + c * d
  let U := a * b * c + a * b * d + a * c * d + b * c * d; let V := a * b * c * d
  calc
    _ = y ^ 3 - T * y ^ 2 + (S * U - 4 * V) * y - (U ^ 2 + S ^ 2 * V - 4 * T * V) := by
      dsimp [S, T, U, V]; ring
    _ = _ := by dsimp only [S, T, U, V]; rw [h1, h2, h3, h4]; ring

/-- **An index-seven cubic resolvent order.**
Pairing the roots of $X^4+3X^2+7X+4$ gives the resolvent
$H(Y)=Y^3-3Y^2-16Y-1$. Set $A=\mathbb Z[t]/(t^3-2t^2-5t-1)$ and
$r=t^2-t-3$. Then $H(r)=0$ and $r^2=9+7t$. The order $\mathbb Z[r]$
consists precisely of the elements $a+bt+ct^2$ with $b+c=0\pmod7$.
Its additive index in $A$ is seven. Modulo seven the ambient cubic has
roots $1,3,5$. Membership in the order means the evaluations at $3$ and
$5$ agree. Membership in its conductor means both evaluations vanish.
The conductor has additive index $49$ in $A$. The two cubic discriminants
are $19^2$ for the ambient polynomial and $(7\cdot19)^2$ for the resolvent.

Source: P. Stevenhagen and H. W. Lenstra, Jr., [Chebotarëv and his density theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/art.pdf#page=7),
pp. 31–32. The quartic comes from the authors’ factorization example. The
resolvent order, conductor and indices are deduced from its coefficients. -/
public theorem the_index_seven_order_of_the_alternating_quartic_resolvent :
    (∀ (a b c d y : ℂ),
        a + b + c + d = 0 →
          a * b + a * c + a * d + b * c + b * d + c * d = 3 →
            a * b * c + a * b * d + a * c * d + b * c * d = -7 →
              a * b * c * d = 4 →
                (y - (a * b + c * d)) * (y - (a * c + b * d)) * (y - (a * d + b * c)) =
                  y ^ 3 - 3 * y ^ 2 - 16 * y - 1) ∧
      (⟨1, -2, -5, -1⟩ : Cubic ℤ).discr = 19 ^ 2 ∧
        (⟨1, -3, -16, -1⟩ : Cubic ℤ).discr = (7 * 19) ^ 2 ∧
          (∀ n : ZMod 7, n ^ 3 - 2 * n ^ 2 - 5 * n - 1 = 0 ↔ n = 1 ∨ n = 3 ∨ n = 5) ∧
            (let P : ℤ[X] := X ^ 3 - 2 * X ^ 2 - 5 * X - 1
            let t := AdjoinRoot.root P
            let r := t ^ 2 - t - 3
            let O := Algebra.adjoin ℤ ({ r } : Set (AdjoinRoot P))
            r ^ 2 = 9 + 7 * t ∧
              r ^ 3 - 3 * r ^ 2 - 16 * r - 1 = 0 ∧
                O.toSubring.toAddSubgroup.index = 7 ∧
                  (∀ a b c : ℤ, a + b * t + c * t ^ 2 ∈ O ↔ 7 ∣ b + c) ∧
                    ∃ f j : AdjoinRoot P →+* ZMod 7,
                      f t = 3 ∧
                        j t = 5 ∧
                          (∀ x, x ∈ O ↔ f x = j x) ∧
                            (∀ x, (∀ y, x * y ∈ O) ↔ (f x, j x) = (0, 0)) ∧
                              (f.prod j).toAddMonoidHom.ker.index = 49) := by
  refine
    ⟨fun a b c d y h i j k => pairing a b c d h i j k y, by decide, by decide, by decide,
      ?_⟩
  intro _ _ _ _; refine ⟨sq, cube, indexO, coeff, f, j, et .., et .., iffmem, cond, ?_⟩
  rw [idx _ onto, Nat.card_prod, Nat.card_zmod]


end QuarticResolventOrder
