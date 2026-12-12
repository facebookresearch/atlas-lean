/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Two addition schedules for the scalar 26284

A register pair means: append the sum of those two earlier registers. Equal indices are
a doubling. Register zero holds the input point. The same program can be run on natural
numbers starting from one, so the certified coefficients transport to any point.
-/

namespace MathlibExt.NumberTheory

/-- Evaluate a list of register additions, appending one new register per instruction. -/
@[expose] public def windowRegisterRun {A : Type*} [Zero A] [Add A] :
    List (ℕ × ℕ) → List A → List A
  | [], xs => xs
  | (i,j)::ops, xs => windowRegisterRun ops (xs ++ [xs[i]?.getD 0 + xs[j]?.getD 0])

private lemma transport {A : Type*} [AddMonoid A] (P : A) (ops : List (ℕ × ℕ)) (xs : List ℕ) :
    windowRegisterRun ops (xs.map (· • P)) = (windowRegisterRun ops xs).map (· • P) := by
  induction ops generalizing xs with
  | nil => rfl
  | cons op rest ih =>
    rcases op with ⟨i,j⟩
    have get (k : ℕ) : (xs.map (· • P))[k]?.getD 0 = xs[k]?.getD 0 • P := by
      rw [List.getElem?_map]; cases xs[k]? <;> simp
    simp only [windowRegisterRun,get,← add_nsmul]
    simpa using ih (xs ++ [xs[i]?.getD 0 + xs[j]?.getD 0])

/-- **Two width-three schedules compute 26284 times a point in 19 and 21 group operations.**
The operation counts include precomputation. After it, the sliding schedule uses thirteen
doublings and three other additions; the fixed schedule uses twelve doublings and four others.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 4,
Example 4.10, p. 7, <https://math.mit.edu/classes/18.783/2019/LectureNotes4.pdf>.
The sliding schedule is $26284P=2^2(2^3(2^4(2^4\cdot3P+3P)+5P)+3P)$ and the fixed one is
$2^3(2^3(2^3(2^3\cdot6P+3P)+2P)+5P)+4P$; no optimality claim is made. -/
public theorem window_chains_for_26284_point_multiple {K : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (P : E.Point) :
    let slide : List (ℕ × ℕ) := [(0,0),(1,0),(2,1),(2,2),(4,4),(5,5),(6,6),(7,2),(8,8),
      (9,9),(10,10),(11,11),(12,3),(13,13),(14,14),(15,15),(16,2),(17,17),(18,18)]
    let fixed : List (ℕ × ℕ) := [(0,0),(1,0),(2,0),(3,0),(4,0),(5,5),(6,6),(7,7),(8,2),
      (9,9),(10,10),(11,11),(12,1),(13,13),(14,14),(15,15),(16,4),(17,17),(18,18),(19,19),(20,3)]
    let dbl (op : ℕ × ℕ) := decide (op.1 = op.2)
    slide.length = 19 ∧ fixed.length = 21 ∧
      (slide.drop 3).countP dbl = 13 ∧ (fixed.drop 5).countP dbl = 12 ∧
      (windowRegisterRun (slide.take 3) [1] : List ℕ) = [1,2,3,5] ∧
      (windowRegisterRun (fixed.take 5) [1] : List ℕ) = [1,2,3,4,5,6] ∧
      (∀ i : Fin slide.length, (slide[i]).1 ≤ i ∧ (slide[i]).2 ≤ i) ∧
      (∀ i : Fin fixed.length, (fixed[i]).1 ≤ i ∧ (fixed[i]).2 ≤ i) ∧
      (windowRegisterRun slide [P])[19]? = some (26284 • P) ∧
      (windowRegisterRun fixed [P])[21]? = some (26284 • P) := by
  intro slide fixed dbl
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  all_goals rw [show [P] = ([1] : List ℕ).map (· • P) by simp,transport,List.getElem?_map]
  · rw [show (windowRegisterRun slide [1] : List ℕ)[19]? = some 26284 by decide]; rfl
  · rw [show (windowRegisterRun fixed [1] : List ℕ)[21]? = some 26284 by decide]; rfl

end MathlibExt.NumberTheory
