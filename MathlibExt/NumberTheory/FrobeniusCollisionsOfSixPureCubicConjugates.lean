/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StanfordResolvent
open Polynomial
public noncomputable def sextic {R : Type*} [CommRing R] (m : R) : R[X] :=
  X^6 - C (2*(2-3*m-3*m^2+2*m^3))*X^3 + C (4*(1-m+m^2)^3)
public def ordered {R : Type*} [CommRing R] (r w m y : R) :=
  (y-r-m*(r*w))*(y-r-m*(r*w^2))*(y-r*w-m*r)*(y-r*w-m*(r*w^2))*
    (y-r*w^2-m*r)*(y-r*w^2-m*(r*w))
private lemma expansion {R : Type*} [CommRing R] (r w m y : R) (hr : r ^ 3 = 2)
    (hw : w ^ 2 + w + 1 = 0) : ordered r w m y = y ^ 6 - 2 *
      (2 - 3 * m - 3 * m ^ 2 + 2 * m ^ 3) * y ^ 3 + 4 * (1 - m + m ^ 2) ^ 3 := by
  unfold ordered
  linear_combination (-2*y^3*m^3*w^5 - 4*y^3*m^3*w^4 - 8*y^3*m^3*w^3 - 4*y^3*m^3*w^2 - 2*y^3*m^3*w -
      2*y^3*m^2*w^6 - 7*y^3*m^2*w^5 - 14*y^3*m^2*w^4 - 14*y^3*m^2*w^3 - 14*y^3*m^2*w^2 -
      7*y^3*m^2*w - 2*y^3*m^2 - 2*y^3*m*w^6 - 7*y^3*m*w^5 - 14*y^3*m*w^4 - 14*y^3*m*w^3 -
      14*y^3*m*w^2 - 7*y^3*m*w - 2*y^3*m - 2*y^3*w^5 - 4*y^3*w^4 - 8*y^3*w^3 - 4*y^3*w^2 -
      2*y^3*w + y^2*m^4*r*w^6 + 4*y^2*m^4*r*w^5 + 5*y^2*m^4*r*w^4 + 4*y^2*m^4*r*w^3 +
      y^2*m^4*r*w^2 + 3*y^2*m^3*r*w^7 + 7*y^2*m^3*r*w^6 + 13*y^2*m^3*r*w^5 +
      14*y^2*m^3*r*w^4 + 13*y^2*m^3*r*w^3 + 7*y^2*m^3*r*w^2 + 3*y^2*m^3*r*w +
      y^2*m^2*r*w^8 + 4*y^2*m^2*r*w^7 + 13*y^2*m^2*r*w^6 + 16*y^2*m^2*r*w^5 +
      22*y^2*m^2*r*w^4 + 16*y^2*m^2*r*w^3 + 13*y^2*m^2*r*w^2 + 4*y^2*m^2*r*w + y^2*m^2*r +
      3*y^2*m*r*w^7 + 7*y^2*m*r*w^6 + 13*y^2*m*r*w^5 + 14*y^2*m*r*w^4 + 13*y^2*m*r*w^3 +
      7*y^2*m*r*w^2 + 3*y^2*m*r*w + y^2*r*w^6 + 4*y^2*r*w^5 + 5*y^2*r*w^4 + 4*y^2*r*w^3 +
      y^2*r*w^2 - 2*y*m^5*r^2*w^6 - 2*y*m^5*r^2*w^5 - 2*y*m^5*r^2*w^4 - y*m^4*r^2*w^8 -
      5*y*m^4*r^2*w^7 - 5*y*m^4*r^2*w^6 - 8*y*m^4*r^2*w^5 - 5*y*m^4*r^2*w^4 -
      5*y*m^4*r^2*w^3 - y*m^4*r^2*w^2 - y*m^3*r^2*w^9 - 4*y*m^3*r^2*w^8 - 7*y*m^3*r^2*w^7
      - 12*y*m^3*r^2*w^6 - 12*y*m^3*r^2*w^5 - 12*y*m^3*r^2*w^4 - 7*y*m^3*r^2*w^3 -
      4*y*m^3*r^2*w^2 - y*m^3*r^2*w - y*m^2*r^2*w^9 - 4*y*m^2*r^2*w^8 - 7*y*m^2*r^2*w^7 -
      12*y*m^2*r^2*w^6 - 12*y*m^2*r^2*w^5 - 12*y*m^2*r^2*w^4 - 7*y*m^2*r^2*w^3 -
      4*y*m^2*r^2*w^2 - y*m^2*r^2*w - y*m*r^2*w^8 - 5*y*m*r^2*w^7 - 5*y*m*r^2*w^6 -
      8*y*m*r^2*w^5 - 5*y*m*r^2*w^4 - 5*y*m*r^2*w^3 - y*m*r^2*w^2 - 2*y*r^2*w^6 -
      2*y*r^2*w^5 - 2*y*r^2*w^4 + m^6*r^3*w^6 + 2*m^6*w^6 + m^5*r^3*w^8 + 2*m^5*r^3*w^7 +
      2*m^5*r^3*w^5 + m^5*r^3*w^4 + 2*m^5*w^8 + 4*m^5*w^7 + 4*m^5*w^5 + 2*m^5*w^4 +
      2*m^4*r^3*w^9 + m^4*r^3*w^8 + 2*m^4*r^3*w^7 + 5*m^4*r^3*w^6 + 2*m^4*r^3*w^5 +
      m^4*r^3*w^4 + 2*m^4*r^3*w^3 + 4*m^4*w^9 + 2*m^4*w^8 + 4*m^4*w^7 + 10*m^4*w^6 +
      4*m^4*w^5 + 2*m^4*w^4 + 4*m^4*w^3 + m^3*r^3*w^10 + 4*m^3*r^3*w^8 + 4*m^3*r^3*w^7 +
      2*m^3*r^3*w^6 + 4*m^3*r^3*w^5 + 4*m^3*r^3*w^4 + m^3*r^3*w^2 + 2*m^3*w^10 + 8*m^3*w^8
      + 8*m^3*w^7 + 4*m^3*w^6 + 8*m^3*w^5 + 8*m^3*w^4 + 2*m^3*w^2 + 2*m^2*r^3*w^9 +
      m^2*r^3*w^8 + 2*m^2*r^3*w^7 + 5*m^2*r^3*w^6 + 2*m^2*r^3*w^5 + m^2*r^3*w^4 +
      2*m^2*r^3*w^3 + 4*m^2*w^9 + 2*m^2*w^8 + 4*m^2*w^7 + 10*m^2*w^6 + 4*m^2*w^5 +
      2*m^2*w^4 + 4*m^2*w^3 + m*r^3*w^8 + 2*m*r^3*w^7 + 2*m*r^3*w^5 + m*r^3*w^4 + 2*m*w^8
      + 4*m*w^7 + 4*m*w^5 + 2*m*w^4 + r^3*w^6 + 2*w^6)*hr +
    (-2*y^5*m*r - 2*y^5*r + y^4*m^2*r^2*w^2 + 3*y^4*m^2*r^2*w + y^4*m^2*r^2 +
      4*y^4*m*r^2*w^2 + 2*y^4*m*r^2*w + 4*y^4*m*r^2 + y^4*r^2*w^2 + 3*y^4*r^2*w + y^4*r^2
      - 4*y^3*m^3*w^3 - 4*y^3*m^3*w^2 - 8*y^3*m^3*w + 4*y^3*m^3 - 4*y^3*m^2*w^4 -
      10*y^3*m^2*w^3 - 14*y^3*m^2*w^2 - 4*y^3*m^2*w - 10*y^3*m^2 - 4*y^3*m*w^4 -
      10*y^3*m*w^3 - 14*y^3*m*w^2 - 4*y^3*m*w - 10*y^3*m - 4*y^3*w^3 - 4*y^3*w^2 - 8*y^3*w
      + 4*y^3 + 2*y^2*m^4*r*w^4 + 6*y^2*m^4*r*w^3 + 2*y^2*m^4*r*w^2 + 6*y^2*m^3*r*w^5 +
      8*y^2*m^3*r*w^4 + 12*y^2*m^3*r*w^3 + 8*y^2*m^3*r*w^2 + 6*y^2*m^3*r*w +
      2*y^2*m^2*r*w^6 + 6*y^2*m^2*r*w^5 + 18*y^2*m^2*r*w^4 + 8*y^2*m^2*r*w^3 +
      18*y^2*m^2*r*w^2 + 6*y^2*m^2*r*w + 2*y^2*m^2*r + 6*y^2*m*r*w^5 + 8*y^2*m*r*w^4 +
      12*y^2*m*r*w^3 + 8*y^2*m*r*w^2 + 6*y^2*m*r*w + 2*y^2*r*w^4 + 6*y^2*r*w^3 +
      2*y^2*r*w^2 - 4*y*m^5*r^2*w^4 - 2*y*m^4*r^2*w^6 - 8*y*m^4*r^2*w^5 - 8*y*m^4*r^2*w^3
      - 2*y*m^4*r^2*w^2 - 2*y*m^3*r^2*w^7 - 6*y*m^3*r^2*w^6 - 6*y*m^3*r^2*w^5 -
      12*y*m^3*r^2*w^4 - 6*y*m^3*r^2*w^3 - 6*y*m^3*r^2*w^2 - 2*y*m^3*r^2*w -
      2*y*m^2*r^2*w^7 - 6*y*m^2*r^2*w^6 - 6*y*m^2*r^2*w^5 - 12*y*m^2*r^2*w^4 -
      6*y*m^2*r^2*w^3 - 6*y*m^2*r^2*w^2 - 2*y*m^2*r^2*w - 2*y*m*r^2*w^6 - 8*y*m*r^2*w^5 -
      8*y*m*r^2*w^3 - 2*y*m*r^2*w^2 - 4*y*r^2*w^4 + 4*m^6*w^4 - 4*m^6*w^3 + 4*m^6*w -
      4*m^6 + 4*m^5*w^6 + 4*m^5*w^5 - 8*m^5*w^4 + 12*m^5*w^3 - 12*m^5*w + 12*m^5 +
      8*m^4*w^7 - 4*m^4*w^6 + 4*m^4*w^5 + 20*m^4*w^4 - 16*m^4*w^3 + 24*m^4*w - 24*m^4 +
      4*m^3*w^8 - 4*m^3*w^7 + 16*m^3*w^6 + 4*m^3*w^5 - 12*m^3*w^4 + 24*m^3*w^3 + 4*m^3*w^2
      - 28*m^3*w + 28*m^3 + 8*m^2*w^7 - 4*m^2*w^6 + 4*m^2*w^5 + 20*m^2*w^4 - 16*m^2*w^3 +
      24*m^2*w - 24*m^2 + 4*m*w^6 + 4*m*w^5 - 8*m*w^4 + 12*m*w^3 - 12*m*w + 12*m + 4*w^4 -
      4*w^3 + 4*w - 4)*hw
public inductive Factor (R : Type*) where
  | linear (a : R)
  | quadratic (a b : R)
  | cubic (a b c : R)
  deriving DecidableEq
private def lengthDeg {R : Type*} : Factor R → ℕ
  | .linear _ => 1
  | .quadratic _ _ => 2
  | .cubic _ _ _ => 3
private def coeffs {R : Type*} [One R] : Factor R → List R
  | .linear a => [a,1]
  | .quadratic a b => [a,b,1]
  | .cubic a b c => [a,b,c,1]
private noncomputable def horner {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a::l => C a + X*horner l
private def evalL {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | a::l => a+x*evalL x l
private lemma evaluate {R : Type*} [CommRing R] (x : R) (l : List R) :
    (horner l).eval x = evalL x l := by induction l <;> simp [horner,evalL, *]
public noncomputable def poly {R : Type*} [CommRing R] (f : Factor R) := horner (coeffs f)
private lemma degMonic {R : Type*} [Field R] (f : Factor R) :
    (poly f).Monic ∧ (poly f).natDegree = lengthDeg f := by
  have step (a : R) (q : R[X]) (hq : q.Monic) :
      (C a + X*q).Monic ∧ (C a + X*q).natDegree = q.natDegree+1 := by
    have nz := hq.ne_zero
    have deg : (X*q).natDegree = q.natDegree+1 := by
      rw [natDegree_mul X_ne_zero nz,natDegree_X]; omega
    have gt : (C a).degree < (X*q).degree := degree_lt_degree (by simp [deg])
    exact ⟨(monic_X.mul hq).add_of_right gt,by simpa using deg⟩
  have ac (l : List R) : (horner (l ++ [1])).Monic ∧ (horner (l ++ [1])).natDegree = l.length := by
    induction l with
    | nil => simp [horner]
    | cons a l ih =>
      obtain ⟨m,d⟩ := step a _ ih.1
      exact ⟨m,d.trans (by rw [ih.2]; rfl)⟩
  cases f with
  | linear a => exact ac [a]
  | quadratic a b => exact ac [a,b]
  | cubic a b c => exact ac [a,b,c]
private def good {p : ℕ} [Fact p.Prime] (f : Factor (ZMod p)) :=
  lengthDeg f = 1 ∨ ∀ x : ZMod p, evalL x (coeffs f) ≠ 0
private instance decGood {p : ℕ} [Fact p.Prime] (f : Factor (ZMod p)) : Decidable (good f) := by
  unfold good; infer_instance
private lemma irred {p : ℕ} [Fact p.Prime] (f : Factor (ZMod p)) (h : good f) :
    Irreducible (poly f) := by
  obtain ⟨mon,deg⟩ := degMonic f
  rcases h with h|h
  · apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree mon.ne_zero,deg,h]; rfl
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,deg]; cases f <;> norm_num [lengthDeg]
    · intro x; simpa [Polynomial.IsRoot,poly,evaluate] using h x
private def addL {R : Type*} [Add R] : List R → List R → List R
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::m => (a+b)::addL l m
private lemma addPoly {R : Type*} [CommRing R] (l m : List R) :
    horner (addL l m) = horner l + horner m := by
  induction l generalizing m with
  | nil => simp [addL,horner]
  | cons a l ih => cases m <;> simp [addL,horner,ih]; ring
private lemma scalePoly {R : Type*} [CommRing R] (a : R) (l : List R) :
    horner (l.map (a*·)) = C a * horner l := by induction l <;> simp [horner, *]; ring
private def mulL {R : Type*} [Semiring R] : List R → List R → List R
  | [],_ => []
  | a::l,m => addL (m.map (a*·)) (0::mulL l m)
private lemma mulPoly {R : Type*} [CommRing R] (l m : List R) :
    horner (mulL l m) = horner l * horner m := by
      induction l <;> simp [mulL,addPoly,scalePoly,horner, *]; ring
private def times {R : Type*} [Semiring R] (l : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => mulL (times l n) l
private lemma powerPoly {R : Type*} [CommRing R] (l : List R) (n : ℕ) :
    horner (times l n) = horner l ^ n := by induction n <;> simp [times,horner,pow_succ,mulPoly, *]
private def expand {R : Type*} [Semiring R] : List (Factor R × ℕ) → List R
  | [] => [1]
  | (f,n)::l => mulL (times (coeffs f) n) (expand l)
private lemma prodPoly {R : Type*} [CommRing R] (l : List (Factor R × ℕ)) : horner (expand l) =
    (l.map (fun f => (poly f.1)^f.2)).prod := by
  induction l with
  | nil => simp [expand,horner]
  | cons a l ih => rcases a with ⟨f,n⟩; simp [expand,mulPoly,powerPoly,ih,poly]
private def target {R : Type*} [CommRing R] (m : R) :=
  [4*(1-m+m^2)^3,0,0,-2*(2-3*m-3*m^2+2*m^3),0,0,1]
private lemma targetPoly {R : Type*} [CommRing R] (m : R) : horner (target m) = sextic m := by
  simp [target,sextic,horner]; ring
private def check {p : ℕ} [Fact p.Prime] (m : ZMod p) (l : List (Factor (ZMod p) × ℕ))
    (pat : List (ℕ × ℕ)) := expand l = target m ∧ (∀ x ∈ l, good x.1) ∧
  l.Pairwise (fun a b => ∃ t : ZMod p, evalL t (coeffs a.1) ≠ evalL t (coeffs b.1)) ∧
  l.map (fun f => (lengthDeg f.1,f.2)) = pat
private instance decCheck {p : ℕ} [Fact p.Prime] (m : ZMod p) (l : List (Factor (ZMod p) × ℕ))
    (pat : List (ℕ × ℕ)) : Decidable (check m l pat) := by unfold check; infer_instance
public def realizes {p : ℕ} [Fact p.Prime] (m : ZMod p) (pat : List (ℕ × ℕ)) :=
  ∃ l : List ((ZMod p)[X] × ℕ), (l.map fun f => f.1 ^ f.2).prod = sextic m ∧
    (∀ f ∈ l, f.1.Monic ∧ Irreducible f.1 ∧
      ∀ d : ℕ, (f.1 ∣ X^(p^d)-X ↔ f.1.natDegree ∣ d)) ∧
    l.Pairwise (fun f g => f.1 ≠ g.1) ∧ l.map (fun f => (f.1.natDegree,f.2)) = pat
private lemma realize {p : ℕ} [Fact p.Prime] (m : ZMod p) (l : List (Factor (ZMod p) × ℕ))
    (pat : List (ℕ × ℕ)) (h : check m l pat) : realizes m pat := by
  obtain ⟨prod,irr,ne,shape⟩ := h
  refine ⟨l.map (fun f => (poly f.1,f.2)),?_,?_,?_,?_⟩
  · simp only [List.map_map,Function.comp_def]; rw [←prodPoly,prod,targetPoly]
  · intro f hf; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have ir := irred g.1 (irr g hg)
    refine ⟨(degMonic g.1).1,ir,fun d => ?_⟩
    simpa [Nat.card_eq_fintype_card,ZMod.card] using
      (ir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).symm
  · apply List.pairwise_map.mpr; apply ne.imp; intro a b h e; obtain ⟨x,hx⟩ := h
    exact hx (by simpa [poly,evaluate] using congrArg (Polynomial.eval x) e)
  · simpa [List.map_map,Function.comp_def,(degMonic _).2] using shape
public instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private def pieces5 : ZMod 5 → List (Factor (ZMod 5) × ℕ) :=
  ![[(.linear 2, 2), (.quadratic 4 3, 2)],
    [(.linear 3, 2), (.quadratic 4 2, 2)],
    [(.quadratic 2 0, 1), (.quadratic 2 1, 1), (.quadratic 2 4, 1)],
    [(.quadratic 3 0, 1), (.quadratic 3 2, 1), (.quadratic 3 3, 1)],
    [(.quadratic 2 0, 1), (.quadratic 2 1, 1), (.quadratic 2 4, 1)]]
public instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private def pieces7 : ZMod 7 → List (Factor (ZMod 7) × ℕ) :=
  ![[(.cubic 5 0 0, 2)],
    [(.cubic 2 0 0, 2)],
    [(.cubic 2 0 0, 1), (.cubic 5 0 0, 1)],
    [(.linear 0, 3), (.cubic 2 0 0, 1)],
    [(.cubic 2 0 0, 1), (.cubic 5 0 0, 1)],
    [(.linear 0, 3), (.cubic 5 0 0, 1)],
    [(.cubic 2 0 0, 1), (.cubic 5 0 0, 1)]]
public instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private def pieces31 : ZMod 31 → List (Factor (ZMod 31) × ℕ) :=
  ![[(.linear 11, 2), (.linear 24, 2), (.linear 27, 2)],
    [(.linear 4, 2), (.linear 7, 2), (.linear 20, 2)],
    [(.linear 3, 1), (.linear 13, 1), (.linear 15, 1), (.linear 16, 1), (.linear 18, 1),
      (.linear 28, 1)],
    [(.linear 6, 1), (.linear 12, 1), (.linear 21, 1), (.linear 26, 1), (.linear 29, 1),
      (.linear 30, 1)],
    [(.linear 6, 1), (.linear 8, 1), (.linear 9, 1), (.linear 14, 1), (.linear 26, 1),
      (.linear 30, 1)],
    [(.linear 4, 1), (.linear 7, 1), (.linear 17, 1), (.linear 20, 1), (.linear 22, 1),
      (.linear 23, 1)],
    [(.linear 16, 1), (.linear 18, 1), (.linear 28, 1), (.linear 0, 3)],
    [(.linear 8, 1), (.linear 9, 1), (.linear 11, 1), (.linear 14, 1), (.linear 24, 1),
      (.linear 27, 1)],
    [(.linear 2, 1), (.linear 10, 1), (.linear 17, 1), (.linear 19, 1), (.linear 22, 1),
      (.linear 23, 1)],
    [(.linear 2, 1), (.linear 6, 1), (.linear 10, 1), (.linear 19, 1), (.linear 26, 1),
      (.linear 30, 1)],
    [(.linear 2, 1), (.linear 3, 1), (.linear 10, 1), (.linear 13, 1), (.linear 15, 1),
      (.linear 19, 1)],
    [(.linear 11, 1), (.linear 12, 1), (.linear 21, 1), (.linear 24, 1), (.linear 27, 1),
      (.linear 29, 1)],
    [(.linear 1, 1), (.linear 4, 1), (.linear 5, 1), (.linear 7, 1), (.linear 20, 1),
      (.linear 25, 1)],
    [(.linear 3, 1), (.linear 12, 1), (.linear 13, 1), (.linear 15, 1), (.linear 21, 1),
      (.linear 29, 1)],
    [(.linear 6, 1), (.linear 17, 1), (.linear 22, 1), (.linear 23, 1), (.linear 26, 1),
      (.linear 30, 1)],
    [(.linear 3, 1), (.linear 6, 1), (.linear 13, 1), (.linear 15, 1), (.linear 26, 1),
      (.linear 30, 1)],
    [(.linear 8, 1), (.linear 9, 1), (.linear 14, 1), (.linear 17, 1), (.linear 22, 1),
      (.linear 23, 1)],
    [(.linear 1, 1), (.linear 5, 1), (.linear 16, 1), (.linear 18, 1), (.linear 25, 1),
      (.linear 28, 1)],
    [(.linear 1, 1), (.linear 5, 1), (.linear 8, 1), (.linear 9, 1), (.linear 14, 1),
      (.linear 25, 1)],
    [(.linear 2, 1), (.linear 10, 1), (.linear 16, 1), (.linear 18, 1), (.linear 19, 1),
      (.linear 28, 1)],
    [(.linear 6, 1), (.linear 11, 1), (.linear 24, 1), (.linear 26, 1), (.linear 27, 1),
      (.linear 30, 1)],
    [(.linear 2, 1), (.linear 4, 1), (.linear 7, 1), (.linear 10, 1), (.linear 19, 1),
      (.linear 20, 1)],
    [(.linear 12, 1), (.linear 16, 1), (.linear 18, 1), (.linear 21, 1), (.linear 28, 1),
      (.linear 29, 1)],
    [(.linear 1, 1), (.linear 5, 1), (.linear 12, 1), (.linear 21, 1), (.linear 25, 1),
      (.linear 29, 1)],
    [(.linear 8, 1), (.linear 9, 1), (.linear 12, 1), (.linear 14, 1), (.linear 21, 1),
      (.linear 29, 1)],
    [(.linear 4, 1), (.linear 7, 1), (.linear 17, 1), (.linear 20, 1), (.linear 22, 1),
      (.linear 23, 1)],
    [(.linear 3, 1), (.linear 13, 1), (.linear 15, 1), (.linear 0, 3)],
    [(.linear 8, 1), (.linear 9, 1), (.linear 11, 1), (.linear 14, 1), (.linear 24, 1),
      (.linear 27, 1)],
    [(.linear 1, 1), (.linear 5, 1), (.linear 17, 1), (.linear 22, 1), (.linear 23, 1),
      (.linear 25, 1)],
    [(.linear 1, 1), (.linear 2, 1), (.linear 5, 1), (.linear 10, 1), (.linear 19, 1),
      (.linear 25, 1)],
    [(.linear 3, 1), (.linear 13, 1), (.linear 15, 1), (.linear 16, 1), (.linear 18, 1),
      (.linear 28, 1)]]
public def atFive (m : ZMod 5) : List (ℕ × ℕ) :=
  if m=0 ∨ m=1 then [(1,2),(2,2)] else [(2,1),(2,1),(2,1)]
public def atSeven (m : ZMod 7) : List (ℕ × ℕ) :=
  if m=0 ∨ m=1 then [(3,2)] else if m=3 ∨ m=5 then [(1,3),(3,1)] else [(3,1),(3,1)]
public def atThirtyOne (m : ZMod 31) : List (ℕ × ℕ) :=
  if m=0 ∨ m=1 then [(1,2),(1,2),(1,2)] else if m=6 ∨ m=26 then [(1,1),(1,1),(1,1),(1,3)]
  else [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)]
end StanfordResolvent
open StanfordResolvent Polynomial

/-- **Frobenius collisions among six pure cubic conjugates.**
Let $R$ be a commutative ring and $r, w, m \in R$ with $r^3 = 2$ and $w^2 + w + 1 = 0$,
and put $r_1 = r$, $r_2 = rw$, $r_3 = rw^2$. Then in $R[Y]$,
$\prod_{i \ne j} (Y - r_i - m r_j) = Y^6 - 2(2 - 3m - 3m^2 + 2m^3)Y^3 + 4(1 - m + m^2)^3$.
For $p = 5, 7, 31$ and every $m \in \mathbb{F}_p$, this sextic over $\mathbb{F}_p$ is a product
of powers of pairwise distinct monic irreducible polynomials, each factor $f$ dividing
$Y^{p^n} - Y$ exactly when $\deg f$ divides $n$, with these degrees and multiplicities.
For $p = 5$: a linear and a quadratic factor, each squared, if $m = 0$ or $m = 1$;
otherwise three simple quadratic factors. For $p = 7$: the square of a cubic if $m = 0$ or
$m = 1$; the cube of a linear factor times a simple cubic if $m = 3$ or $m = 5$; otherwise
two simple cubics. For $p = 31$: three linear factors, each squared, if $m = 0$ or $m = 1$;
three simple linear factors and the cube of a fourth if $m = 6$ or $m = 26$; otherwise six
simple linear factors.

Source: Brian Conrad, Stanford Math 154, *Frobenius’ surjectivity theorem*,
§§1–2, Theorem 2.1 and its proof,
[pp. 1–2](https://math.stanford.edu/~conrad/154Page/handouts/frobsurj.pdf#page=1).
Conrad relates residue automorphisms to a product over conjugates. The sixfold product and
its Frobenius degrees and multiplicities at these three primes are derived here. -/
public theorem frobenius_collisions_among_six_pure_cubic_conjugates :
    (∀ {R : Type} [CommRing R] (r w m : R), r^3=2 → w^2+w+1=0 →
      ordered (C r) (C w) (C m) X = sextic m) ∧
    (∀ m : ZMod 5, realizes m (atFive m)) ∧ (∀ m : ZMod 7, realizes m (atSeven m)) ∧
    (∀ m : ZMod 31, realizes m (atThirtyOne m)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R _ r w m hr hw
    have h1 : (C r)^3=2 := by simpa [map_ofNat] using congrArg (C : R →+* R[X]) hr
    have h2 : (C w)^2 + C w + 1=0 := by simpa using congrArg (C : R →+* R[X]) hw
    simpa [sextic,map_ofNat] using expansion (C r) (C w) (C m) X h1 h2
  · intro m; apply realize m (pieces5 m); exact (by decide +kernel : ∀ t : ZMod 5,
      check t (pieces5 t) (atFive t)) m
  · intro m; apply realize m (pieces7 m); exact (by decide +kernel : ∀ t : ZMod 7,
      check t (pieces7 t) (atSeven t)) m
  · intro m; apply realize m (pieces31 m); exact (by decide +kernel : ∀ t : ZMod 31,
      check t (pieces31 t) (atThirtyOne t)) m
end MetaMathlibExt
