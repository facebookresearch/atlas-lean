/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HallCell
public abbrev V := ℤ×ℤ×ℤ
public abbrev R := ℚ×ℚ×ℚ
public def symInt (p q r s : ℤ) (v : V) : V :=
  (p^2*v.1+p*q*v.2.1+q^2*v.2.2,2*p*r*v.1+(p*s+q*r)*v.2.1+2*q*s*v.2.2,
    r^2*v.1+r*s*v.2.1+s^2*v.2.2)
public def symRat (p q r s : ℚ) (v : R) : R :=
  (p^2*v.1+p*q*v.2.1+q^2*v.2.2,2*p*r*v.1+(p*s+q*r)*v.2.1+2*q*s*v.2.2,
    r^2*v.1+r*s*v.2.1+s^2*v.2.2)
public def changeBasis := symInt 11797 (-588) 8928 (-445)
public def back := symInt 445 (-588) 8928 (-11797)
private lemma inverses (v : V) : back (changeBasis v)=v ∧ changeBasis (back v)=v := by
  obtain ⟨x,y,z⟩ := v; simp [back,changeBasis,symInt,Prod.ext_iff]; ring_nf; simp
public def b : ℚ := 11797/4464
public def transformed (v : V) : R := symRat 0 (1/12000) 12000 (-12000*b/2) (v.1,v.2.1,v.2.2)
public abbrev cell (v : V) := let c:=transformed v
  0≤c.1 ∧ c.1≤1 ∧ -1≤c.2.1 ∧ c.2.1≤1 ∧ -2≤c.2.2+12000^2*b^3/72 ∧ c.2.2+12000^2*b^3/72≤2
public def four : Finset V := {(-50760,-2036826,-20432338),(-50760,-2036826,-20432337),
  (-50760,-2036825,-20432338),(-50760,-2036825,-20432337)}
private lemma limits (w : V) (h : cell (changeBasis w)) : w∈four := by
  obtain ⟨i,j,k⟩ := w
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  dsimp [transformed,changeBasis,symInt,symRat,b] at h1 h2 h3 h4 h5 h6
  push_cast at h1 h2 h3 h4 h5 h6
  ring_nf at h1 h2 h3 h4 h5 h6
  have i1 : (-50761:ℤ) < i := by
    exact_mod_cast (show (-50761:ℚ) < i by linarith only [h1,h2,h3,h4,h5,h6])
  have i2 : i < (-50759:ℤ) := by
    exact_mod_cast (show (i:ℚ) < -50759 by linarith only [h1,h2,h3,h4,h5,h6])
  have j1 : (-2036827:ℤ) < j := by
    exact_mod_cast (show (-2036827:ℚ) < j by linarith only [h1,h2,h3,h4,h5,h6])
  have j2 : j < (-2036824:ℤ) := by
    exact_mod_cast (show (j:ℚ) < -2036824 by linarith only [h1,h2,h3,h4,h5,h6])
  have k1 : (-20432339:ℤ) < k := by
    exact_mod_cast (show (-20432339:ℚ) < k by linarith only [h1,h2,h3,h4,h5,h6])
  have k2 : k < (-20432336:ℤ) := by
    exact_mod_cast (show (k:ℚ) < -20432336 by linarith only [h1,h2,h3,h4,h5,h6])
  have i0 : i= -50760 := by omega
  rcases (show j= -2036826 ∨ j= -2036825 by omega) with rfl|rfl <;>
    rcases (show k= -20432338 ∨ k= -20432337 by omega) with rfl|rfl <;> subst i <;> decide +kernel
private lemma complete (v : V) : cell v ↔ back v∈four := by
  constructor
  · intro h; apply limits; rwa [(inverses v).2]
  · intro h; have e : ∀ w∈four,cell (changeBasis w) := by decide +kernel
    simpa only [(inverses v).2] using e _ h
public def x (v : V) := 3*v.2.2^2+v.2.1
public def y (v : V) := 6*v.2.2^3+3*v.2.1*v.2.2+v.1
public def delta (v : V) := 4*x v^3-3*y v^2
public def winner : V := (133584768,202194594,76510695)
private lemma unique (v : V) : cell v ∧ 0<x v ∧ 0<delta v^2 ∧ delta v^2<40000*x v ↔ v=winner := by
  constructor
  · rintro ⟨c,h⟩; have small : ∀ w∈four,let z:=changeBasis w
        0<x z ∧ 0<delta z^2 ∧ delta z^2<40000*x z → z=winner := by decide +kernel
    have e := small _ ((complete v).mp c); rw [(inverses v).2] at e; exact e h
  · rintro rfl; decide +kernel
end HallCell
open HallCell

/-- **Four lattice points in a symmetric-square cell for a Hall near miss.**
Put L=12000 and b=11797/4464. For $N=\begin{pmatrix}0&1/L\\L&-Lb/2\end{pmatrix}$ let
M=Sym²(N) in the basis of equation (46). Write u=(0,0,−L²b³/72). Exactly four integral
points v=(ξ,η,ζ) satisfy Mv−u∈[0,1]×[−1,1]×[−2,2]. With the unimodular matrix
$U=\begin{pmatrix}11797&-588\\8928&-445\end{pmatrix}$, they are v=Sym²(U)w with
w=(−50760,−2036826+i,−20432338+j), i,j∈{0,1}. The bounds on the inverse coordinates
exclude every other integer point of this cell.

Write x=3ζ²+η, y=6ζ³+3ηζ+ξ and D=4x³−3y². Only v=(133584768,202194594,76510695)
satisfies x>0 and 0<D²<40000x. For this point X=x/3=5853886516781223 and
Y=y/6=447884928428402042307918 satisfy X³−Y²=1641843 and 46<√X/1641843<47.
There is no assertion about points outside this explicit cell.

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§§4.2–4.3, equations (38)–(49), pp. 26–29](https://arxiv.org/pdf/math/0005139#page=27). -/
public theorem four_lattice_points_in_a_symmetric_square_cell_for_a_hall_near_miss :
    (∀ v,back (changeBasis v)=v ∧ changeBasis (back v)=v) ∧
    (∀ v,cell v ↔ back v∈four) ∧ four.card=4 ∧
    (∀ v,cell v ∧ 0<x v ∧ 0<delta v^2 ∧ delta v^2<40000*x v ↔ v=winner) ∧
    x winner=3*5853886516781223 ∧ y winner=6*447884928428402042307918 ∧
    (5853886516781223:ℤ)^3-447884928428402042307918^2=1641843 ∧
    (46*1641843:ℤ)^2<5853886516781223 ∧ (5853886516781223:ℤ)<(47*1641843)^2 :=
  ⟨inverses,complete,by decide +kernel,unique,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
