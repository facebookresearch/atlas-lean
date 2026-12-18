/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! # Frobenius trace rows for the three Fermat elliptic curves -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine

private abbrev curve {p : ℕ} [Fact p.Prime] (a b c : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  ⟨0,a,0,b,c⟩

private def count (p : ℕ) [Fact p.Prime] (a b c : ZMod p) : ℤ :=
  (p : ℤ) - (Finset.univ.filter fun q : ZMod p × ZMod p ↦
    q.2 ^ 2 = q.1 ^ 3 + a * q.1 ^ 2 + b * q.1 + c).card

private theorem calcTrace (p : ℕ) [Fact p.Prime] (a b c : ZMod p) (hd : (curve a b c).Δ ≠ 0) :
    (curve a b c).frobeniusTrace = count p a b c := by
  let : (curve a b c).IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr hd)
  rw [frobeniusTrace_eq,natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_zmod]
  let e := Equiv.subtypeEquivRight (fun q : ZMod p × ZMod p ↦
    show (curve a b c).Equation q.1 q.2 ↔ q.2^2=q.1^3+a*q.1^2+b*q.1+c by simp [equation_iff,curve])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  dsimp [count]; ring

/-- **Frobenius traces for the three Fermat models at twelve primes up to 47.**
For each prime $p$ with $5\le p\le47$ and $p\ne7$, the integers $t_3$, $t_4$, $t_7$ of the row
$(p,t_3,t_4,t_7)$ are the Frobenius traces over $\mathbb F_p$ of $y^2=x^3-432$, $y^2=x^3-4x$ and
$y^2=x^3-147x^2+5488x$ respectively, as in the lecture table; its rows $p=3$ and $p=7$ are
omitted. Each trace is $p+1$ minus the number of nonsingular points over $\mathbb F_p$, the point
at infinity included.

Source: F. Lemmermeyer, [*Elliptic Curves*, Lecture 3](http://www.fen.bilkent.edu.tr/~franz/ta/ta03.pdf),
§2, p. 3, the table for $E_3,E_4,E_7$. -/
public theorem fermat_three_four_seven_trace_table (p : ℕ) [Fact p.Prime]
    (t₃ t₄ t₇ : ℤ) (h : (p, t₃, t₄, t₇) ∈
      [(5, 0, 2, 0), (11, 0, 0, 4), (13, 5, -6, 0),
       (17, 0, 2, 0), (19, -7, 0, 0), (23, 0, 0, 8),
       (29, 0, 10, 2), (31, -4, 0, 0), (37, 11, 2, -6),
       (41, 0, 10, 0), (43, 8, 0, -12), (47, 0, 0, 0)]) :
    let E₃ : WeierstrassCurve.Affine (ZMod p) := ⟨0, 0, 0, 0, -432⟩
    let E₄ : WeierstrassCurve.Affine (ZMod p) := ⟨0, 0, 0, -4, 0⟩
    let E₇ : WeierstrassCurve.Affine (ZMod p) := ⟨0, -147, 0, 5488, 0⟩
    (E₃.frobeniusTrace, E₄.frobeniusTrace, E₇.frobeniusTrace) = (t₃, t₄, t₇) := by
  dsimp only
  change ((curve (p:=p) 0 0 (-432)).frobeniusTrace,(curve (p:=p) 0 (-4) 0).frobeniusTrace,
    (curve (p:=p) (-147) 5488 0).frobeniusTrace) = _
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals repeat rw [calcTrace _ _ _ _ (by decide +revert +kernel)]
  all_goals decide +revert +kernel

end MetaMathlibExt
