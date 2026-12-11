/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four parameter families for the Bachet–Mordell equation

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §10, p. 20.
-/

namespace MetaMathlibExt

private lemma gap {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 - y ^ 2 = 3) : x = 2 ∧ y = 1 := by
  have hlt : y < x := by
    by_contra! hn; nlinarith [mul_nonneg (by omega : 0 ≤ y-x) (by omega : 0 ≤ y+x)]
  have hsmall : y ≤ 1 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ x-y-1) (by omega : 0 ≤ x+y+1)]
  have hsmall' : x ≤ 2 := by
    by_contra! hn; nlinarith [mul_nonneg (by omega : 0 ≤ x-3) (by omega : 0 ≤ x+3),
      mul_nonneg (by omega : 0 ≤ 1-y) (by omega : 0 ≤ 1+y)]
  interval_cases x <;> interval_cases y <;> norm_num at *

/-- **The unique collision of four Bachet–Mordell parameter families.** Let $d>3$ be a squarefree
integer. The four families $d=3t^2+c$, for nonnegative integral $t$ and offsets $c=-8,-1,1,8$, give
the integral points $(t^2-2,\pm t(3-t^2))$, $(4t^2-1,\pm t(8t^2-3))$, $(4t^2+1,\pm t(8t^2+3))$,
$(t^2+2,\pm t(t^2+3))$ on $y^2=x^3-d$, respectively. Two different offsets give the same $d$ exactly
at $d=11$, where $11=3\cdot1^2+8=3\cdot2^2-1$. The resulting points have $(x,|y|)=(3,4),(15,58)$.
This classifies coincidences of these families, not all solutions of the equation.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§10, the calculations preceding Theorem 10.1, p. 20. -/
public theorem bachet_mordell_parameter_collisions :
    (∀ t : ℤ, (t^2-2)^3-(t*(t^2-3))^2=3*t^2-8 ∧ (t^2+2)^3-(t*(t^2+3))^2=3*t^2+8 ∧
      (4*t^2-1)^3-(t*(8*t^2-3))^2=3*t^2-1 ∧ (4*t^2+1)^3-(t*(8*t^2+3))^2=3*t^2+1) ∧
      ∀ d : ℤ, 3<d → Squarefree d →
        ((∃ r s c e : ℤ, 0≤r ∧ 0≤s ∧ c∈({-8,-1,1,8} : Set ℤ) ∧ e∈({-8,-1,1,8} : Set ℤ) ∧
          c<e ∧ d=3*r^2+c ∧ d=3*s^2+e) ↔ d=11) ∧
        (d=11 → (3:ℤ)^3-4^2=d ∧ (15:ℤ)^3-58^2=d) := by
  refine ⟨fun t ↦ ⟨by ring,by ring,by ring,by ring⟩,?_⟩
  intro d _ hd; refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨r,s,c,e,hr,hs,hc,he,hlt,h₁,h₂⟩
    have hne : d ≠ 4 := by
      rintro rfl; have hh := hd 2 (by decide); rw [Int.isUnit_iff] at hh; omega
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc he
    rcases hc with rfl|rfl|rfl|rfl <;> rcases he with rfl|rfl|rfl|rfl <;> try omega
    all_goals have hh : r^2-s^2=3 := by omega
    all_goals obtain ⟨rfl,rfl⟩ := gap hr hs hh; norm_num at *; omega
  · rintro rfl; exact ⟨2,1,-1,8,by decide,by decide,by simp,by simp,by decide,by decide,by decide⟩
  · rintro rfl; decide

end MetaMathlibExt
