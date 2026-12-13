/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Parity bands for three Hamming budgets on a median shell

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance using the fraction of differing
coordinates. This fixed-distance-from-median restriction and its parity bands are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MedianShellThreePrototypeBands

/-- **A shell at distance $k$ from the bitwise median of three prototypes.** Each
position has one dissenting prototype. The three class sizes are $a,b,c$. Within
those classes flip $x,y,z$ positions away from the median. These are independent
subset choices, so any integral counts between zero and the respective class sizes
can be realized. Prototype one differs at $a+k-2x$ positions, and similarly for
the other prototypes. All three distances must be at most $R$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance on words. These integer
shell constraints use the unnormalized mismatch count. -/
def shell (a b c R k : ℤ) : Prop :=
  ∃ x y z : ℤ,0≤x ∧ x≤a ∧ 0≤y ∧ y≤b ∧ 0≤z ∧ z≤c ∧ x+y+z=k ∧
    a+k-2*x≤R ∧ b+k-2*y≤R ∧ c+k-2*z≤R

private theorem fill (a b c x y z k : ℤ) (cap : x ≤ a ∧ y ≤ b ∧ z ≤ c)
    (room : x + y + z ≤ k ∧ k ≤ a + b + c) :
    ∃ X Y Z : ℤ,x≤X ∧ X≤a ∧ y≤Y ∧ Y≤b ∧ z≤Z ∧ Z≤c ∧ X+Y+Z=k := by
  let X := min a (k-y-z); let Y := min b (k-X-z)
  exact ⟨X,Y,k-X-Y,by dsimp [X,Y]; omega⟩

private theorem test (a b c R e t : ℤ) (nn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) :
    let l := (a+e-R+1)/2+t; let m := (b+e-R+1)/2+t; let n := (c+e-R+1)/2+t
    let k := e+2*t
    shell a b c R k ↔ k≤a+b+c ∧ l≤a ∧ m≤b ∧ n≤c ∧
      0≤k ∧ l≤k ∧ m≤k ∧ n≤k ∧ l+m≤k ∧ l+n≤k ∧ m+n≤k ∧ l+m+n≤k := by
  intro l m n k
  have lo (A f : ℤ) : A+k-2*f≤R ↔ (A+e-R+1)/2+t≤f := by dsimp [k]; omega
  constructor
  · rintro ⟨x,y,z,hx,xa,hy,yb,hz,zc,tot,dx,dy,dz⟩
    have u : l≤x := (lo _ _).mp dx; have v : m≤y := (lo _ _).mp dy; have w : n≤z := (lo _ _).mp dz
    omega
  · rintro ⟨hk,la,mb,nc,h⟩
    obtain ⟨x,y,z,hl,hx,hm,hy,hn,hz,eq⟩ := fill a b c (max 0 l) (max 0 m) (max 0 n) k
      (by omega) (by omega)
    exact ⟨x,y,z,by omega,hx,by omega,hy,by omega,hz,eq,
      (lo _ _).mpr (le_trans (le_max_right ..) hl),
      (lo _ _).mpr (le_trans (le_max_right ..) hm),(lo _ _).mpr (le_trans (le_max_right ..) hn)⟩

/-- **Feasible median shells form two interval bands, not necessarily one interval.**
For shell depth $e+2t$, fix the parity representative $e$ and vary $t$. Each
class needs at least its rounded half deficit plus $t$ flips or zero, whichever
is larger. The individual capacities, total capacity, and sum of these three lower
bounds are an exact feasibility test. Every intermediate shell of the same parity
as two feasible shells is feasible. With one position per dissenting prototype,
radius two permits zero, one and three flips, but not two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses pairwise distances to study lists of words. The exact
parity-band constraint on a candidate’s distance from the coordinate median is derived here. -/
theorem bands (a b c R : ℤ) (nn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) :
    (∀ e t,let k := e+2*t; let L := fun v : ℤ ↦ max 0 ((v+e-R+1)/2+t)
      shell a b c R k ↔ L a≤a ∧ L b≤b ∧ L c≤c ∧ L a+L b+L c≤k ∧ k≤a+b+c) ∧
      (∀ e l t h : ℤ,l≤t → t≤h → shell a b c R (e+2*l) → shell a b c R (e+2*h) →
        shell a b c R (e+2*t)) ∧
      (shell 1 1 1 2 0 ∧ shell 1 1 1 2 1 ∧ ¬shell 1 1 1 2 2 ∧ shell 1 1 1 2 3) := by
  refine ⟨?_,?_,?_⟩
  · intro e t k L; have h := test a b c R e t nn; dsimp only at h; dsimp only [L,k]; rw [h]; omega
  · intro e l t h lt th x y; have X := (test a b c R e l nn).mp x
    have Y := (test a b c R e h nn).mp y; apply (test a b c R e t nn).mpr; omega
  · refine ⟨⟨0,0,0,by decide⟩,⟨1,0,0,by decide⟩,?_,⟨1,1,1,by decide⟩⟩
    rintro ⟨x,y,z,h⟩; omega

end MathlibExt.InformationTheory.MedianShellThreePrototypeBands
