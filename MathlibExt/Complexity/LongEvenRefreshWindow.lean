/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A calibration window for a mixed geometric gap cost

The main theorem, `long_even_refresh_window`, is an inequality about the explicit costs
$r^x+u(r^y+r^z)$ and $r^x+r^y+r^z$ over triples of natural numbers; nothing in this file
formalizes the reading below.

Intended reading (not proved here): a stored binary value is refreshed three times per
cycle and read at a uniform tick, a read at a refresh tick seeing age $0$, so a gap of
length $L$ covers ages $0,\dots,L-1$. Conditional on a persistence mode, independent flips
have signed one-step correlation $+q$ or $-q$ with $0<q<1$; this flip model is the one of
R. O'Donnell, *Analysis of Boolean Functions*, May 2021 arXiv edition, Definition 2.40,
p. 53 (not read; unverified). Under this convention, maximizing the expected agreement of
a mixture of the two modes amounts to minimizing gap costs $r^k$ for an even gap $2k$ and
$u r^k$ for an odd gap $2k+1$, with $r=q^2$. With ages running from $1$ instead, the
ranking can differ.
-/

@[expose] public section
namespace MathlibExt.Probability

private theorem priceGap (r w l : ℝ) (pr : 0 < r) (ur : r < 1) (pw : 0 < w)
    (j n : ℕ) (after : w * r ^ j ≤ l) (before : ∀ k < j, l ≤ w * r ^ k) :
    let f := fun k : ℕ => w*r^k+l*(1-r)*k
    f j≤f n ∧ (w*r^j<l → (∀ k<j,l<w*r^k) → f n=f j → n=j) := by
  intro f
  have id k : f (k+1)-f k=(1-r)*(l-w*r^k) := by dsimp only [f]; push_cast; rw [pow_succ]; ring
  have dec := pow_right_strictAnti₀ pr ur; have p1 := sub_pos.mpr ur
  have up x y (le : x≤y) (jx : j≤x) : f x≤f y := by
    induction y,le using Nat.le_induction with
    | base => rfl
    | succ y xy ih =>
      have h := (mul_le_mul_of_nonneg_left (dec.antitone (jx.trans xy)) pw.le).trans after
      have d := mul_nonneg p1.le (sub_nonneg.mpr h); rw [←id] at d; exact ih.trans (sub_nonneg.mp d)
  have down x y (le : x≤y) (yj : y≤j) : f y≤f x := by
    induction y,le using Nat.le_induction with
    | base => rfl
    | succ y xy ih =>
      have h := before y (by omega)
      have d := mul_nonpos_of_nonneg_of_nonpos p1.le (sub_nonpos.mpr h)
      rw [←id] at d; exact (sub_nonpos.mp d).trans (ih (by omega))
  refine ⟨(le_total j n).elim (fun h => up _ _ h le_rfl) (fun h => down _ _ h le_rfl),?_⟩
  intro strict early eq; rcases lt_trichotomy n j with low|same|high
  · have d := mul_neg_of_pos_of_neg p1 (sub_neg.mpr (early n low)); rw [←id] at d
    exact ((sub_neg.mp d).not_ge (eq.le.trans (down _ _ low le_rfl))).elim
  · exact same
  · have d := mul_pos p1 (sub_pos.mpr strict); rw [←id] at d
    exact ((sub_pos.mp d).not_ge ((up _ _ high (Nat.le_succ j)).trans eq.le)).elim

/-- **Calibration window for a mixed geometric gap cost.**
Let $a,d$ be natural numbers, $r$ and $u$ reals with $0<r<1$ and $0<u$, and put $j=a+d+3$
and $T=j+a+(a+1)=3a+d+4$. For natural numbers $x,y,z$ let $C(x,y,z)=r^x+u(r^y+r^z)$ and
$E(x,y,z)=r^x+r^y+r^z$, and let $v=C(j,a,a+1)$. Then the following two conditions hold
together if and only if $r^{d+3}\le u\le r^{d+2}$: $v\le C(x,y,z)$ for all natural numbers
$x,y,z$ with $x>0$ and $x+y+z=T$, and $v<E(x,y,z)$ for all positive natural numbers $x,y,z$
with $x+y+z=T+1$. Moreover, if $r^{d+3}<u<r^{d+2}$, then every triple of natural numbers
$x,y,z$ with $x+y+z=T$ and $C(x,y,z)=v$ has $x=j$.

Source: proved here. -/
theorem long_even_refresh_window (a d : ℕ) (r u : ℝ) (hr : 0 < r) (ur : r < 1) (pu : 0 < u) :
    let j := a+d+3; let T := j+a+(a+1)
    let C := fun (x y z : ℕ) => r^x+u*(r^y+r^z)
    let E := fun (x y z : ℕ) => r^x+r^y+r^z
    let v := C j a (a+1)
    let mixed := ∀ x y z,0<x → x+y+z=T → v≤C x y z
    let even := ∀ x y z,0<x → 0<y → 0<z → x+y+z=T+1 → v<E x y z
    ((mixed ∧ even) ↔ r^(d+3)≤u ∧ u≤r^(d+2)) ∧
      (r^(d+3)<u → u<r^(d+2) → ∀ x y z,x+y+z=T → C x y z=v → x=j) := by
  intro j T C E v mixed even
  let l := u*r^a
  have anti := pow_right_strictAnti₀ hr ur; have pj : 0<j := by dsimp [j]; omega
  have pa : 0<r^a := pow_pos hr _; have pu1 := sub_pos.mpr ur
  have ji : r^j=r^a*r^(d+3) := by dsimp only [j]; rw [←pow_add]; congr 1
  have jm : r^(j-1)=r^a*r^(d+2) := by dsimp only [j]; rw [←pow_add]; congr 1
  have support (lo : r^(d+3)≤u) (hi : u≤r^(d+2)) : mixed ∧ even ∧
      (r^(d+3)<u → u<r^(d+2) → ∀ x y z,x+y+z=T → C x y z=v → x=j) := by
    have after : r^j≤l := by
      rw [ji]; exact (mul_le_mul_of_nonneg_left lo pa.le).trans_eq (mul_comm ..)
    have before k (kj : k<j) : l≤r^k := by
      calc l≤r^(j-1) := by rw [jm,mul_comm]; exact mul_le_mul_of_nonneg_right hi pa.le
           _≤_ := anti.antitone (by omega)
    let f := fun k : ℕ => r^k+l*(1-r)*k
    let g := fun k : ℕ => u*r^k+l*(1-r)*k
    have fe k : f j≤f k := by
      simpa [f] using (priceGap r 1 l hr ur zero_lt_one j k (by simpa using after)
        (fun i h => by simpa using before i h)).1
    have go k : g a≤g k := (priceGap r u l hr ur pu a k le_rfl
      (fun i h => mul_le_mul_of_nonneg_left (anti.antitone h.le) pu.le)).1
    have equal : g (a+1)=g a := by dsimp only [g,l]; rw [pow_succ]; push_cast; ring
    have cancel x y z (total : x+y+z=T) :
        f x+g y+g z-(f j+g a+g a)=C x y z-v := by
      rw [←equal]; dsimp only [f,g,C,v]; have n : (x:ℝ)+y+z=j+a+(a+1:ℝ) := by exact_mod_cast total
      rw [pow_succ]; push_cast; dsimp only [l]; linear_combination (u*r^a)*(1-r)*n
    have mx : mixed := by
      intro x y z _ h; have eq := cancel x y z h; linarith only [eq,fe x,go y,go z]
    have ue : u<r := hi.trans_lt (by simpa using anti (show 1<d+2 by omega))
    have ez : even := by
      intro x y z px py pz all; have bound := mx x (y-1) z px (by omega)
      have prev : r^y=r^(y-1)*r := by rw [←pow_succ]; congr 1; omega
      have v1 := mul_lt_mul_of_pos_right ue (pow_pos hr (y-1))
      have v2 := mul_lt_mul_of_pos_right (ue.trans ur) (pow_pos hr z)
      dsimp only [C,E] at bound ⊢; rw [prev]; linarith only [bound,v1,v2]
    refine ⟨mx,ez,?_⟩; intro sl sh x y z tot eq
    have fEq : f x=f j := by linarith only [cancel x y z tot,fe x,go y,go z,eq]
    apply (priceGap r 1 l hr ur zero_lt_one j x (by simpa using after)
      (fun i h => by simpa using before i h)).2
    · dsimp only [l]; rw [one_mul,ji,mul_comm u]; exact mul_lt_mul_of_pos_left sl pa
    · intro k h; rw [one_mul]; have v : l<r^(j-1) := by
        rw [jm,mul_comm]; exact mul_lt_mul_of_pos_right sh pa
      exact v.trans_le (anti.antitone (by omega))
    · simpa only [one_mul] using fEq
  constructor
  · constructor
    · rintro ⟨mx,_⟩
      have lower := mx (j+1) a a (by omega) (by dsimp [T]; omega)
      have upper := mx (j-1) (a+1) (a+1) (by omega) (by dsimp [T]; omega)
      dsimp only [v,C] at lower upper; rw [pow_succ r j,pow_succ r a,ji] at lower
      rw [jm,ji,pow_succ r a] at upper
      have id : r^(d+3)=r^(d+2)*r := pow_succ ..
      rw [id] at upper
      constructor
      · by_contra! bad; nlinarith only [lower,mul_pos (mul_pos pa pu1) (sub_pos.mpr bad)]
      · by_contra! bad; nlinarith only [upper,mul_pos (mul_pos pa pu1) (sub_pos.mpr bad)]
    · rintro ⟨lo,hi⟩; exact ⟨(support lo hi).1,(support lo hi).2.1⟩
  · intro lo hi; exact (support lo.le hi.le).2.2 lo hi

end MathlibExt.Probability
