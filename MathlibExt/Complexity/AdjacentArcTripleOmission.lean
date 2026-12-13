/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **No adjacent triple gap can be omitted from an odd circular-arc coverage audit.**
On a circle of $n=2m+1$ named sites with $m\ge2$, rotate one retained arc uniformly.
Report single-site coverage, coverage of every pair, and coverage of triples whose cyclic
gaps are $1,r,n-1-r$, $1\le r\le n-2$. Fix any $1\le j\le m$. Two positive ticket laws
on all arc lengths from zero through $n$ agree on the singleton and entire pair deck.
The adjacent triples distinguish them exactly at $r=j$ and its reversal $n-1-j$,
which coincide when $j=m$. In uncovered-length coordinates start both catalogues with
one ticket at every length. Add two at zero and $n$ each at $j+1,n-j$ in the first;
in the second add two at $n$ and $n$ each at $j,n-1-j$. The fixed number of tickets and
rotations is the same on both sides. An uncovered arc of length $k$ fits in a gap of size
$r$ in $(r-k)_+$ starts. The regression counts actual rotated arcs on five sites.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The positive arc-length witnesses isolating each adjacent triple gap are derived here. -/
theorem adjacent_arc_triple_omission (m j : ℕ) (hm : 2 ≤ m) (hj : 1 ≤ j) (jm : j ≤ m) :
    let n := 2*m+1
    let cell := fun (k r : ℕ) => ((r-k : ℕ):ℤ)
    let base := fun r => ∑ k∈range (n+1),cell k r
    let left := fun r => base r+2*cell 0 r+(n:ℤ)*(cell (j+1) r+cell (n-j) r)
    let right := fun r => base r+2*cell n r+(n:ℤ)*(cell j r+cell (n-1-j) r)
    let pair := fun (H : ℕ → ℤ) r => H r+H (n-r)
    let triple := fun (H : ℕ → ℤ) r => H 1+H r+H (n-1-r)
    left n=right n ∧ (∀ r≤n,pair left r=pair right r) ∧
      (∀ r,1≤r → r≤n-2 → ((triple left r≠triple right r) ↔ r=j ∨ r=n-1-j)) := by
  intro n cell base left right pair triple
  have room : j+1<n := by dsimp only [n]; omega
  have cut : 1≤n-1-j := by dsimp only [n]; omega
  have shift k r : cell k r-cell (k+1) r=(if k<r then (1:ℤ) else 0) := by
    dsimp only [cell]; split <;> omega
  let mark := fun (k r : ℕ) => if k<r then (1:ℤ) else 0
  let h := fun r => left r-right r
  have form r (cap : r≤n) : h r=2*(r:ℤ)-(n:ℤ)*(mark j r+mark (n-1-j) r) := by
    have s := shift j r; have t := shift (n-1-j) r
    have e : n-1-j+1=n-j := by omega
    rw [e] at t; have z : cell n r=0 := by dsimp only [cell]; omega
    dsimp only [h,left,right,mark]; rw [z]
    have c : cell 0 r=(r:ℤ) := by simp [cell]
    rw [c]; linear_combination -(n:ℤ)*(s+t)
  have complement k r (hk : k<n) (hr : r≤n) : mark k r+mark (n-1-k) (n-r)=1 := by
    dsimp only [mark]; split <;> split <;> omega
  have symm r (hr : r≤n) : h r+h (n-r)=0 := by
    have u := complement j r (by omega) hr
    have v := complement (n-1-j) r (by omega) hr
    rw [show n-1-(n-1-j)=j by omega] at v
    rw [form _ hr,form _ (by omega),Nat.cast_sub hr]; linear_combination -(n:ℤ)*(u+v)
  have zero : h 0=0 := by rw [form 0 (by omega)]; simp [mark]
  have sing := symm 0 (by omega); rw [zero,Nat.sub_zero,zero_add] at sing
  refine ⟨sub_eq_zero.mp sing,?_,?_⟩
  · intro r hr; dsimp only [pair]; linear_combination symm r hr
  · intro r lo hi; have sr := symm (r+1) (by omega)
    rw [show n-(r+1)=n-1-r by omega] at sr
    have delta k : mark k (r+1)-mark k r=(if r=k then (1:ℤ) else 0) := by
      dsimp only [mark]; split <;> split <;> split <;> omega
    have one : h 1=2 := by rw [form _ (by omega)]; simp [mark,not_lt_of_ge hj,not_lt_of_ge cut]
    have diff : triple left r-triple right r=
        (n:ℤ)*((if r=j then 1 else 0)+(if r=n-1-j then 1 else 0)) := by
      have eq : triple left r-triple right r=h 1+h r+h (n-1-r) := by dsimp [triple,h]; ring
      have rev : h (n-1-r) = -h (r+1) := by linarith only [sr]
      rw [eq,one,rev,form _ (by omega),form _ (by omega)]
      push_cast; linear_combination (n:ℤ)*(delta j+delta (n-1-j))
    rw [←sub_ne_zero,diff]; have pn : (0:ℤ)<n := by exact_mod_cast (show 0<n by omega)
    split <;> split <;> simp_all

end MathlibExt.Probability
