/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Alignment cost of the largest contained dyadic code cell.**
At a dyadic grid level of width $D=2h$ integer ticks, an interval of length $D+e$, with
$0\le e<D$, cannot contain a parent cell and always contains a half-width cell. A full
cell fits if the next full-width boundary is at most $e$ ticks away. Exactly $b=D-e-1$
of the $D$ phases cost an extra code bit. For two equal-length intervals with relative
phase $t<D$, the number of shared phases at which both pay that bit is
$(b-t)_+ +(b-(D-t))_+$. In particular the two alignment penalties need not be independent.
The phase origin is the first bad offset, and all cells are half-open.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.1, (13.1), p. 245 (contained dyadic code cells).
Proved here: the single- and two-interval discrete phase counts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dyadic_cell_alignment (h e t : ℕ) (hp : 0 < h) (he : e < 2 * h) (ht : t < 2 * h) :
    let D := 2*h
    let b := D-e-1
    let delay := fun u => (u+e+1)%D
    let bad := fun u => D+e < delay u+D
    (∀ u<D, (bad u ↔ u<b) ∧ delay u%h+h ≤ D+e ∧ D+e<2*D) ∧
      ((range D).filter bad).card=b ∧
      ((range D).filter fun u => bad u ∧ bad ((u+t)%D)).card=(b-t)+(b-(D-t)) := by
  intro D b delay bad
  have dp : 0<D := by dsimp [D]; omega
  have hn : e<D := he; have tn : t<D := ht
  have B : b≤D := by dsimp [b]; omega
  have character u (hu : u<D) : bad u ↔ u<b := by
    dsimp only [bad,delay,b]; by_cases less : u+e+1<D
    · rw [Nat.mod_eq_of_lt less]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have single : (range D).filter bad = range b := by
    ext u; simp only [mem_filter,mem_range]; by_cases hu : u<D
    · rw [character u hu]; omega
    · omega
  let small := range (b-t); let tail := Ico (D-t) b
  have joint : (range D).filter (fun u => bad u ∧ bad ((u+t)%D))=small ∪ tail := by
    ext u; simp only [small,tail,mem_union,mem_filter,mem_range,mem_Ico]; by_cases hu : u<D
    · rw [character u hu,character _ (Nat.mod_lt _ dp)]
      by_cases no : u+t<D
      · rw [Nat.mod_eq_of_lt no]; omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    · omega
  have dis : Disjoint small tail := by
    apply disjoint_left.mpr; intro i hs ht; dsimp only [small,tail] at hs ht
    have s := mem_range.mp hs; have t := (mem_Ico.mp ht).1; omega
  refine ⟨fun u hu => ⟨character u hu,?_,?_⟩,by rw [single,card_range],?_⟩
  · have v := Nat.mod_lt (delay u) hp; dsimp only [D]; omega
  · dsimp only [D] at hn ⊢; omega
  · rw [joint,card_union_of_disjoint dis]; simp [small,tail,Nat.card_Ico]

end InformationTheory
