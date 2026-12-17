/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Farey
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The size of a Farey sequence

Group the positive members by their reduced denominator. Each numerator from one through the
denominator occurs exactly when coprime to that denominator.

## References

* F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1, first
  display, p. 1, [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3).
-/

namespace Farey

open Finset

/-- **A Farey denominator layer.** For $1\le d\le n$ exactly $\varphi(d)$ positive elements
of $F_n$ have denominator $d$ in lowest terms.

Source: F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1,
opening display, p. 1, [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3);
this is the contribution of one denominator to their positive-fraction count. -/
public theorem card_pos_den_layer {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (((fareyFinset n).erase 0).filter (fun x ↦ x.den = d)).card = d.totient := by
  classical
  rw [← Nat.filter_coprime_Ico_eq_totient d 1]
  apply card_bij (fun (x : ℚ) _ ↦ x.num.natAbs)
  · intro x hx
    obtain ⟨hmem,hxd⟩ := mem_filter.mp hx
    subst d
    obtain ⟨hx0,hx⟩ := mem_erase.mp hmem
    obtain ⟨hp,hl,_⟩ := (mem_fareyFinset_iff _ _).mp hx
    have hpos := Rat.num_pos.mpr (hp.lt_of_ne' hx0)
    have hle := Rat.num_le_denom_iff.mpr hl
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, x.reduced.symm⟩
  · intro x hx y hy he
    obtain ⟨hx,hxd⟩ := mem_filter.mp hx; obtain ⟨hy,hyd⟩ := mem_filter.mp hy
    have hx0 := Rat.num_nonneg.mpr ((mem_fareyFinset_iff _ _).mp (mem_erase.mp hx).2).1
    have hy0 := Rat.num_nonneg.mpr ((mem_fareyFinset_iff _ _).mp (mem_erase.mp hy).2).1
    exact Rat.ext (by omega) (hxd.trans hyd.symm)
  · intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Ico.mp ha
    let x : ℚ := ⟨a,d,hd.ne',by simpa using hc.symm⟩
    have hx : 0 < x := Rat.num_pos.mp (by change (0:ℤ) < a; omega)
    have hl : x ≤ 1 := Rat.num_le_denom_iff.mp (by change (a:ℤ) ≤ d; omega)
    exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hx.ne', (mem_fareyFinset_iff _ _).mpr
      ⟨hx.le, hl, hn⟩⟩,rfl⟩,rfl⟩

/-- **Inclusive Farey length.** For $n\ge1$ the sequence from $0/1$ through $1/1$ has
$1+\sum_{d=1}^n\varphi(d)$ terms.

Source: F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1,
opening display, p. 1, [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3);
we add the endpoint zero, omitted in the source. -/
public theorem length_fareySeq {n : ℕ} (hn : 0 < n) :
    (fareySeq n).length = 1 + ∑ d ∈ Icc 1 n, d.totient := by
  have hz : (0 : ℚ) ∈ fareyFinset n := by simpa using (show 1 ≤ n by omega)
  have H := card_eq_sum_card_fiberwise (f := Rat.den) (s := (fareyFinset n).erase 0)
    (t := Icc 1 n) (fun x hx ↦ mem_Icc.mpr ⟨x.den_pos,
      ((mem_fareyFinset_iff _ _).mp (mem_erase.mp hx).2).2.2⟩)
  have he : ((fareyFinset n).erase 0).card = ∑ d ∈ Icc 1 n, d.totient := H.trans
    (sum_congr rfl (fun d hd ↦ card_pos_den_layer (mem_Icc.mp hd).1 (mem_Icc.mp hd).2))
  simp only [fareySeq, length_sort]; have := card_erase_add_one hz; omega

end Farey
