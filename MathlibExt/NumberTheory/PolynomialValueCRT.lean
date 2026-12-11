/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card

/-!
# Polynomial value and fiber counts at coprime moduli

Evaluation commutes with both projections of the Chinese remainder isomorphism. Its image
and each prescribed-value fiber are therefore Cartesian products.

## References

* K. Conrad, *The Chinese Remainder Theorem*, Theorems 4.12–4.13, pp. 7–8,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf>.
-/

namespace Polynomial

/-- **Chinese remainder formulas for polynomial counts.**
Let $f$ be an integer polynomial, $t$ an integer, and $m,n$ coprime positive integers.
For a modulus $d$, let $V(d)$ count the distinct values of $f$ modulo $d$ and let $R(d)$
count the residue classes $x$ with $f(x)=t\pmod d$. Then $V(mn)=V(m)V(n)$ and
$R(mn)=R(m)R(n)$.

Source: K. Conrad, *The Chinese Remainder Theorem*, Theorems 4.12–4.13, pp. 7–8,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf>. The prescribed-value version
is derived here by translating the target. -/
public theorem value_fiber_card_coprime (f : ℤ[X]) (t : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    let F := fun d (x : ZMod d) ↦ aeval x f
    let V := fun d ↦ (Set.range (F d)).ncard
    let R := fun d ↦ {x : ZMod d | F d x = t}.ncard
    V (m*n) = V m * V n ∧ R (m*n) = R m * R n := by
  let e := ZMod.chineseRemainder h
  let F := fun d (x : ZMod d) ↦ aeval x f
  let g₁ := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let g₂ := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  have he (x : ZMod (m*n)) : e (F _ x) = (F _ (e x).1,F _ (e x).2) :=
    Prod.ext (aeval_algHom_apply g₁.toIntAlgHom x f).symm
      (aeval_algHom_apply g₂.toIntAlgHom x f).symm
  have h₁ : e '' Set.range (F (m*n)) = Set.range (F m) ×ˢ Set.range (F n) := by
    ext ⟨y,z⟩; constructor
    · rintro ⟨_,⟨x,rfl⟩,h'⟩; rw [he] at h'; cases h'; exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩; refine ⟨_,⟨e.symm (x,y),rfl⟩,?_⟩; rw [he,e.apply_symm_apply]
  have h₂ : e '' {x : ZMod (m*n) | F _ x = t} =
      {x : ZMod m | F _ x = t} ×ˢ {x : ZMod n | F _ x = t} := by
    ext ⟨y,z⟩; constructor
    · rintro ⟨x,hx,hxz⟩; change F _ x = _ at hx
      have H := he x; rw [hx,map_intCast,hxz] at H
      exact ⟨(congrArg Prod.fst H).symm,(congrArg Prod.snd H).symm⟩
    · rintro ⟨hy,hz⟩; refine ⟨e.symm (y,z),?_,e.apply_symm_apply _⟩
      apply e.injective; rw [he,e.apply_symm_apply,map_intCast]; exact Prod.ext hy hz
  constructor
  · simpa only [Set.ncard_image_of_injective _ e.injective, Set.ncard_prod] using
      congrArg Set.ncard h₁
  · simpa only [Set.ncard_image_of_injective _ e.injective, Set.ncard_prod] using
      congrArg Set.ncard h₂

end Polynomial
