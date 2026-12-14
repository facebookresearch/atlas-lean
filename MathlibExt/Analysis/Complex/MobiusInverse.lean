/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Function

/-!
# Inverse of a Möbius transformation

For `a b c d : ℂ` with `c ≠ 0` and `a * d - b * c ≠ 0`, the Möbius transformation
`f z = (a * z + b) / (c * z + d)` is a bijection from `ℂ \ {-d / c}` onto `ℂ \ {a / c}`, and its
inverse is `g w = (d * w - b) / (-c * w + a)`, which maps `ℂ \ {a / c}` into `ℂ \ {-d / c}`.
Both identities `g (f z) = z` and `f (g w) = w` come from `q * (c * z + d) = a * z + b` for
`q = f z`, and the symmetric relation for `g`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (August 2025), §3.1, Proposition 3.1.2, and §3.6, Exercise 3.6.1.
-/

namespace MetaMathlibExt

open Set

@[expose] public section

/-- **Inverse of a Möbius transformation.** Let `a b c d : ℂ` with `c ≠ 0` and
`a * d - b * c ≠ 0`, and let `f z = (a * z + b) / (c * z + d)`. Then `f` is a bijection from
`ℂ \ {-d / c}` onto `ℂ \ {a / c}`, the map `g w = (d * w - b) / (-c * w + a)` sends
`ℂ \ {a / c}` into `ℂ \ {-d / c}`, and `g` is the inverse of `f` there: `g (f z) = z` for
`z ≠ -d / c` and `f (g w) = w` for `w ≠ a / c`.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (August 2025), §3.1, Proposition 3.1.2, and §3.6, Exercise 3.6.1. -/
public theorem mobius_bijOn_and_invOn {a b c d : ℂ} (hc : c ≠ 0) (hdet : a * d - b * c ≠ 0) :
    BijOn (fun z : ℂ => (a * z + b) / (c * z + d)) {-d / c}ᶜ {a / c}ᶜ ∧
      MapsTo (fun w : ℂ => (d * w - b) / (-c * w + a)) {a / c}ᶜ {-d / c}ᶜ ∧
      InvOn (fun w : ℂ => (d * w - b) / (-c * w + a)) (fun z : ℂ => (a * z + b) / (c * z + d))
        {-d / c}ᶜ {a / c}ᶜ := by
  have hden : ∀ z : ℂ, z ≠ -d / c → c * z + d ≠ 0 := by
    intro z hz h; apply hz; field_simp; linear_combination h
  have hden' : ∀ w : ℂ, w ≠ a / c → -c * w + a ≠ 0 := by
    intro w hw h; apply hw; field_simp; linear_combination -h
  have hmaps : MapsTo (fun z : ℂ => (a * z + b) / (c * z + d)) {-d / c}ᶜ {a / c}ᶜ := by
    intro z hz h
    have h0 := hden z hz
    simp only [mem_singleton_iff] at h
    rw [div_eq_div_iff h0 hc] at h
    exact hdet (by linear_combination -h)
  have hmaps' : MapsTo (fun w : ℂ => (d * w - b) / (-c * w + a)) {a / c}ᶜ {-d / c}ᶜ := by
    intro w hw h
    have h0 := hden' w hw
    simp only [mem_singleton_iff] at h
    rw [div_eq_div_iff h0 hc] at h
    exact hdet (by linear_combination h)
  have hinv : InvOn (fun w : ℂ => (d * w - b) / (-c * w + a))
      (fun z : ℂ => (a * z + b) / (c * z + d)) {-d / c}ᶜ {a / c}ᶜ := by
    constructor
    · intro z hz
      have h0 := hden z hz
      simp only
      have h1 : -c * ((a * z + b) / (c * z + d)) + a ≠ 0 := hden' _ (hmaps hz)
      have hq : (a * z + b) / (c * z + d) * (c * z + d) = a * z + b := div_mul_cancel₀ _ h0
      rw [div_eq_iff h1]
      linear_combination hq
    · intro w hw
      have h0 := hden' w hw
      simp only
      have h1 : c * ((d * w - b) / (-c * w + a)) + d ≠ 0 := hden _ (hmaps' hw)
      have hp : (d * w - b) / (-c * w + a) * (-c * w + a) = d * w - b := div_mul_cancel₀ _ h0
      rw [div_eq_iff h1]
      linear_combination hp
  exact ⟨hinv.bijOn hmaps hmaps', hmaps', hinv⟩

end

end MetaMathlibExt
