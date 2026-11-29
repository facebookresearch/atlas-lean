/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Binary Wozencraft encodings

For a field with a fixed additive identification with $b$ binary coordinates, the inner encoder
at a nonzero field element $u$ concatenates the bits of $a$ with those of $ua$. Equal encodings
have the same input symbol, and if that symbol is nonzero they have the same position.

## References

* Venkatesan Guruswami, Atri Rudra, and Madhu Sudan, *Essential Coding Theory*, August 26, 2025
  draft, §10.3, the construction and uniqueness argument in Theorem 10.3.1, specialized to binary.
-/

namespace Cslib.CodingTheory.Justesen

variable {F : Type*} [Field F] {b : ℕ}

/-- **Binary Wozencraft encoder.** For a field $F$, an additive bijection
$\varphi : F \simeq \mathbb{F}_2^b$, and a nonzero field element $u$, this additive map sends
$a$ to the $2b$ bits formed by appending $\varphi(ua)$ to $\varphi(a)$.

This is the binary case of the ensemble in *Essential Coding Theory*, Theorem 10.3.1. -/
def wozencraftEncode (φ : F ≃+ (Fin b → ZMod 2)) (u : Fˣ) : F →+ (Fin (b + b) → ZMod 2) where
  toFun a := Fin.append (φ a) (φ ((u : F) * a))
  map_zero' := by
    funext i
    induction i using Fin.addCases <;>
      simp only [map_zero, mul_zero, Fin.append_left, Fin.append_right, Pi.zero_apply]
  map_add' a a' := by
    funext i
    induction i using Fin.addCases <;>
      simp only [mul_add, map_add, Fin.append_left, Fin.append_right, Pi.add_apply]

/-- **First Wozencraft block.** Under the additive identification $\varphi$ of a field with
$b$ binary coordinates, bit $i$ in the first block at any nonzero position $u$ is bit $i$ of
$\varphi(a)$. -/
@[simp] theorem wozencraftEncode_left (φ : F ≃+ (Fin b → ZMod 2)) (u : Fˣ) (a : F) (i : Fin b) :
    wozencraftEncode φ u a (Fin.castAdd b i) = φ a i :=
  Fin.append_left _ _ _

/-- **Second Wozencraft block.** Under the additive identification $\varphi$ of a field with
$b$ binary coordinates, bit $i$ in the second block at nonzero position $u$ is bit $i$ of
$\varphi(ua)$. -/
@[simp] theorem wozencraftEncode_right (φ : F ≃+ (Fin b → ZMod 2)) (u : Fˣ) (a : F) (i : Fin b) :
    wozencraftEncode φ u a (i.addNat b) = φ ((u : F) * a) i := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ _

/-- **Equality of Wozencraft encodings.** For a field additively identified with $b$ binary
coordinates, encodings of $a$ at $u$ and $a'$ at $v$ agree precisely when $a=a'$ and either
$a=0$ or $u=v$. In particular, nonzero symbols at distinct nonzero positions encode to distinct
blocks, even when the symbols are equal. -/
theorem wozencraftEncode_eq_iff (φ : F ≃+ (Fin b → ZMod 2)) {u v : Fˣ} {a a' : F} :
    wozencraftEncode φ u a = wozencraftEncode φ v a' ↔ a = a' ∧ (a = 0 ∨ u = v) := by
  constructor
  · intro h
    have haa' : a = a' := φ.injective <| funext fun i ↦ by
      simpa only [wozencraftEncode_left] using congrFun h (Fin.castAdd b i)
    subst a'
    refine ⟨rfl, or_iff_not_imp_left.mpr fun ha ↦ Units.ext ?_⟩
    apply mul_right_cancel₀ ha
    apply φ.injective
    funext i
    simpa only [wozencraftEncode_right] using congrFun h (i.addNat b)
  · rintro ⟨rfl, rfl | rfl⟩
    · simp
    · rfl

end Cslib.CodingTheory.Justesen
