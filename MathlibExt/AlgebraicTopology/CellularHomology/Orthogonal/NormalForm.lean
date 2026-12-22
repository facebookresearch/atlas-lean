/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.Boundary
import Mathlib.Tactic.Ring

/-!
# A degree-preserving integral normal form for the orthogonal boundary

At the first pair containing exactly one index, retain the upper basis element and replace
the lower basis element by the half-boundary of its upper partner, with the prefix sign.
This is a shear over the integers, not division by two on a chain group.
-/

@[expose] public noncomputable section

namespace OrthogonalCells

inductive Kind | free | low | high deriving DecidableEq

def kind : (s : Shape) → Cell s → Kind
  | .unit, _ => .free
  | .single _ t, (_,c) => kind t c
  | .pair _ t, (p,c) => match p with
    | .lower => .low | .upper => .high | .empty | .both => kind t c

def mate : (s : Shape) → Cell s → Cell s
  | .unit, c => c
  | .single _ t, (p,c) => (p, mate t c)
  | .pair _ t, (p,c) => match p with
    | .lower => (.upper,c) | .upper => (.lower,c) | .empty | .both => (p,mate t c)

def sign : (s : Shape) → Cell s → ℤ
  | .unit, _ => 1
  | .single _ t, (b,c) => if b then -sign t c else sign t c
  | .pair _ t, (p,c) => match p with
    | .lower | .upper => 1 | .empty => sign t c | .both => -sign t c

def flipKind : Kind → Kind | .free => .free | .low => .high | .high => .low

lemma mate_facts (s : Shape) (c : Cell s) : mate s (mate s c) = c ∧
    kind s (mate s c) = flipKind (kind s c) ∧ sign s (mate s c) = sign s c ∧
    sign s c * sign s c = 1 := by
  induction s with
  | unit => exact ⟨rfl,rfl,rfl,rfl⟩
  | single j t ih => rcases c with ⟨b,c⟩; obtain ⟨a,h,e,v⟩ := ih c
                     cases b <;> simp [kind, mate, sign, a, h, e, v] <;> rfl
  | pair j t ih => rcases c with ⟨p,c⟩; obtain ⟨a,h,e,v⟩ := ih c
                   cases p <;> simp [kind, mate, sign, flipKind, a, h, e, v] <;> rfl

lemma mate_degree (s : Shape) (c : Cell s) (h : kind s c = .low) :
    weight s (mate s c) = weight s c + 1 := by
  induction s with
  | unit => cases h
  | single j t ih => rcases c with ⟨b,c⟩; rw [mate, weight_single, weight_single, ih c h]; omega
  | pair j t ih =>
    rcases c with ⟨p,c⟩; cases p with
    | empty | both => rw [mate, weight_pair, weight_pair, ih c h]; omega
    | upper => cases h
    | lower => simp [mate, weight_pair, slotDim, oddIndex, evenIndex]; omega

/-- **The first unmatched pair splits the signed boundary.** In normal coordinates each
word with no unmatched pair has zero differential, and each upper word maps to the lower
partner with the sign of the preceding prefix. On coefficient functions the half-boundary
therefore reads the signed upper coefficient at the lower word and zero elsewhere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the paired tensor
factors. The first-unmatched-pair normal coordinates are derived here. -/
def diagonal (s : Shape) (x : V s) (c : Cell s) : ℤ :=
  if kind s c = .low then sign s c * x (mate s c) else 0

def shear : (s : Shape) → ℤ → V s → V s
  | .unit, _, x => x
  | .single _ t, u, x => fun (b,c) => shear t u (tailAt x b) c
  | .pair _ t, u, x => fun (p,c) => match p with
    | .empty | .both => shear t u (tailAt x p) c
    | .lower => x (.lower,c)
    | .upper => x (.upper,c) + u * half t (tailAt x .lower) c

lemma shear_add (s : Shape) (u : ℤ) (x y : V s) : shear s u (x+y) = shear s u x + shear s u y := by
  induction s with
  | unit => rfl
  | single j t ih => funext (p,c); exact congrFun (ih _ _) c
  | pair j t ih =>
    funext (p,c); cases p with
    | empty | both => exact congrFun (ih _ _) c
    | lower => rfl
    | upper => have e := congrFun (half_add t (tailAt x .lower) (tailAt y .lower)) c
               change _ + u * half t (tailAt x .lower + tailAt y .lower) c = _
               rw [e]; change (_ + _) + u * (_ + _) = (_ + u * _) + (_ + u * _); ring

def shearMap (s : Shape) (u : ℤ) : V s →ₗ[ℤ] V s :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (shear s u) (shear_add s u))

lemma shear_cancel (s : Shape) (u : ℤ) (x : V s) : shear s (-u) (shear s u x) = x := by
  induction s with
  | unit => rfl
  | single j t ih => funext (b,c); exact congrFun (ih _) c
  | pair j t ih => funext (p,c); cases p with
                   | empty | both => exact congrFun (ih _) c
                   | lower => rfl
                   | upper => change x (.upper,c) + u * half t (tailAt x .lower) c +
                                -u * half t (tailAt x .lower) c = _; ring

/-- **Integral change of coordinates for the orthogonal cell words.** Leave the unpaired
odd index unchanged and recurse past empty or full pairs. At the first unmatched pair the
lower coefficient is unchanged, and the upper coefficient gains the suffix half-boundary of
the lower component. Subtracting the same correction gives the inverse linear equivalence.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the cellular
factorization. The integral shear is derived here. -/
def basisChange (s : Shape) : V s ≃ₗ[ℤ] V s := LinearEquiv.ofLinearMap (shearMap s 1)
  (shearMap s (-1)) (LinearMap.ext fun x => by
    change shear s 1 (shear s (-1) x) = x; simpa using shear_cancel s (-1) x)
  (LinearMap.ext (shear_cancel s 1))

lemma shear_grade (s : Shape) (u n : ℤ) {x : V s} (hx : x ∈ degree s n) :
    shear s u x ∈ degree s n := by
  induction s generalizing n with
  | unit => exact hx
  | single j t ih => rintro ⟨b,c⟩ h; rw [weight_single] at h
                     exact ih _ (bit_grade j t b n hx) c (by omega)
  | pair j t ih =>
    rintro ⟨p,c⟩ h; have e := hx (p,c) h; rw [weight_pair] at h
    cases p with
    | empty | both => exact ih _ (slot_grade j t _ n hx) c (by omega)
    | lower => exact e
    | upper =>
      have g := half_grade t _ (slot_grade j t .lower n hx)
      change x (.upper,c) + u * half t (tailAt x .lower) c = 0
      rw [e, g c (by simp [slotDim, oddIndex, evenIndex] at h ⊢; omega), mul_zero, add_zero]

private lemma d_single (j t b) (x : V (.single j t)) : tailAt (diagonal _ x) b =
    if b then -diagonal t (tailAt x b) else diagonal t (tailAt x b) := by
  funext c; cases b <;> by_cases h : kind t c = .low <;>
    simp [tailAt, diagonal, kind, sign, mate, h]

private lemma d_pair (j t p) (x : V (.pair j t)) : tailAt (diagonal _ x) p = match p with
    | .empty => diagonal t (tailAt x .empty) | .both => -diagonal t (tailAt x .both)
    | .lower => tailAt x .upper | .upper => 0 := by
  funext c; cases p <;> by_cases h : kind t c = .low <;>
    simp [tailAt, diagonal, kind, sign, mate, h]

/-- **Conjugacy of the orthogonal cellular half-boundary.** Applying the signed incidence
operator after the integral basis change agrees exactly with first applying the diagonal
partner map and then changing basis. This is an equality on all integral coefficient vectors.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the signed product
boundary. This conjugacy to elementary summands is derived here. -/
theorem intertwines (s : Shape) (x : V s) :
    half s (basisChange s x) = basisChange s (diagonal s x) := by
  change half s (shear s 1 x) = shear s 1 (diagonal s x)
  induction s with
  | unit => rfl
  | single j t ih =>
    funext (b,c); cases b with
    | false => change half t (shear t 1 _) c = shear t 1 (tailAt (diagonal _ x) false) c
               rw [d_single]; exact congrFun (ih _) c
    | true => change -half t (shear t 1 _) c = shearMap t 1 (tailAt (diagonal _ x) true) c
              rw [d_single]; simp only [ite_true, map_neg, Pi.neg_apply]
              exact congrArg Neg.neg (congrFun (ih _) c)
  | pair j t ih =>
    funext (p,c); cases p with
    | empty => change half t (shear t 1 _) c = shear t 1 (tailAt (diagonal _ x) .empty) c
               rw [d_pair]; exact congrFun (ih _) c
    | both => change -half t (shear t 1 _) c = shearMap t 1 (tailAt (diagonal _ x) .both) c
              rw [d_pair]; simp only [map_neg, Pi.neg_apply]
              exact congrArg Neg.neg (congrFun (ih _) c)
    | lower => change x (.upper,c) + 1 * half t (tailAt x .lower) c - half t (tailAt x .lower) c =
                 tailAt (diagonal _ x) .lower c
               rw [d_pair]; simp [tailAt]
    | upper => change halfMap t (tailAt x .upper + 1 • half t (tailAt x .lower)) c =
                 tailAt (diagonal _ x) .upper c + 1 * half t (tailAt (diagonal _ x) .lower) c
               rw [one_smul, map_add, d_pair, d_pair]; change _ + half t (half t _) c = 0 + 1 * _
               rw [square]; simp [halfMap]

end OrthogonalCells
