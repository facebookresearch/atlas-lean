/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Sides
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic

/-!
# The orientation-preserving subgroup
-/

public noncomputable section
open DihedralGroup
namespace Topology.RectangleReflections

/-- Whether an element of the infinite dihedral group is a reflection. -/
@[expose]
def reversed : DihedralGroup 0 → Bool | r _ => false | sr _ => true

lemma reversed_mul (g h : DihedralGroup 0) : reversed (g*h) = xor (reversed g) (reversed h) := by
  cases g <;> cases h <;> rfl

/-- The pairs of infinite dihedral elements that are both rotations or both reflections. -/
@[expose]
def even : Subgroup (DihedralGroup 0 × DihedralGroup 0) where
  carrier := {g | reversed g.1 = reversed g.2}
  one_mem' := rfl
  mul_mem' := by rintro a b ha hb; change reversed (a.1*b.1) = reversed (a.2*b.2)
                 rw [reversed_mul,reversed_mul,ha,hb]
  inv_mem' := by rintro ⟨a,b⟩ h; cases a <;> cases b <;> exact h

/-- $-1$ for a reflection and $1$ for a rotation of the infinite dihedral group. -/
@[expose]
def sign (g : DihedralGroup 0) : ℝ := if reversed g then -1 else 1

lemma displacement (a b : ℝ) (g : DihedralGroup 0 × DihedralGroup 0) (p v : ℝ × ℝ) :
    motion a b g (p + v) = motion a b g p + (sign g.1 * v.1, sign g.2 * v.2) := by
  rcases g with ⟨g,h⟩; cases g <;> cases h <;> apply Prod.ext <;>
    simp [motion,move,sign,reversed] <;> ring

lemma positive_det (g : DihedralGroup 0 × DihedralGroup 0) : g ∈ even ↔
    0 < (Matrix.diagonal ![sign g.1,sign g.2]).det := by
  rcases g with ⟨g,h⟩; cases g <;> cases h <;>
    norm_num [even,sign,reversed,Matrix.det_fin_two,Matrix.diagonal]

lemma index_two : even.index = 2 := by
  rw [Subgroup.index_eq_two_iff]; use (sr 0,1); rintro ⟨g,h⟩
  cases g <;> cases h <;> simp [even,reversed,xor_iff_or_and_not_and]

local notation "L" => Multiplicative (ℤ × ℤ)
local notation "C₂" => Multiplicative (ZMod 2)

/-- The action of the two-element group on $\mathbb Z^2$ (written multiplicatively) in which the
nontrivial element acts by inversion. -/
@[expose]
def inversion : C₂ →* MulAut L where
  toFun s := if s.toAdd = 0 then 1 else MulEquiv.inv L
  map_one' := rfl
  map_mul' s t := by
    obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
    obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective t
    fin_cases s <;> fin_cases t <;> apply MulEquiv.ext <;> intro x
    all_goals first | rfl | change x = (x⁻¹)⁻¹; simp

/-- The element of `even` given by a pair of integers and a flag: two rotations by the integers
when the flag is false, two reflections indexed by their negatives when it is true. -/
@[expose]
def encode (p : ℤ × ℤ) (flip : Bool) : even :=
  if flip then ⟨(sr (index.symm (-p.1)),sr (index.symm (-p.2))),rfl⟩
  else ⟨(r (index.symm p.1),r (index.symm p.2)),rfl⟩

private lemma unique_form (g : even) : ∃ p f, encode p f = g := by
  rcases g with ⟨⟨a,b⟩,h⟩; change reversed a = reversed b at h
  cases a with | r i | sr i => cases b with | r j | sr j =>
    first | exact Bool.noConfusion h | exact ⟨(i,j),false,rfl⟩ |
      refine ⟨(-i,-j),true,Subtype.ext ?_⟩
      change (sr (-(-i)),sr (-(-j))) = _; simp

private lemma encode_mul (p q : ℤ × ℤ) (s t : Bool) :
    encode p s * encode q t = encode (p + if s then -q else q) (xor s t) := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  cases s <;> cases t <;> apply Subtype.ext <;> apply Prod.ext <;>
    simp [encode, sub_eq_add_neg, add_comm]

private lemma encode_inj {p q : ℤ × ℤ} {s t : Bool} (h : encode p s = encode q t) :
    p = q ∧ s = t := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩; have e := congrArg Subtype.val h
  cases s <;> cases t
  · simpa [encode] using e
  · simp [encode] at e
  · simp [encode] at e
  · simpa [encode] using e

/-- **The orientation-preserving rectangle group is the integer lattice extended by inversion.**
The subgroup of pairs of infinite dihedral motions whose two linear signs agree has index two
and is isomorphic to $\mathbb Z^2\rtimes C_2$, with the nonidentity element negating both
translation coordinates. Thus its motions are translations and half-turns.

Source: Identifying the subgroup is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.7x, printed p. 158.
The marked semidirect-product coordinates are derived here. -/
def even_group : (L ⋊[inversion] C₂) ≃* even := by
  let f : (L ⋊[inversion] C₂) → even := fun g => encode g.left.toAdd (decide (g.right.toAdd ≠ 0))
  have mul (g h : L ⋊[inversion] C₂) : f (g*h) = f g * f h := by
    rcases g with ⟨p,s⟩; rcases h with ⟨q,t⟩
    obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
    obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective t
    dsimp only [f]; rw [encode_mul]; fin_cases s <;> fin_cases t <;> rfl
  refine MulEquiv.ofBijective (⟨⟨f,rfl⟩,mul⟩ : _ →* _) ⟨?_,?_⟩
  · rintro ⟨p,s⟩ ⟨q,t⟩ e
    have k := encode_inj (show f _ = f _ from e); apply SemidirectProduct.ext
    · exact k.1
    · obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
      obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective t
      fin_cases s <;> fin_cases t <;> first | rfl | exact Bool.noConfusion k.2
  · intro g; obtain ⟨p,b,rfl⟩ := unique_form g
    cases b
    · exact ⟨⟨Multiplicative.ofAdd p,1⟩,rfl⟩
    · exact ⟨⟨Multiplicative.ofAdd p,Multiplicative.ofAdd 1⟩,rfl⟩

end Topology.RectangleReflections
