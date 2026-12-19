/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Affine hash identification without address labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan analyzes affine maps using labelled
evaluations. Here the unordered image observation, stabilizer and moment certificate are proved
separately.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnonymousAffineKeyStabilizer
open Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Unlabelled addresses of a finite key set.** Return only the set of addresses
of the input keys, with no indication which key reached which address. With nonzero slope
the affine map has no repeated addresses on distinct keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan defines the affine family of hash
maps over a finite field. Here key-to-address labels are not reported. -/
def addresses (S : Finset F) (a b : F) := S.image (fun x ↦ a*x+b)

/-- **Complete ambiguity of an anonymous affine hash readout.** Assume nonzero
slopes and a key count nonzero in the field. Two seeds give the same set of addresses
exactly when they give the same image of the key centroid and the ratio of their slopes
preserves the centered key set. For any symmetry of this set, each nonvanishing centered
power sum forces that power of the slope ratio to be one. In particular two consecutive
nonzero centered moments suffice to identify both seed parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan proves independence of labelled
affine hash evaluations. The anonymous-set ambiguity and consecutive-moment certificate are
proved here. -/
theorem recover (S : Finset F) (size : (S.card : F) ≠ 0) (a b c d : F) (ha : a ≠ 0) (hc : c ≠ 0) :
    let μ := (∑ x ∈ S,x)/(S.card:F); let C := S.image (fun x ↦ x-μ); let r := a/c
    let mom := fun n : ℕ ↦ ∑ x ∈ C,x^n
    (addresses S a b=addresses S c d ↔ a*μ+b=c*μ+d ∧ C.image (fun x ↦ r*x)=C) ∧
      (addresses S a b=addresses S c d → ∀ n,mom n≠0 → r^n=1) ∧
      (∀ n,mom n≠0 → mom (n+1)≠0 → addresses S a b=addresses S c d → a=c ∧ b=d) := by
  classical
  intro μ C r mom
  have sumAddr (u v : F) (hu : u≠0) : (∑ x ∈ addresses S u v,x)=(S.card:F)*(u*μ+v) := by
    dsimp only [addresses]
    rw [sum_image (fun x _ y _ eq ↦ mul_left_cancel₀ hu (add_right_cancel eq))]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [← mul_sum S (fun x ↦ x) u]; dsimp [μ]; field_simp [size]
  have equivSet : addresses S a b=addresses S c d ↔ a*μ+b=c*μ+d ∧ C.image (fun x ↦ r*x)=C := by
    constructor
    · intro eq
      have centers := mul_left_cancel₀ size ((sumAddr a b ha).symm.trans (eq ▸ sumAddr c d hc))
      refine ⟨centers,?_⟩; ext z; simp only [C,mem_image]; constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; have l : a*x+b ∈ addresses S c d := eq ▸ mem_image_of_mem _ hx
        obtain ⟨y,hy,val⟩ := mem_image.mp l; refine ⟨y,hy,?_⟩
        dsimp [r]; field_simp [hc]; linear_combination val+centers
      · rintro ⟨y,hy,rfl⟩; have l : c*y+d ∈ addresses S a b := eq.symm ▸ mem_image_of_mem _ hy
        obtain ⟨x,hx,val⟩ := mem_image.mp l; refine ⟨x-μ,⟨x,hx,rfl⟩,?_⟩
        dsimp [r]; field_simp [hc]; linear_combination val-centers
    · rintro ⟨centers,sym⟩; ext z; constructor
      · rintro hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        have inC : r*(x-μ) ∈ C := sym ▸ mem_image_of_mem _ (mem_image_of_mem _ hx)
        obtain ⟨y,hy,eq⟩ := mem_image.mp inC; refine mem_image.mpr ⟨y,hy,?_⟩
        dsimp [r] at eq; field_simp [hc] at eq; linear_combination eq-centers
      · rintro hz; obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        have inC : y-μ ∈ C.image (fun x ↦ r*x) := sym.symm ▸ mem_image_of_mem _ hy
        obtain ⟨z,hz,eq⟩ := mem_image.mp inC; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        refine mem_image.mpr ⟨x,hx,?_⟩; dsimp [r] at eq; field_simp [hc] at eq
        linear_combination eq+centers
  have moment (eq : addresses S a b=addresses S c d) n (nz : mom n≠0) : r^n=1 := by
    have h := (equivSet.mp eq).2; have rn : r≠0 := div_ne_zero ha hc
    have z := congrArg (fun T : Finset F ↦ ∑ x ∈ T,x^n) h
    rw [sum_image (fun i _ j _ e ↦ mul_left_cancel₀ rn e)] at z
    simp_rw [mul_pow,← mul_sum] at z
    exact mul_right_cancel₀ nz (show r^n*mom n=1*mom n by simpa only [one_mul] using z)
  refine ⟨equivSet,moment,?_⟩; intro n lo hi eq
  have v := moment eq (n+1) hi; rw [pow_succ,moment eq n lo,one_mul] at v
  have same : a=c := (div_eq_one_iff_eq hc).mp v
  exact ⟨same,add_left_cancel (same ▸ (equivSet.mp eq).1)⟩

end MathlibExt.Combinatorics.AnonymousAffineKeyStabilizer
