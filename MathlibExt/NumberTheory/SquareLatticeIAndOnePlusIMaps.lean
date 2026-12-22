/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two Gaussian multiplication maps on the square complex torus -/

namespace MetaMathlibExt
open Complex

private abbrev L := GaussianInt.toComplex.toAddMonoidHom.range
private noncomputable abbrev q := QuotientAddGroup.mk' L

private noncomputable def mult (g : GaussianInt) : ℂ ⧸ L →+ ℂ ⧸ L :=
  QuotientAddGroup.map L L (AddMonoidHom.mulLeft (g : ℂ)) (by
    rintro z ⟨w,rfl⟩; exact ⟨g*w,GaussianInt.toComplex_mul g w⟩)

private lemma rep (g : GaussianInt) (z : ℂ) : mult g (q z) = q ((g : ℂ) * z) := rfl

private lemma core (Λ : AddSubgroup ℂ) (hΛ : Λ = GaussianInt.toComplex.toAddMonoidHom.range) :
    let π := QuotientAddGroup.mk' Λ
    ∃ (f : (ℂ ⧸ Λ) ≃+ (ℂ ⧸ Λ)) (g : (ℂ ⧸ Λ) →+ (ℂ ⧸ Λ)),
      (∀ z : ℂ, f (π z) = π (I * z)) ∧ (∀ z : ℂ, g (π z) = π ((1 + I) * z)) ∧
      Function.Surjective g ∧ π ((1 + I) / 2) ≠ 0 ∧
      ∀ u, g u = 0 ↔ u = 0 ∨ u = π ((1 + I) / 2) := by
  subst hΛ
  let i : GaussianInt := ⟨0,1⟩
  let t : GaussianInt := ⟨1,1⟩
  have ei : (i : ℂ)=I := by simp [i,GaussianInt.toComplex_def']
  have et : (t : ℂ)=1+I := by simp [t,GaussianInt.toComplex_def']
  have nz : (1:ℂ)+I≠0 := by intro H; have := congrArg Complex.re H; norm_num at this
  have sur (g : GaussianInt) (hg : (g:ℂ)≠0) : Function.Surjective (mult g) := by
    intro u; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective L u
    exact ⟨q (z/g),by rw [rep,mul_comm,div_mul_cancel₀ _ hg]⟩
  have inv (z : ℂ ⧸ L) : mult (-i) (mult i z) = z := by
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective L z; rw [rep,rep,GaussianInt.toComplex_neg,ei]
    congr 1; linear_combination -v*I_sq
  let f := AddEquiv.ofBijective (mult i) ⟨Function.LeftInverse.injective inv,sur i (ei ▸ I_ne_zero)⟩
  refine ⟨f,mult t,fun z ↦ by change mult i (q z)=_; rw [rep,ei],fun z ↦ by rw [rep,et],
    sur t (et ▸ nz),?_,?_⟩
  · intro H
    obtain ⟨⟨a,b⟩,h⟩ := (QuotientAddGroup.eq_zero_iff _).mp H
    change GaussianInt.toComplex ⟨a,b⟩ = (1+I)/2 at h
    have A := congrArg Complex.re h; rw [GaussianInt.re_toComplex] at A; norm_num at A
    have B : (2:ℤ)*a=1 := by exact_mod_cast (show (2:ℝ)*a=1 by linarith)
    omega
  · intro u; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective L u
    change mult t (q z)=0 ↔ q z=0 ∨ q z=q ((1+I)/2)
    rw [rep,et]; constructor
    · intro H; obtain ⟨⟨a,b⟩,E⟩ := (QuotientAddGroup.eq_zero_iff _).mp H
      change GaussianInt.toComplex ⟨a,b⟩=(1+I)*z at E
      have A : (a:ℝ)=z.re-z.im := by
        simpa [GaussianInt.toComplex_def₂,Complex.mul_re] using congrArg Complex.re E
      have B : (b:ℝ)=z.im+z.re := by
        simpa [GaussianInt.toComplex_def₂,Complex.mul_im,add_comm] using congrArg Complex.im E
      let x := (a+b)/2; let y := (b-a)/2; let r := (a+b)%2
      have X : 2*x+r=a+b := by dsimp [x,r]; omega
      have Y : 2*y+r=b-a := by dsimp [y,r]; omega
      rcases (show r=0 ∨ r=1 by dsimp [r]; omega) with R|R
      · left; apply (QuotientAddGroup.eq_zero_iff _).mpr; refine ⟨⟨x,y⟩,?_⟩
        change GaussianInt.toComplex ⟨x,y⟩=z; apply Complex.ext
        all_goals simp only [GaussianInt.re_toComplex,GaussianInt.im_toComplex]
        all_goals rw [R,add_zero] at X Y
        all_goals first | linarith [show (2:ℝ)*x=a+b by exact_mod_cast X] |
          linarith [show (2:ℝ)*y=b-a by exact_mod_cast Y]
      · right; apply QuotientAddGroup.eq_iff_sub_mem.mpr; refine ⟨⟨x,y⟩,?_⟩
        change GaussianInt.toComplex ⟨x,y⟩=z-(1+I)/2; apply Complex.ext
        all_goals simp only [GaussianInt.re_toComplex,GaussianInt.im_toComplex,sub_re,sub_im,
          div_ofNat_re,div_ofNat_im,add_re,add_im,one_re,one_im,I_re,I_im,add_zero,zero_add]
        all_goals rw [R] at X Y
        all_goals first | linarith [show (2:ℝ)*x+1=a+b by exact_mod_cast X] |
          linarith [show (2:ℝ)*y+1=b-a by exact_mod_cast Y]
    · rintro (H|H)
      · rw [← et,← rep,H,map_zero]
      · rw [← et,← rep,H,rep,et]; apply (QuotientAddGroup.eq_zero_iff _).mpr
        refine ⟨i,?_⟩; change (i:ℂ)=(1+I)*((1+I)/2); rw [ei]; linear_combination -I_sq/2

/-- **The square period lattice is the image of the Gaussian integers.** The lattice of the
square period pair $(1, i)$, viewed as an additive subgroup of $\mathbb C$, equals the image of
the Gaussian integers $\mathbb Z[i]$ in $\mathbb C$. -/
public theorem square_lattice_toAddSubgroup_eq_range :
    PeriodPair.square.lattice.toAddSubgroup = GaussianInt.toComplex.toAddMonoidHom.range := by
  ext z
  simp only [Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice, PeriodPair.square_ω₁,
    PeriodPair.square_ω₂, AddMonoidHom.mem_range, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨⟨m, n⟩, by simp [GaussianInt.toComplex_def']⟩
  · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, by simp [GaussianInt.toComplex_def']⟩

/-- **Gaussian multiplication on the square complex torus.**
Let $\Lambda = \mathbb Z+i\mathbb Z$ be the lattice of the square period pair $(1, i)$ and
$\pi : \mathbb C \to \mathbb C/\Lambda$ the quotient map. Multiplication by $i$ induces an
additive automorphism $f$ of $\mathbb C/\Lambda$ with $f(\pi(z)) = \pi(iz)$, and multiplication
by $1+i$ induces a surjective additive endomorphism $g$ with $g(\pi(z)) = \pi((1+i)z)$. The class
$\pi((1+i)/2)$ is nonzero, and $g(u) = 0$ exactly when $u = 0$ or $u = \pi((1+i)/2)$.

Source: F. Lemmermeyer,
[*Elliptic Curves*, Lecture 19](http://www.fen.bilkent.edu.tr/~franz/ta/ta19.pdf), §2.1, p. 2,
gives the automorphism and the isogeny. The kernel enumeration is derived here. -/
public theorem square_lattice_i_and_one_plus_i_maps :
    let Λ := PeriodPair.square.lattice
    let π := Λ.mkQ
    ∃ (f : (ℂ ⧸ Λ) ≃+ (ℂ ⧸ Λ)) (g : (ℂ ⧸ Λ) →+ (ℂ ⧸ Λ)),
      (∀ z : ℂ, f (π z) = π (I * z)) ∧ (∀ z : ℂ, g (π z) = π ((1 + I) * z)) ∧
      Function.Surjective g ∧ π ((1 + I) / 2) ≠ 0 ∧
      ∀ u, g u = 0 ↔ u = 0 ∨ u = π ((1 + I) / 2) :=
  core _ square_lattice_toAddSubgroup_eq_range

end MetaMathlibExt
