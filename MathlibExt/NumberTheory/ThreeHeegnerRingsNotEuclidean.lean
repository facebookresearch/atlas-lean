/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.RingTheory.UniversalSideDivisor
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Three Heegner integer rings admitting no Euclidean division function

## References

* K. Buzzard, [*Integers in quadratic fields; EDs and PIDs*](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/Euclidean_domains_and_integers_of_number_fields.pdf),
  p. 1, imaginary quadratic fields.
-/

namespace MetaMathlibExt
open Matrix Ideal NumberField
open scoped NumberField Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (D : ℤ) (hD : 0 < D) (θ : K) (hθ : θ ^ 2 = -(D : K)) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2+D*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    have hh : (r:K)^2+(D:K)*(s:K)^2=0 := by
      have hr : (r:K) = -(s:K)*θ := by linear_combination h
      rw [hr]; linear_combination (s:K)^2*hθ
    have H : r^2+(D:ℚ)*s^2=0 := by exact_mod_cast hh
    have hpos : (0:ℚ)<D := by exact_mod_cast hD
    have hs : s=0 := by by_contra! hn; nlinarith [mul_pos hpos (sq_pos_of_ne_zero hn),sq_nonneg r]
    rw [hs] at H; exact ⟨by nlinarith,hs⟩
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,-(D:ℚ)*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def,eq_ratCast]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · ring
    · linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

private lemma small {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (D : ℤ) (hD : D = 43 ∨ D = 67 ∨ D = 163) (θ : K) (hθ : θ ^ 2 = -(D : K))
    (u : 𝓞 K) (hn : (Algebra.norm ℤ u).natAbs < 4) : u=0 ∨ u=1 ∨ u= -1 := by
  have sf : Squarefree (-D) := by
    rcases hD with rfl|rfl|rfl <;> apply Int.squarefree_natAbs.mp <;> decide +kernel
  have hd : (-D)%4=1 := by omega
  obtain ⟨a,b,hu⟩ := (mem_integralClosure_iff_of_sq_eq hK (m := -D) (by simpa using hθ) sf
    (by omega) (u:K)).mp u.property
  rw [ite_eq_left hd] at hu
  have he : (u:K)=(((2*a+b:ℤ):ℚ)/2:ℚ)+(((b:ℚ)/2:ℚ):K)*θ := by
    rw [hu]; push_cast; ring
  have HH := Algebra.coe_norm_int u; rw [he,coord_norm hK D (by omega) θ hθ] at HH
  have H : 4*Algebra.norm ℤ u=(2*a+b)^2+D*b^2 := by
    apply Int.cast_injective (α := ℚ); push_cast at HH ⊢; linear_combination 4*HH
  have hlt : Algebra.norm ℤ u ≤ 3 := by have := Int.le_natAbs (a := Algebra.norm ℤ u); omega
  have hb : b=0 := by
    by_contra! hh; have h₁ : 1 ≤ b^2 := sq_pos_of_ne_zero hh
    nlinarith [sq_nonneg (2*a+b),mul_nonneg (show 0≤D-43 by omega) (sq_nonneg b)]
  subst b; simp only [Int.cast_zero,zero_mul,add_zero] at hu
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! hh
    · nlinarith [mul_nonneg (by omega : 0 ≤ -a-2) (by omega : 0 ≤ -a+2)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ a-2) (by omega : 0 ≤ a+2)]
  obtain ⟨hl,hr⟩ := ha; interval_cases a
  · exact Or.inr (Or.inr (RingOfIntegers.ext (by simpa using hu)))
  · exact Or.inl (RingOfIntegers.ext (by simpa using hu))
  · exact Or.inr (Or.inl (RingOfIntegers.ext (by simpa using hu)))

/-- **Three Heegner integer rings have no Euclidean division function.**
Let $D$ be $43$, $67$, or $163$, let $K=\mathbb Q(\sqrt{-D})$, and let $R$ be its full ring of
integers. Its units are precisely $\pm1$; for every nonzero nonunit $b$, the principal quotient
$R/(b)$ has at least four elements. Consequently there is no natural-valued function on the
nonzero elements giving Euclidean division, whether or not the function depends on the norm.

Source: K. Buzzard, [*Integers in quadratic fields; EDs and PIDs*](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/Euclidean_domains_and_integers_of_number_fields.pdf),
p. 1, imaginary quadratic fields. The quotient lower bound is derived here from the norm form. -/
public theorem three_heegner_rings_not_euclidean {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (D : ℤ) (hD : D = 43 ∨ D = 67 ∨ D = 163)
    (θ : K) (hθ : θ ^ 2 = -(D : K)) :
    (∀ a : 𝓞 K, IsUnit a ↔ a=1 ∨ a= -1) ∧
    (∀ b : 𝓞 K, b≠0 → ¬IsUnit b → 4 ≤ Nat.card (𝓞 K ⧸ span {b})) ∧
    ¬∃ f : {a : 𝓞 K // a≠0} → ℕ, ∀ x b : 𝓞 K, ∀ hb : b≠0,
      ∃ q r : 𝓞 K, x=b*q+r ∧ ∀ hr : r≠0, f ⟨r,hr⟩<f ⟨b,hb⟩ := by
  have H := small hK D hD θ hθ
  have hu (a : 𝓞 K) : IsUnit a ↔ a=1 ∨ a= -1 := by
    constructor
    · intro ha; have h := ha.map (Algebra.norm ℤ)
      have hn : (Algebra.norm ℤ a).natAbs < 4 := by
        rcases Int.isUnit_iff.mp h with h|h <;> rw [h] <;> decide
      exact (H a hn).resolve_left ha.ne_zero
    · rintro (rfl|rfl) <;> simp
  have hc (b : 𝓞 K) (hn : b≠0) (hnu : ¬IsUnit b) : 4 ≤ Nat.card (𝓞 K ⧸ span {b}) := by
    rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply,absNorm_span_singleton]; by_contra! h
    exact hnu ((hu b).2 ((H b h).resolve_left hn))
  refine ⟨hu,hc,?_⟩; rintro ⟨f,hf⟩
  obtain ⟨⟨b,hn,hn',hb⟩,_⟩ :=
    MathlibExt.RingTheory.exists_universal_side_divisor_of_euclidean_function
      (RingOfIntegers.not_isField K) f hf
  let I := span ({b} : Set (𝓞 K)); let π := Ideal.Quotient.mk I
  let g : Fin 3 → 𝓞 K ⧸ I := ![π 0,π 1,π (-1)]
  have hg : Function.Surjective g := by
    intro y; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u,h,hd⟩ := hb x; have he : π x=π u := Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hd)
    rcases h with rfl|h
    · exact ⟨0,he.symm⟩
    · rcases (hu _).mp h with rfl|rfl
      · exact ⟨1,he.symm⟩
      · exact ⟨2,he.symm⟩
  have h3 := Nat.card_le_card_of_surjective g hg; rw [Nat.card_fin] at h3
  have h4 := hc b hn hn'; change 4 ≤ Nat.card (𝓞 K ⧸ I) at h4; omega

end MetaMathlibExt
