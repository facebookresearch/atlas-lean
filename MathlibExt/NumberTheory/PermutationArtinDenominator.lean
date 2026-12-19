/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Artin denominators of finite permutations

The determinant decomposes into square blocks indexed by full permutation orbits. On one
nontrivial orbit the determinant expansion has only two potentially nonzero terms: the
identity permutation and the cycle itself. Singleton orbits contribute the ordinary linear
factor, not an empty product.

## References

* K. S. Kedlaya, *Artin L-functions*, p. 1, determinant definition and permutation example,
  <https://kskedlaya.org/math204c-spr15/artin.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Equiv Equiv.Perm Finset

private def mat {ι R : Type*} [DecidableEq ι] [CommRing R] (σ : Perm ι) (t : R) :=
  (1 : Matrix ι ι R) - t • (Matrix.of fun i j ↦ if i=σ j then (1:R) else 0)
private lemma entry {ι R : Type*} [DecidableEq ι] [CommRing R] (σ : Perm ι) (t : R) (i j : ι) :
    mat σ t i j = (if i=j then 1 else 0) - (if i=σ j then t else 0) := by
  change ((1 : Matrix ι ι R) i j) - t*(if i=σ j then 1 else 0) = _
  rw [Matrix.one_apply]; split <;> simp_all

private lemma one_block {ι R : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [CommRing R]
    (σ : Perm ι) (t : R) (tr : ∀ x y : ι, σ.SameCycle x y) :
    (mat σ t).det = 1-t^Fintype.card ι := by
  classical
  by_cases ho : σ=1
  · subst σ; have hs : Subsingleton ι := ⟨fun x y ↦ (sameCycle_one.mp (tr x y))⟩
    let x := Classical.arbitrary ι
    have : Unique ι := uniqueOfSubsingleton x
    simp [Matrix.det_unique,entry]
  · have move (x : ι) : σ x ≠ x := by
      intro h; apply ho; ext y; exact (tr x y).apply_eq_self_iff.mp h
    let x := Classical.arbitrary ι
    have cyc : σ.IsCycle := ⟨x,move x,fun y _ ↦ tr x y⟩
    have su : σ.support = univ := by ext i; simp [mem_support,move]
    let v (τ : Perm ι) : R := ((sign τ : ℤ):R) * ∏ i, mat σ t (τ i) i
    have onlyTwo {τ : Perm ι} (h : ∀ i, τ i=i ∨ τ i=σ i) : τ=1 ∨ τ=σ := by
      by_cases hτ : τ=1; · exact Or.inl hτ
      obtain ⟨a,ha⟩ : ∃ a, τ a ≠ a := by by_contra! H; exact hτ (Equiv.ext H)
      have H (n : ℕ) : τ ((σ^n) a) = σ ((σ^n) a) := by
        induction n with
        | zero => simpa using (h a).resolve_left ha
        | succ n ih =>
          let b := (σ^n) a
          have hh : τ (σ b) ≠ σ b := fun he ↦ move b (τ.injective (he.trans ih.symm))
          simpa only [pow_succ',Perm.mul_apply] using (h (σ b)).resolve_left hh
      right; ext b; obtain ⟨k,rfl⟩ := (tr a b).exists_nat_pow_eq; exact H k
    have other (τ : Perm ι) (hτ : τ ∉ ({1,σ} : Finset _)) : v τ = 0 := by
      have hn : ¬∀ i, τ i=i ∨ τ i=σ i := fun he ↦ hτ (by simpa using onlyTwo he)
      push Not at hn; obtain ⟨i,h1,h2⟩ := hn
      have h0 : mat σ t (τ i) i=0 := by simp [entry,h1,h2]
      dsimp [v]; rw [prod_eq_zero (f := fun j ↦ mat σ t (τ j) j) (mem_univ i) h0,mul_zero]
    have v1 : v 1=1 := by simp [v,entry,fun i ↦ (move i).symm]
    have vs : v σ = -t^Fintype.card ι := by
      dsimp [v]; rw [cyc.sign,su]
      suffices H : (-1:R)^Fintype.card ι * (-t)^Fintype.card ι = t^Fintype.card ι by
        simpa [entry,move] using H
      rw [show -t=(-1:R)*t by ring,mul_pow]; ring_nf
      rw [Nat.mul_comm, pow_mul]; simp
    rw [det_apply']; change ∑ τ, v τ = _
    rw [← sum_subset (subset_univ ({1,σ} : Finset _)) (fun x _ hx ↦ other x hx),
      sum_pair (Ne.symm ho),v1,vs,sub_eq_add_neg]

open scoped Classical in
/-- **The Artin local denominator of a permutation factors by its cycle lengths.**
Let $\sigma$ permute a finite set and let $P$ send each basis vector $e_j$ to $e_{\sigma(j)}$.
For an indeterminate, or any scalar $T$ in a commutative ring, the determinant of $I-TP$
is the product of $1-T^{|O|}$ over all orbits $O$ of the permutation. A fixed point is an
orbit of size one and contributes $1-T$.

Source: K. S. Kedlaya, *Artin L-functions*, p. 1, determinant definition and permutation
example, <https://kskedlaya.org/math204c-spr15/artin.pdf>. The cycle expansion is derived here;
no ramified Euler factors or global analytic assertions are included. -/
public theorem permutation_artin_denominator {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (σ : Equiv.Perm ι) (t : R) :
    let c := Quotient.mk (Perm.SameCycle.setoid σ)
    (1-t • (Matrix.of fun i j ↦ if i=σ j then (1:R) else 0)).det =
      ∏ o ∈ Finset.univ.image c, (1-t^Nat.card {i // c i=o}) := by
  classical intro c
  let Q := Quotient (Perm.SameCycle.setoid σ)
  let := Fintype.ofFinite Q
  let := LinearOrder.lift' (Fintype.equivFin Q) (Fintype.equivFin Q).injective
  have hs (i : ι) : c (σ i) = c i := Quotient.sound (Perm.SameCycle.rfl.apply_left)
  have block : (mat σ t).BlockTriangular c := by
    intro i j h; rw [entry]; simp [show i ≠ j by rintro rfl; exact h.false,
      show i ≠ σ j by rintro rfl; rw [hs] at h; exact h.false]
  change (mat σ t).det = _; rw [block.det]; apply prod_congr rfl
  intro o ho; obtain ⟨a,-,ha⟩ := mem_image.mp ho
  let S := {i // c i=o}; have : Nonempty S := ⟨⟨a,ha⟩⟩
  have pres (x : ι) : c (σ x)=o ↔ c x=o := by rw [hs]
  let τ : Perm S := σ.subtypePerm pres
  have tr (x y : S) : τ.SameCycle x y := by
    have h : σ.SameCycle x.val y.val := Quotient.exact (x.property.trans y.property.symm)
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have aux (m : ℕ) : ((τ^m) x).val = (σ^m) x.val := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [pow_succ',Perm.mul_apply]; change σ ((τ^m) x).val = _; rw [ih]
    exact ⟨(n:ℤ),by rw [zpow_natCast]; exact Subtype.ext ((aux n).trans hn)⟩
  have he : (mat σ t).toSquareBlock c o = mat τ t := by
    ext i j; change mat σ t i.val j.val = _; simp only [entry]
    have h1 : (i.val=j.val) ↔ i=j := Subtype.ext_iff.symm
    have h2 : (i.val=σ j.val) ↔ i=τ j := by
      change i.val=(τ j).val ↔ i=τ j; exact Subtype.ext_iff.symm
    simp only [h1,h2]
  rw [he,one_block τ t tr,Nat.card_eq_fintype_card]

/-- **The three cubic permutation denominators.**
On three letters the identity, the transposition interchanging the first two letters, and the
cycle moving the first to the second and the second to the third have respective local
denominators $(1-T)^3$, $(1-T)(1-T^2)$ and $1-T^3$. Corollary of `Matrix.det_fin_three`: each
determinant is expanded by that formula.

Source: K. S. Kedlaya, *Artin L-functions*, p. 1, <https://kskedlaya.org/math204c-spr15/artin.pdf>.
The explicit cubic list is derived here. -/
public theorem cubic_permutation_denominators {R : Type*} [CommRing R] (t : R) :
    (!![1-t,0,0;0,1-t,0;0,0,1-t]).det = (1-t)^3 ∧
    (!![1,-t,0;-t,1,0;0,0,1-t]).det = (1-t)*(1-t^2) ∧
    (!![1,0,-t;-t,1,0;0,-t,1]).det = 1-t^3 := by
  refine ⟨?_,?_,?_⟩ <;> simp [Matrix.det_fin_three] <;> ring

end MathlibExt.NumberTheory
