/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Orienting paired bias mixtures with a sparse residue survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent repetitions of a bounded experiment. The
mod-four panel-size schedule and the resulting inverse for latent biases are local.
-/

@[expose] public section

namespace MathlibExt.Probability.QuarterTurnResidueMixtures
open Complex Polynomial Finset

private abbrev pilot (p : ℝ) : ℂ := ⟨1-p,p⟩

/-- **A signed count-residue reading with a hidden coin bias on either side of one half.**
Draw one bias for the whole panel and toss its coin independently $4k+1$ times. Score
one for a success count divisible by four, minus one at residue two, and zero otherwise.
The real part of $(1-p+ip)^{4k+1}$ is the expected score for bias $p$. Reflecting the
bias to $1-p$ replaces that real part by the imaginary part: the single-flip factor
is then $i$ times its conjugate. On the supplied lower-half grid, $a,b$ are respectively
the weights at each site and its reflection. The two contributions are pooled.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies independent repetitions of a random experiment. This
four-residue count readout with a hidden panel bias is local. -/
noncomputable def reading (S : Finset ℝ) (a b : ℝ → ℝ) (k : ℕ) :=
  ∑ p∈S,(a p*((((⟨1-p,p⟩ : ℂ)^4)^k)*(⟨1-p,p⟩ : ℂ)).re +
    b p*((((⟨1-p,p⟩ : ℂ)^4)^k)*(⟨1-p,p⟩ : ℂ)).im)

private theorem separate (S : Finset ℝ) (f c : ℝ → ℂ) (upper : ∀ i ∈ S, 0 < (f i).im)
    (inj : Set.InjOn f S) (zero : ∀ k : ℕ,k < 2*S.card → (∑ i∈S,(c i*f i^k).re)=0) :
    ∀ i∈S,c i=0 := by
  classical
  let g := fun i ↦ (starRingEnd ℂ) (f i); let b := fun i ↦ (starRingEnd ℂ) (c i)
  let T := S.image f ∪ S.image g
  have direct (i) (hi : i∈S) : f i∈T := mem_union_left _ (mem_image_of_mem _ hi)
  have mirror (i) (hi : i∈S) : g i∈T := mem_union_right _ (mem_image_of_mem _ hi)
  have moments (k) (hk : k<2*S.card) : ∑ i∈S,(c i*f i^k+b i*g i^k)=0 := by
    have term (i) : c i*f i^k+b i*g i^k=((2*(c i*f i^k).re:ℝ):ℂ) := by
      rw [←Complex.add_conj]; simp [b,g]
    simp only [term,←ofReal_sum,←mul_sum,zero k hk,mul_zero,ofReal_zero]
  intro i hi; let F := Lagrange.basis T id (f i); let m := 2*S.card
  have card : T.card ≤ m := (card_union_le ..).trans (by
    dsimp [m]; have a := card_image_le (s:=S) (f:=f); have d := card_image_le (s:=S) (f:=g); omega)
  have degree : F.natDegree<m := by
    rw [show F=Lagrange.basis T id (f i) from rfl,Lagrange.natDegree_basis (v:=id) (fun _ _ _ _
        h ↦ h) (direct i hi)]
    have h := card_pos.mpr ⟨_,direct i hi⟩
    omega
  have poly : (∑ j∈S,(c j*F.eval (f j)+b j*F.eval (g j)))=0 := by
    simp only [eval_eq_sum_range' degree,mul_sum,←sum_add_distrib]; rw [sum_comm]; apply sum_eq_zero
    intro k hk
    have fact (j) : c j*(F.coeff k*f j^k)+b j*(F.coeff k*g j^k) =
        F.coeff k*(c j*f j^k+b j*g j^k) := by ring
    simp only [fact,←mul_sum,moments k (mem_range.mp hk),mul_zero]
  have off (j) (hj : j∈S) : f i≠g j := by
    intro e
    have v := congrArg Complex.im e
    change (f i).im= -(f j).im at v
    linarith [upper i hi,upper j hj]
  have evalG (j) (hj : j∈S) : F.eval (g j)=0 := Lagrange.eval_basis_of_ne (v:=id) (off j hj)
      (mirror j hj)
  have self : F.eval (f i)=1 := Lagrange.eval_basis_self (v:=id) (fun _ _ _ _ h ↦ h) (direct i hi)
  rw [sum_eq_single_of_mem i hi (fun j hj ne ↦ by
    have n : f i≠f j := fun e ↦ ne (inj hi hj e).symm
    have eq : F.eval (f j)=0 := Lagrange.eval_basis_of_ne (v:=id) n (direct j hj)
    rw [eq,evalG j hj]; ring)] at poly
  simpa only [self,evalG i hi,mul_zero,add_zero,mul_one] using poly

/-- **One scalar residue survey on sizes one modulo four separates both sides of a bias grid.**
Let $S$ be a finite set strictly between zero and one half. Two possible mixing laws
are supported on the union of this grid and its reflections about one half; zero weights
allow sites missing from either law. Use the signed difference of frequencies of count
residues zero and two, not the whole count distribution. Agreement on panel sizes
$4k+1$ for $0≤k<2|S|$ forces equality of *each* direct weight and each reflected weight.
No report gives their individual frequencies. The linear inverse permits signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent coin repetitions. The finite schedule
resolving opposite biases from a single signed count channel is proved here. -/
theorem identify (S : Finset ℝ) (interior : ∀ p ∈ S, 0 < p ∧ p < 1 / 2) (a b A B : ℝ → ℝ)
    (data : ∀ k : ℕ,k < 2*S.card → reading S a b k=reading S A B k) : ∀ p∈S,a p=A p ∧ b p=B p := by
  classical
  let f := fun p ↦ (pilot p)^4
  let c := fun p ↦ (⟨a p-A p,-(b p-B p)⟩ : ℂ)*pilot p
  have up (p) (hp : p∈S) : 0<(f p).im := by
    obtain ⟨lo,hi⟩ := interior p hp
    have form : (f p).im=4*p*(1-p)*(1-2*p) := by
      simp [f,pilot,pow_succ,Complex.mul_re,Complex.mul_im]
      ring
    rw [form]; exact mul_pos (mul_pos (mul_pos (by norm_num) lo) (by linarith)) (by linarith)
  have inj : Set.InjOn f S := by
    intro p hp q hq eq; have e := congrArg Complex.normSq eq
    simp only [f,map_pow] at e
    have s := (pow_left_inj₀ (normSq_nonneg _) (normSq_nonneg _) (by decide : (4:ℕ)≠0)).mp e
    simp only [normSq_apply,pilot] at s
    have prod : (p-q)*(1-p-q)=0 := by linarith only [s]
    have nz : 0<1-p-q := by linarith [(interior p hp).2,(interior q hq).2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz.ne')
  have moments (k : ℕ) (hk : k<2*S.card) : ∑ i∈S,(c i*f i^k).re=0 := by
    have v := sub_eq_zero.mpr (data k hk); dsimp only [reading] at v; rw [←sum_sub_distrib] at v
    convert v using 1; apply sum_congr rfl; intro i _
    change ((⟨a i-A i,-(b i-B i)⟩ : ℂ)*pilot i*f i^k).re=_
    rw [mul_assoc,mul_comm (pilot i)]; simp only [Complex.mul_re,f,pilot]; ring
  intro i hi; have z := separate S f c up inj moments i hi
  have pn : pilot i≠0 := fun eq ↦ (interior i hi).1.ne' (congrArg Complex.im eq)
  have v := (mul_eq_zero.mp z).resolve_right pn
  have x := congrArg Complex.re v; have y := congrArg Complex.im v
  change a i-A i=0 at x; change -(b i-B i)=0 at y; exact ⟨by linarith,by linarith⟩

end MathlibExt.Probability.QuarterTurnResidueMixtures
