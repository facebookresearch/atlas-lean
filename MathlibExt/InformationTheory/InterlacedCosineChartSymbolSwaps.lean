/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Undetectable swaps between nonuniform evaluation keys

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), 2012,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomials on a fixed finite-field chart.
This result instead concerns real nodes and changes of transmitted position labels.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.InterlacedCosineChartSymbolSwaps
open Real Polynomial Finset

/-- **Evaluation key in one bank of cosine nodes.**
For a bank of size $m>0$, start with the midpoints of $m$ equal subintervals of
$[0,\pi]$ and take their cosines. The index $i$ runs from zero through $m-1$.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), 2012,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomials on distinct keys. These keys are
real quadrature nodes rather than elements of the finite field in the book. -/
noncomputable def key {m : ℕ} (i : Fin m) := cos ((2*(i.val:ℝ)+1)/(2*m)*π)

private theorem keys (n : ℕ) :
    Function.Injective (Sum.elim (@key n) (@key (n+1))) := by
  let angle := fun {m : ℕ} (i : Fin m) ↦ (2*(i.val:ℝ)+1)/(2*m)*π
  have frac {m : ℕ} (i : Fin m) : angle i∈Set.Icc 0 π := by
    have hi : (i.val:ℝ)+1≤m := by exact_mod_cast i.isLt
    have pm : 0<(m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    refine ⟨by dsimp [angle]; positivity,?_⟩
    dsimp only [angle]
    exact mul_le_of_le_one_left pi_pos.le ((div_le_one (by positivity)).mpr (by linarith))
  have equal {m l : ℕ} (i : Fin m) (j : Fin l) (eq : key i=key j) :
      (2*i.val+1)*l=(2*j.val+1)*m := by
    have e := injOn_cos (frac i) (frac j) eq
    have a := mul_right_cancel₀ pi_pos.ne' e
    have pm : 0<(m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have pl : 0<(l:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    have h := (div_eq_div_iff (by positivity : 2*(m:ℝ)≠0) (by positivity : 2*(l:ℝ)≠0)).mp a
    exact_mod_cast (show (2*(i.val:ℝ)+1)*l=(2*(j.val:ℝ)+1)*m by linarith only [h])
  have inj {m : ℕ} : Function.Injective (@key m) := by
    intro i j e; have h := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) (equal i j e)
    apply Fin.ext; omega
  refine Sum.elim_injective.mpr ⟨inj,inj,?_⟩
  intro i j e; have eq := equal i j e; rcases le_or_gt j.val i.val with lo|hi
  · have l := Nat.mul_le_mul_right n (show 2*j.val+1≤2*i.val+1 by omega)
    nlinarith only [eq,l]
  · have h := Nat.mul_le_mul_right n (show 2*i.val+3≤2*j.val+1 by omega)
    nlinarith only [eq,h,i.isLt]

private theorem cosSum {m : ℕ} (hm : 0 < m) {k : ℕ} (hk0 : 0 < k) (hk : k < 2 * m) :
    ∑ j : Fin m, cos ((k:ℝ) * ((2*(j.val:ℝ)+1)/(2*m)*π)) = 0 := by
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  set a : ℝ := (k:ℝ)*π/(2*m) with ha
  have hs : sin a ≠ 0 := by
    have hk' : (k:ℝ) < 2*m := by exact_mod_cast hk
    have hk1 : (0:ℝ) < k := by exact_mod_cast hk0
    apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [ha, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have term (j : ℕ) : 2 * sin a * cos ((k:ℝ) * ((2*(j:ℝ)+1)/(2*m)*π)) =
      sin (a*(2*((j+1:ℕ):ℝ))) - sin (a*(2*(j:ℝ))) := by
    have e : (k:ℝ) * ((2*(j:ℝ)+1)/(2*m)*π) = a*(2*j+1) := by rw [ha]; field_simp
    rw [e, two_mul_sin_mul_cos]
    have e1 : a - a*(2*j+1) = -(a*(2*j)) := by ring
    have e2 : a + a*(2*j+1) = a*(2*((j+1:ℕ):ℝ)) := by push_cast; ring
    rw [e1, e2, sin_neg]; ring
  have tot : 2 * sin a * ∑ j : Fin m, cos ((k:ℝ) * ((2*(j.val:ℝ)+1)/(2*m)*π)) = 0 := by
    rw [mul_sum, Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 2 * sin a * cos ((k:ℝ) * ((2*(j:ℝ)+1)/(2*m)*π))) m]
    simp_rw [term]
    rw [sum_range_sub (fun j : ℕ => sin (a*(2*(j:ℝ))))]
    have h2 : a*(2*(m:ℝ)) = k*π := by rw [ha]; field_simp
    simp [h2, sin_nat_mul_pi]
  rcases mul_eq_zero.mp tot with h|h
  · exact absurd h (mul_ne_zero two_ne_zero hs)
  · exact h

private theorem nodeSum {m N : ℕ} (hm : 0 < m) (hN0 : 0 < N) (hN : N ≤ 2 * m) (c : ℕ → ℝ) :
    ∑ j : Fin m, (∑ i ∈ range N, c i • (Polynomial.Chebyshev.chebyshevTSequence ℝ) i).eval (key j)
      = m * c 0 := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N-1, by omega⟩
  simp_rw [eval_finsetSum, eval_smul, smul_eq_mul]
  rw [sum_comm, sum_range_succ']
  have hz : ∀ i ∈ range N, ∑ j : Fin m,
      c (i+1) * ((Polynomial.Chebyshev.chebyshevTSequence ℝ) (i+1)).eval (key j) = 0 := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [← mul_sum]
    have h := cosSum hm (k := i+1) (by omega) (by omega)
    simp only [Polynomial.Chebyshev.chebyshevTSequence, key, Polynomial.Chebyshev.T_real_cos]
    push_cast at h ⊢
    rw [h, mul_zero]
  rw [sum_eq_zero hz, zero_add]
  simp [Polynomial.Chebyshev.chebyshevTSequence]

/-- **Two arbitrarily large interchangeable banks coexist in a polynomial evaluation code.**
Use the $n$- and $(n+1)$-point cosine banks for positive $n$, and evaluate all real
polynomials of degree strictly less than $2n$ on their labelled union. The keys are
distinct. Every pair of within-bank permutations preserves code membership in both
directions. Given one position in each bank, swapping just those two entries of the
linear word of key values produces a non-codeword, so no cross-bank transposition
preserves the code. Equal spacing of the evaluation keys is not assumed.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), 2012,
§5.1.3, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes. The independent
position permutations and the explicit cross-bank obstruction use real keys from two quadrature
rules. -/
theorem swaps (n : ℕ) (hn : 0 < n) :
    let code := fun (u : Fin n → ℝ) (v : Fin (n+1) → ℝ) ↦ ∃ P : ℝ[X], P.degree < 2*n ∧
      (∀ i,P.eval (key i)=u i) ∧ ∀ j,P.eval (key j)=v j
    Function.Injective (Sum.elim (@key n) (@key (n+1))) ∧
      (∀ (u : Fin n → ℝ) (v : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n+1))),
        code (u ∘ σ) (v ∘ τ) ↔ code u v) ∧ code key key ∧
      ∀ (i : Fin n) (j : Fin (n+1)),
        ¬code (Function.update key i (key j)) (Function.update key j (key i)) := by
  classical
  intro code
  have pn : 0<(n:ℝ) := by exact_mod_cast hn
  let I := Fin n ⊕ Fin (n+1); let chart : I → ℝ := Sum.elim key key
  have inj := keys n
  have eq (P : ℝ[X]) (deg : P.degree<2*n) :
      ((n:ℝ)+1)*(∑ i : Fin n,P.eval (key i))=n*(∑ j : Fin (n+1),P.eval (key j)) := by
    have hmem : P ∈ degreeLT ℝ (2*n) := by rwa [mem_degreeLT]
    rw [← Polynomial.Sequence.span_degreeLT (Polynomial.Chebyshev.chebyshevTSequence ℝ) (by simp),
      show Set.Iio (2*n) = ((Finset.range (2*n) : Finset ℕ) : Set ℕ) by simp,
      Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
    obtain ⟨c, rfl⟩ := hmem
    rw [nodeSum hn (by omega) le_rfl c, nodeSum (Nat.succ_pos n) (by omega) (by omega) c]
    push_cast; ring
  have char (u : Fin n → ℝ) (v : Fin (n+1) → ℝ) : code u v ↔
      ((n:ℝ)+1)*(∑ i,u i)=n*(∑ j,v j) := by
    constructor
    · rintro ⟨P,h,hu,hv⟩; simpa only [hu,hv] using eq P h
    · intro ok; let i : Fin n := ⟨0,hn⟩; let j : I := Sum.inl i; let S := univ.erase j
      let w : I → ℝ := Sum.elim u v; let P := Lagrange.interpolate S chart w
      have cnt : S.card=2*n := by simp [S,Fintype.card_sum,I]; omega
      have d := Lagrange.degree_interpolate_lt w (s:=S) inj.injOn
      rw [cnt] at d; push_cast at d; change P.degree<2*n at d
      have fit (z : I) (ne : z≠j) : P.eval (chart z)=w z :=
        Lagrange.eval_interpolate_at_node w inj.injOn (mem_erase.mpr ⟨ne,mem_univ _⟩)
      have right (k : Fin (n+1)) : P.eval (key k)=v k := fit (Sum.inr k) (by simp [j])
      have left (k : Fin n) (ne : k≠i) : P.eval (key k)=u k :=
        fit (Sum.inl k) (fun eq ↦ ne (Sum.inl.inj eq))
      have read := eq P d; simp only [right] at read
      have all : (∑ k : Fin n,P.eval (key k))=∑ k,u k := by
        apply mul_left_cancel₀ (show (n:ℝ)+1≠0 by linarith); exact read.trans ok.symm
      have small := sum_congr (s₁:=univ.erase i) rfl (fun k hk ↦ left k (mem_erase.mp hk).1)
      have r := sum_erase_add univ (fun k : Fin n ↦ P.eval (key k)) (mem_univ i)
      have s := sum_erase_add univ u (mem_univ i); rw [small,all] at r
      refine ⟨P,d,?_,right⟩; intro k; by_cases e : k=i
      · subst k; linarith only [r,s]
      · exact left k e
  have Xmem : code key key := ⟨X,by rw [degree_X]; exact_mod_cast (show 1<2*n by omega),
    fun _ ↦ eval_X,fun _ ↦ eval_X⟩
  refine ⟨inj,?_,Xmem,?_⟩
  · intro u v σ τ; rw [char,char]; change ((n:ℝ)+1)*(∑ i,u (σ i))=n*(∑ j,v (τ j)) ↔ _
    rw [Equiv.sum_comp σ u,Equiv.sum_comp τ v]
  · intro i j sw; have a := (char _ _).mp sw; have b := (char _ _).mp Xmem
    have upd {m : ℕ} (u : Fin m → ℝ) (k : Fin m) (x : ℝ) :
        (∑ j,Function.update u k x j)=(∑ j,u j)+x-u k := by
      rw [sum_update_of_mem (mem_univ k),sdiff_singleton_eq_erase]
      linarith only [sum_erase_add univ u (mem_univ k)]
    rw [upd,upd] at a; have bad : key i=key j := by
      apply sub_eq_zero.mp; apply mul_left_cancel₀ (show 2*(n:ℝ)+1≠0 by linarith)
      linear_combination b-a
    exact (Sum.elim_injective.mp inj).2.2 i j bad

end MathlibExt.InformationTheory.InterlacedCosineChartSymbolSwaps
