/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Maximal occupation spread with an odd traversal surplus

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies observations on a walk through a graph. The fixed-range
tour and its integer occupation optimum are local.
-/

@[expose] public section

namespace MathlibExt.Probability.OddSurplusWalkOccupation

/-- **Scaled spatial variance of a path tour with extra edge traversals.**
Number the path edges from zero through $h$. Each edge is crossed once in each direction,
plus one crossing each way for every occurrence among the $t$ surplus indices $a_i$.
Write $N=h+1+t$. At a uniform visit, the location is an equiprobable endpoint of a sampled
edge, weighted by its traversal count. This integer is $4N^2$ times the location variance:
the edge midpoint has doubled centered coordinate $2j-h$, and the endpoint choice adds one
to the variance of the doubled coordinate. The mandatory midpoints have centered sum zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies visits along a graph walk. This finite occupation
statistic is defined here. -/
def spread (h t : ℕ) (a : ℕ → ℕ) : ℤ :=
  let N : ℤ := h + 1 + t
  N * (N + (∑ j ∈ Finset.range (h+1), (2*(j:ℤ)-h)^2) +
    ∑ i ∈ Finset.range t, (2*(a i:ℤ)-h)^2) - (∑ i ∈ Finset.range t, (2*(a i:ℤ)-h))^2

private theorem endpoint (h k : ℕ) (hh : 2 ≤ h) (a : ℕ → ℕ)
    (both : ∀ i < 2 * k + 1, a i = 0 ∨ a i = h) :
    let z := ∑ i ∈ Finset.range (2*k+1), if a i = h then (1:ℤ) else 0
    let S := ∑ i ∈ Finset.range (2*k+1), (2*(a i:ℤ)-h)
    (h:ℤ)^2 ≤ S^2 ∧ (S^2 = (h:ℤ)^2 ↔ z = k ∨ z = k+1) := by
  dsimp only
  let L := Finset.range (2*k+1)
  let z := ∑ i ∈ L, if a i = h then (1:ℤ) else 0
  have total : ∑ i ∈ L, (2*(a i:ℤ)-h) = (2*z-(2*(k:ℤ)+1))*h := by
    calc
      _ = ∑ i ∈ L, ((if a i = h then 1 else 0)*(2*(h:ℤ)) - h) := by
        apply Finset.sum_congr rfl; intro i hi
        rcases both i (Finset.mem_range.mp hi) with e | e
        · simp [e,show 0 ≠ h by omega]
        · simp [e]
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.sum_mul]; simp [L,z]; ring
  change (h:ℤ)^2 ≤ (∑ i ∈ L, (2*(a i:ℤ)-h))^2 ∧ _
  rw [total]; change _ ∧ (((2*z-(2*(k:ℤ)+1))*h)^2 = (h:ℤ)^2 ↔ z = k ∨ z = k+1)
  have hp : 0 < (h:ℤ)^2 := by
    have hpos : 0 < (h:ℤ) := by exact_mod_cast (by omega : 0 < h)
    exact pow_pos hpos _
  let d := 2*z-(2*(k:ℤ)+1)
  have dz : d ≤ -1 ∨ 1 ≤ d := by dsimp [d]; omega
  have one : 1 ≤ d^2 := by rcases dz with l | l <;> nlinarith [sq_nonneg (d+1),sq_nonneg (d-1)]
  have sqone : d^2 = 1 ↔ z = k ∨ z = k+1 := by
    constructor
    · intro e; have ab : (d-1)*(d+1)=0 := by nlinarith
      rcases mul_eq_zero.mp ab with u | u <;> dsimp [d] at u <;> omega
    · rintro (e|e) <;> dsimp [d] <;> rw [e] <;> ring
  change _ ≤ (d*h)^2 ∧ ((d*h)^2 = _ ↔ _); rw [mul_pow]
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr one) hp.le], ?_⟩
  constructor
  · intro e
    apply sqone.mp
    nlinarith [mul_eq_zero.mp (show (d^2-1)*(h:ℤ)^2=0 by linarith only [e]) |>.resolve_right hp.ne']
  · intro e; rw [sqone.mpr e,one_mul]

/-- **An odd surplus maximizes spread only at the two extreme edges.**
Assume $h≥2$ and $t=2k+1$ extra traversals in each direction, each assigned an edge
between zero and $h$. The greatest scaled spatial variance is obtained by putting all
extras on the extreme edges, with $k$ at one end and $k+1$ at the other. Precisely those
inventories attain the displayed bound, including when $k=0$. Edge order is unrestricted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan bounds the probability of missing a set on an expander. The
fixed-range integer extremum is proved here. -/
theorem extreme (h k : ℕ) (hh : 2 ≤ h) (a : ℕ → ℕ) (valid : ∀ i < 2 * k + 1, a i ≤ h) :
    let t := 2*k+1; let N : ℤ := h + 1 + t
    let V := N*(N + (∑ j ∈ Finset.range (h+1), (2*(j:ℤ)-h)^2) + (t:ℤ)*h^2) - (h:ℤ)^2
    spread h t a ≤ V ∧ (spread h t a = V ↔
      (∀ i < t, a i = 0 ∨ a i = h) ∧
      let high := ∑ i ∈ Finset.range t, if a i = h then (1:ℤ) else 0
      high = k ∨ high = k+1) := by
  dsimp only
  let L := Finset.range (2*k+1)
  let D (i : ℕ) := (a i:ℤ)*(h-(a i:ℤ))
  let S := ∑ i ∈ L, (2*(a i:ℤ)-h)
  let N : ℤ := h + 1 + (2*k+1:ℕ)
  have npos : (h:ℤ)+1 ≤ N := by dsimp [N]; omega
  have nn (i) (hi : i ∈ L) : 0 ≤ D i := by
    have e : (a i:ℤ) ≤ h := by exact_mod_cast valid i (Finset.mem_range.mp hi)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr e)
  have ident : ∑ i ∈ L, (2*(a i:ℤ)-h)^2 = ((2*k+1:ℕ):ℤ)*h^2 - 4*∑ i ∈ L,D i := by
    calc
      _ = ∑ i ∈ L, ((h:ℤ)^2 - 4*D i) := by
        apply Finset.sum_congr rfl; intro i _; dsimp [D]; ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum]; simp [L]
  let base := ∑ j ∈ Finset.range (h+1), (2*(j:ℤ)-h)^2
  let W := N*(N+base+((2*k+1:ℕ):ℤ)*h^2)
  have stat : spread h (2*k+1) a = W - 4*N*(∑ i ∈ L,D i) - S^2 := by
    unfold spread; change N*(N+base+_) - S^2 = _; rw [ident]; dsimp [W]; ring
  rw [stat]; change _ ≤ W-(h:ℤ)^2 ∧ (_ = W-(h:ℤ)^2 ↔ _)
  by_cases ends : ∀ i < 2*k+1, a i = 0 ∨ a i = h
  · have de : ∑ i ∈ L,D i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases ends i (Finset.mem_range.mp hi) with e | e <;> simp [D,e]
    rw [de,mul_zero,sub_zero]; obtain ⟨lo,crit⟩ := endpoint h k hh a ends
    change (h:ℤ)^2 ≤ S^2 at lo
    exact ⟨by linarith,⟨fun e ↦ ⟨ends,crit.1 (by change S^2 = _; linarith)⟩,
      fun e ↦ by have he := crit.2 e.2; change S^2 = _ at he; linarith⟩⟩
  · obtain ⟨i,hi,ne,nh⟩ := (show ∃ i < 2*k+1, a i ≠ 0 ∧ a i ≠ h by simpa using ends)
    have lg : (1:ℤ) ≤ a i := by omega
    have rg : (a i:ℤ)+1 ≤ h := by have := valid i hi; omega
    have big : (h:ℤ)-1 ≤ D i := by
      dsimp [D]
      nlinarith [mul_nonneg (by omega : 0 ≤ (a i:ℤ)-1) (by omega : 0 ≤ (h:ℤ)-1-a i)]
    have bound := big.trans (Finset.single_le_sum nn (Finset.mem_range.mpr hi : i ∈ L))
    have h2 : 2 ≤ (h:ℤ) := by exact_mod_cast hh
    have z : (h:ℤ)^2 < 4*N*(∑ i ∈ L,D i) := by
      nlinarith [mul_nonneg (by omega : 0 ≤ N-(h+1)) (by omega : 0 ≤ (h:ℤ)-1),
        mul_nonneg (by omega : 0 ≤ N) (sub_nonneg.mpr bound),sq_nonneg ((h:ℤ)-2)]
    have strict : W - 4*N*(∑ i ∈ L,D i) - S^2 < W - (h:ℤ)^2 := by
      nlinarith [sq_nonneg S]
    exact ⟨strict.le, ⟨fun e ↦ (strict.ne e).elim, fun e ↦ (ends e.1).elim⟩⟩

end MathlibExt.Probability.OddSurplusWalkOccupation
