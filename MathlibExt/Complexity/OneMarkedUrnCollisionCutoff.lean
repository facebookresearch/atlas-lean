/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **One marked ticket reverses two-urn collision ordering only in seven-ticket or smaller urns.**
Two independent urns each contain $n\ge2$ tickets, exactly one marked. Compare the entire
ordered mark patterns from $k$ draws per urn, either with replacement in both or without
replacement in both, $2\le k\le n$. The probabilities that the two patterns match never
tie. Depletion gives the larger collision probability precisely at the full horizon for
$n\le7$, or also one tick earlier when $n\le4$. At every horizon for $n\ge8$ fresh draws
have strictly larger collision probability. The regression compares the two mechanisms
by counting mark locations and binary words on either side of the cutoff.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives independent product sampling. The cutoff
for ordered-pattern collisions under depletion versus replacement is derived here. -/
theorem one_marked_urn_collision_cutoff (n : ℕ) (size : 2 ≤ n) :
    let c : ℝ := (((n:ℝ)-1)^2+1)/(n:ℝ)^2
    let F := fun k : ℕ => (((n:ℝ)-k)^2+k)/(n:ℝ)^2
    ∀ k,2≤k → k≤n → F k≠c^k ∧ (c^k<F k ↔ n≤7 ∧ (k=n ∨ (n≤4 ∧ n=k+1))) := by
  intro c F k pk kn
  by_cases small : n≤7
  · dsimp only [F,c]; interval_cases n <;> interval_cases k <;> norm_num at *
  · have nn : 8≤n := by omega
    let N : ℝ := n; have pN : 0<N := by dsimp only [N]; exact_mod_cast (show 0<n by omega)
    have castN : ((n-1:ℕ):ℝ)=N-1 := by simp only [N,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have cform : c=((N-1)^2+1)/N^2 := rfl
    have nz := (sq_pos_of_pos pN).ne'; have pos : 0<c := by rw [cform]; positivity
    have top : c<1 := by
      rw [cform,div_lt_one (sq_pos_of_pos pN)]
      nlinarith only [(show 8≤N by dsimp only [N]; exact_mod_cast nn)]
    have edge : 1<N*c^n := by
      by_cases big : 20≤n
      · let q := 1-1/N; have p20 : 20≤N := by dsimp only [N]; exact_mod_cast big
        have inv : 1/N≤1/20 := (div_le_div_iff₀ pN (by norm_num)).mpr (by linarith only [p20])
        have pq : 0<q := by dsimp only [q]; linarith only [inv]
        have q1 : q<1 := by dsimp only [q]; linarith only [div_pos zero_lt_one pN]
        have rel : q^2≤c := by rw [cform]; dsimp only [q]; field_simp [pN.ne']; nlinarith
        let m := n/2
        have U : (m:ℝ)*2≤N := by
          dsimp only [N]; exact_mod_cast (show m*2≤n by dsimp only [m]; omega)
        have lower : 1/2≤q^m := by
          have h := one_add_mul_le_pow (show -2≤ -(1/N) by linarith only [inv]) m
          change 1/2≤(1-1/N)^m; rw [sub_eq_add_neg]; apply le_trans _ h
          apply (mul_le_mul_iff_left₀ pN).mp; field_simp [pN.ne']; linarith only [U]
        have pqN : q*(q^m)^2≤q^n := by
          rw [←pow_mul,←pow_succ']
          exact (pow_right_strictAnti₀ pq q1).antitone (by dsimp only [m]; omega)
        have s0 : 9/40≤q^n := by
          dsimp only [q] at pqN; nlinarith only [pqN,
            mul_nonneg (show 0≤1-1/N-9/10 by linarith only [inv]) (sq_nonneg (q^m)),
            sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (pow_nonneg pq.le m) |>.mpr lower]
        have base := pow_le_pow_left₀ (sq_nonneg q) rel n
        rw [←pow_mul,mul_comm 2 n,pow_mul] at base
        have s2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤9/40) (pow_nonneg pq.le n)).mpr s0
        nlinarith only [s2,base,mul_nonneg (sub_nonneg.mpr p20) (pow_nonneg pos.le n)]
      · have cap : n≤19 := by omega
        dsimp only [c,N]; interval_cases n <;> norm_num
    have step j (lo : 0<j) (hi : j+3≤n) : F (j+1)<c*F j := by
      have L : (j:ℝ)+3≤N := by dsimp only [N]; exact_mod_cast hi
      have J : 0<(j:ℝ) := by exact_mod_cast lo
      have d : (N-1)*j<N^2-3*N+1 := by
        nlinarith only [mul_nonneg (show 0≤N-1 by linarith only [L,J])
          (show 0≤N-j-3 by linarith only [L]),L,J]
      rw [cform]; dsimp only [F]; change (((N:ℝ)-(j+1:ℕ))^2+(j+1:ℕ))/N^2 < _
      push_cast; field_simp [nz]; nlinarith only [mul_pos J (sub_pos.mpr d)]
    have prefixLt j (p : 2≤j) (h : j+2≤n) : F j<c^j := by
      have first : F 1=c := by rw [cform]; simp [F,N]
      induction j,p using Nat.le_induction with
      | base =>
        have e := step 1 (by decide) (by omega); rw [first] at e; simpa only [pow_two] using e
      | succ i pi ih =>
        rw [pow_succ']
        exact (step i (by omega) (by omega)).trans (mul_lt_mul_of_pos_left (ih (by omega)) pos)
    have strict : F k<c^k := by
      by_cases mid : k+2≤n; · exact prefixLt _ pk mid
      have value : F k=1/N := by
        dsimp only [F]; rcases (show k=n ∨ n=k+1 by omega) with rfl|e
        · change ((N-N)^2+N)/N^2=1/N; field_simp [pN.ne']; ring
        · have h : N=(k:ℝ)+1 := by dsimp only [N]; exact_mod_cast e
          change ((N-k)^2+k)/N^2=1/N; field_simp [pN.ne']; rw [h]; ring
      rw [value]
      have v : 1/N<c^n := (div_lt_iff₀ pN).mpr (by linarith only [edge,mul_comm N (c^n)])
      exact v.trans_le ((pow_right_strictAnti₀ pos top).antitone kn)
    exact ⟨strict.ne,iff_of_false (not_lt_of_ge strict.le) (by omega)⟩

end MathlibExt.Probability
