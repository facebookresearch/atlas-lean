/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Randomized call quotas for two one-sided certificates

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §2.2.3, Theorem 2.21,
p. 22. Vadhan treats error reduction by independent repetition. This allocation randomizes the whole
count before the certificate race, rather than choosing a test by an independent coin at each step.
-/

@[expose] public section

namespace MathlibExt.Probability.AdjacentQuotaCertificateLottery

private def cost (r s : ℝ) (N k i : ℕ) :=
  (1-s)*s^(N-(k+1))*r^i + (1-r)*r^k*s^(N-i)

private theorem step {r s : ℝ} {N k i : ℕ} (hi : i < N) :
    cost r s N k (i+1) - cost r s N k i = (1-r)*(1-s)*
      (r^k*s^(N-(i+1)) - r^i*s^(N-(k+1))) := by
  unfold cost
  have p : s^(N-i) = s^(N-(i+1))*s := by rw [← pow_succ]; congr 1; omega
  rw [p,pow_succ r i]; ring

private theorem envelope {r s : ℝ} (hr : r ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1)
    {N k : ℕ} (hk : k < N) : ∀ i ≤ N, cost r s N k k ≤ cost r s N k i ∧
      (cost r s N k i = cost r s N k k ↔ i = k ∨ i = k+1) := by
  let c := cost r s N k
  have same : c (k+1) = c k := by
    have h := step (r := r) (s := s) (k := k) hk; change c (k+1) - c k = _ at h; linarith
  have down (i : ℕ) (h : i < k) : c (i+1) < c i := by
    have a := pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 h
    have b := pow_lt_pow_right_of_lt_one₀ hs.1 hs.2 (show N-(k+1) < N-(i+1) by omega)
    have p := mul_lt_mul_of_pos_right a (pow_pos hs.1 (N-(i+1)))
    have q := mul_lt_mul_of_pos_left b (pow_pos hr.1 i)
    have st := step (r := r) (s := s) (k := k) (show i < N by omega)
    have sign := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hs.2))
      (sub_neg.mpr (p.trans q))
    change c (i+1) - c i = _ at st; linarith
  have up (i : ℕ) (h : k < i) (hn : i < N) : c i < c (i+1) := by
    have a := pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 h
    have b := pow_lt_pow_right_of_lt_one₀ hs.1 hs.2 (show N-(i+1) < N-(k+1) by omega)
    have p := mul_lt_mul_of_pos_right a (pow_pos hs.1 (N-(k+1)))
    have q := mul_lt_mul_of_pos_left b (pow_pos hr.1 k)
    have st := step (r := r) (s := s) (k := k) hn
    have sign := mul_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hs.2))
      (sub_pos.mpr (p.trans q))
    change c (i+1) - c i = _ at st; linarith
  have left (j : ℕ) (hj : j ≤ k) : ∀ i < j, c j < c i := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro i hi; have d := down j (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact d.trans (ih (by omega) i lt)
      · exact d
  have right (j : ℕ) (hj : j ≤ N) : k+1 < j → c (k+1) < c j := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro lt; have u := up j (by omega) (by omega)
      rcases eq_or_lt_of_le (show k+1 ≤ j by omega) with eq | lt
      · simpa only [eq] using u
      · exact (ih (by omega) lt).trans u
  intro i hi; change c k ≤ c i ∧ (c i = c k ↔ _)
  rcases lt_trichotomy i k with a | rfl | a
  · have z := left k le_rfl i a; exact ⟨z.le,⟨fun h ↦ by linarith,fun h ↦ by omega⟩⟩
  · simp
  · by_cases eq : i=k+1
    · subst i; simp [same]
    · have z := right i hi (by omega); rw [same] at z
      exact ⟨z.le,⟨fun h ↦ by linarith,fun h ↦ by omega⟩⟩

/-- **Only two adjacent interior quotas attain the minimax abstention risk.**
At horizon $N$ use $i$ calls of the first test and $N-i$ of the second. In their
respective active cases the miss risks are $r^i$ and $s^{N-i}$, with $0<r,s<1$.
Assume $k+1<N$ and a strict crossing from the first risk being larger at $k$
to the second being larger at $k+1$. The displayed lottery uses the lower quota with
probability $t$, lies strictly between the two pure allocations and equalizes risks.
For any finite lottery with nonnegative weights totaling one and counts at most $N$,
the worse mean risk is at least that common value. Equality requires and is guaranteed
by equal mean risks and support on the two stated counts.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §2.2.3, Theorem 2.21,
p. 22. Vadhan discusses repetition for decision error. Whole-schedule lotteries and the extremal
support are studied here. -/
theorem adjacent {r s : ℝ} (hr : r ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1)
    (N k : ℕ) (hk : k + 1 < N)
    (left : s ^ (N - k) < r ^ k) (right : r ^ (k + 1) < s ^ (N - (k + 1))) :
    let a := r^k; let b := s^(N-k); let d := r^(k+1); let e := s^(N-(k+1))
    let t := (e-d)/((a-b)+(e-d)); let V := t*a+(1-t)*d
    0 < t ∧ t < 1 ∧ V = t*b+(1-t)*e ∧
      ∀ {I : Type} [Fintype I] (w : I → ℝ) (n : I → ℕ), (∀ i,0 ≤ w i) →
        (∑ i,w i) = 1 → (∀ i,n i ≤ N) →
        let x := ∑ i,w i*r^(n i); let y := ∑ i,w i*s^(N-n i)
        V ≤ max x y ∧ (max x y = V ↔ x = y ∧ ∀ i,0 < w i → n i = k ∨ n i = k+1) := by
  dsimp only
  let a := r^k; let b := s^(N-k); let d := r^(k+1); let e := s^(N-(k+1))
  let t := (e-d)/((a-b)+(e-d)); let V := t*a+(1-t)*d
  have hd : 0 < (a-b)+(e-d) := by change _ < r^k-s^(N-k)+(s^(N-(k+1))-r^(k+1)); linarith
  have tpos : 0 < t := div_pos (sub_pos.mpr right) hd
  have tlt : t < 1 := (div_lt_one hd).2 (by change _ < (r^k-s^(N-k))+_; linarith)
  have tie : V = t*b+(1-t)*e := by dsimp [V,t]; field_simp [hd.ne']; ring
  refine ⟨tpos,tlt,tie,?_⟩; intro I inst w n hw sumw nN
  let x := ∑ i, w i * r^(n i); let y := ∑ i, w i * s^(N-n i)
  let U := (1-s)*s^(N-(k+1)); let W := (1-r)*r^k
  have pu : 0 < U := mul_pos (sub_pos.mpr hs.2) (pow_pos hs.1 _)
  have pw : 0 < W := mul_pos (sub_pos.mpr hr.2) (pow_pos hr.1 _)
  have env := envelope hr hs (show k<N by omega)
  have edge : cost r s N k (k+1) = cost r s N k k := ((env _ (by omega)).2).2 (Or.inr rfl)
  have cert : (U+W)*V = cost r s N k k := by
    have E : U*d + W*e = U*a + W*b := edge
    calc
      _ = U*(t*a+(1-t)*d)+W*(t*b+(1-t)*e) := by rw [← tie]; dsimp [V]; ring
      _ = t*(U*a+W*b)+(1-t)*(U*d+W*e) := by ring
      _ = _ := by rw [E]; change _ = U*a + W*b; ring
  have sumgap : ∑ i,w i*(cost r s N k (n i)-cost r s N k k) = U*x+W*y-(U+W)*V := by
    calc
      _ = ∑ i,(U*(w i*r^(n i))+W*(w i*s^(N-n i))-cost r s N k k*w i) := by
        apply Finset.sum_congr rfl; intro i _; unfold cost U W; ring
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,← Finset.mul_sum,sumw,cert]; dsimp [x,y]; ring
  have nn (i : I) : 0 ≤ w i*(cost r s N k (n i)-cost r s N k k) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (env _ (nN i)).1)
  have lower := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ nn i)
  rw [sumgap] at lower
  change V ≤ max x y ∧ (max x y = V ↔ _)
  have lx := mul_le_mul_of_nonneg_left (le_max_left x y) pu.le
  have ly := mul_le_mul_of_nonneg_left (le_max_right x y) pw.le
  constructor
  · by_contra! h
    nlinarith [mul_pos (add_pos pu pw) (sub_pos.mpr h)]
  · constructor
    · intro emax
      have mx : x ≤ V := emax ▸ le_max_left x y
      have my : y ≤ V := emax ▸ le_max_right x y
      have xx : x = V := by
        by_contra he
        have hlt := lt_of_le_of_ne mx he
        nlinarith [mul_pos pu (sub_pos.mpr hlt), mul_nonneg pw.le (sub_nonneg.mpr my)]
      have yy : y = V := by
        by_contra he
        have hlt := lt_of_le_of_ne my he
        nlinarith [mul_pos pw (sub_pos.mpr hlt), mul_nonneg pu.le (sub_nonneg.mpr mx)]
      refine ⟨xx.trans yy.symm,?_⟩; intro i hi
      have zero : ∑ j,w j*(cost r s N k (n j)-cost r s N k k) = 0 := by rw [sumgap,xx,yy]; ring
      have ei := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn j)).1 zero i (Finset.mem_univ i)
      exact (env _ (nN i)).2.1 (sub_eq_zero.mp ((mul_eq_zero.mp ei).resolve_left hi.ne'))
    · rintro ⟨eq,h⟩; change x = y at eq
      have zero : ∑ i,w i*(cost r s N k (n i)-cost r s N k k) = 0 := by
        apply Finset.sum_eq_zero; intro i _; rcases (hw i).eq_or_lt with e | e
        · rw [← e,zero_mul]
        · rw [(env _ (nN i)).2.2 (h i e),sub_self,mul_zero]
      rw [sumgap,eq] at zero; rw [eq,max_self]
      have hprod : (U+W)*(y-V) = 0 := by linarith only [zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (add_pos pu pw).ne')

end MathlibExt.Probability.AdjacentQuotaCertificateLottery
