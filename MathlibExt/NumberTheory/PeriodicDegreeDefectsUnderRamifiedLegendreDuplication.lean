/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Heights of a Legendre section after a power base change
-/
namespace RamifiedLegendreDegrees
open Polynomial Filter
open scoped Topology
private abbrev Poly :=
  ℂ[X]

private def tent (N v : ℕ) : ℕ :=
  2 * min v (N - v)

private lemma reduce (N v : ℕ) (h : v ≤ N) : tent N v + 2 * v = 2 * min (2 * v) N := by
  unfold tent; omega

private lemma tentGood {N v : ℕ} (odd : N % 2 = 1) (lo : 0 < v) (hi : v < N)
    (cop : v.Coprime N) : 0 < tent N v ∧ tent N v < N ∧ (tent N v).Coprime N := by
  have c : (2 : ℕ).Coprime N := by rw [Nat.coprime_two_left]; exact ⟨N / 2, by omega⟩
  unfold tent; constructor
  · omega
  · constructor
    · omega
    · apply c.mul_left; rcases le_total v (N - v) with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        have e : (N - v).Coprime v := by
          simpa only [Nat.coprime_sub_self_left hi.le] using cop.symm
        have q := Nat.coprime_add_self_right.mpr e
        rwa [show v + (N - v) = N by omega] at q

private noncomputable def up (N v : ℕ) (U V : Poly) : Poly :=
  (X ^ (2 * v - min (2 * v) N) * U ^ 2 - X ^ (N - min (2 * v) N) * V ^ 2) ^ 2

private noncomputable def down (N v : ℕ) (U V : Poly) : Poly :=
  4 * U * V * (X ^ v * U - V) * (U - X ^ (N - v) * V)

private noncomputable def seq (N a : ℕ) : ℕ → ℕ × Poly × Poly
  | 0 => (a, 2, 1)
  | n + 1 =>
    let q := seq N a n
    (tent N q.1, up N q.1 q.2.1 q.2.2, down N q.1 q.2.1 q.2.2)

private lemma stepId (N v : ℕ) (h : v ≤ N) (U V : Poly) :
    let A := X ^ v * U
    let T : Poly := X ^ N
    let B := V
    X ^ (2 * v) * (X ^ (tent N v) * up N v U V) = (A ^ 2 - T * B ^ 2) ^ 2 ∧
      X ^ (2 * v) * down N v U V = 4 * A * B * (A - B) * (A - T * B) := by
  intro A T B; let m := min (2 * v) N
  have z : X ^ m * (X ^ (2 * v - m) * U ^ 2 - X ^ (N - m) * V ^ 2) = A ^ 2 - T * B ^ 2 := by
    dsimp only [A, T, B]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, mul_pow, ← pow_mul,
      show m + (2 * v - m) = 2 * v by dsimp [m]; omega,
      show m + (N - m) = N by
    dsimp [m]; omega]
    congr 2; rw [Nat.mul_comm]
  constructor
  · rw [← z]; unfold up; rw [mul_pow, ← mul_assoc, ← pow_add, ← pow_mul]
    rw [show 2 * v + tent N v = m * 2 by dsimp [m]; have q := reduce N v h; omega]
  · dsimp [A, T, B, down]
    rw [show (X ^ N : Poly) = X ^ v * X ^ (N - v) by
        rw [← pow_add, show v + (N - v) = N by omega],
      show (2 * v) = v * 2 by
    omega, pow_mul]
    ring

private lemma eval0step {N v : ℕ} (hv : 0 < v) (hn : v < N) (odd : N % 2 = 1) {U V : Poly}
    (u : U.eval 0 ≠ 0) (w : V.eval 0 ≠ 0) :
    (up N v U V).eval 0 ≠ 0 ∧ (down N v U V).eval 0 ≠ 0 := by
  have nv : N - v ≠ 0 := by omega
  constructor
  · rcases lt_or_gt_of_ne (show 2 * v ≠ N by omega) with h | h
    · simp [up, min_eq_left h.le, zero_pow (by omega : N - 2 * v ≠ 0), u]
    · simp [up, min_eq_right h.le, zero_pow (by omega : 2 * v - N ≠ 0), w]
  · simp [down, zero_pow hv.ne', zero_pow nv, u, w]

private lemma cov {x y t : ℂ} (h : x ≠ 0 ∨ y ≠ 0) (t0 : t ≠ 0) (t1 : t = 1 → x ≠ y) :
    (x ^ 2 - t * y ^ 2) ^ 2 ≠ 0 ∨ 4 * x * y * (x - y) * (x - t * y) ≠ 0 := by
  by_contra! j; obtain ⟨a, b⟩ := j
  have r := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp a)
  rcases
    (by simpa [mul_eq_zero, sub_eq_zero, or_assoc] using b :
      x = 0 ∨ y = 0 ∨ x = y ∨ x = t * y) with
    e | e | e | e
  · subst x; rcases h with h | h
    · exact h rfl
    · exact mul_ne_zero t0 (pow_ne_zero 2 h)
        (by simpa only [zero_pow (by decide : 2 ≠ 0)] using r.symm)
  · subst y; have nz := h.resolve_right (not_not_intro rfl)
    exact pow_ne_zero 2 nz (by simpa using r)
  · subst x; have nz := h.elim id id; apply t1 _ rfl
    apply mul_right_cancel₀ (pow_ne_zero 2 nz); linear_combination -r
  · subst x; by_cases z : y = 0
    · rw [z, mul_zero] at h; exact h.elim (· rfl) (· rfl)
    · have e : t ^ 2 = t := by
        apply mul_right_cancel₀ (pow_ne_zero 2 z)
        linear_combination r
      have e' : t * (t - 1) = 0 := by linear_combination e
      have e1 := sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left t0)
      exact t1 e1 (by rw [e1, one_mul])

private def ok (N : ℕ) (q : ℕ × Poly × Poly) : Prop :=
  let v := q.1
  let U := q.2.1
  let V := q.2.2
  let A := X ^ v * U
  0 < v ∧
    v < N ∧
      v.Coprime N ∧
        U.eval 0 ≠ 0 ∧
          V.eval 0 ≠ 0 ∧
            (∀ z : ℂ, A.eval z ≠ 0 ∨ V.eval z ≠ 0) ∧
              ∀ z : ℂ, z ^ N = 1 → A.eval z ≠ V.eval z

private lemma seqGood {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n : ℕ) : ok N (seq N a n) := by
  induction n with
  |
    zero =>
    refine
      ⟨lo, hi, co, by norm_num [seq], by norm_num [seq], fun _ => Or.inr (by simp [seq]),
        ?_⟩
    intro z hz; change (X ^ a * (2 : Poly)).eval z ≠ (1 : Poly).eval z
    simp only [eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; intro e
    have h := congrArg (· ^ N) e
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow, one_mul, one_pow] at h
    have nr : (2 : ℝ) ^ N > 1 := one_lt_pow₀ (by norm_num) (by omega)
    exact nr.ne' (by exact_mod_cast h)
  | succ n ih =>
    let q := seq N a n; let v := q.1; let U := q.2.1; let V := q.2.2; let A := X ^ v * U
    let A' := X ^ (tent N v) * up N v U V; let B' := down N v U V
    obtain ⟨v0, vN, vc, uu, vv, pt, bad⟩ := ih; have ⟨h1, h2, h3⟩ := tentGood ho v0 vN vc
    have ⟨e1, e2⟩ := eval0step v0 vN ho uu vv
    have ⟨p1, p2⟩ := stepId N v vN.le U V
    have evals (z : ℂ) :
      z ^ (2 * v) * A'.eval z = (A.eval z ^ 2 - z ^ N * V.eval z ^ 2) ^ 2 ∧
        z ^ (2 * v) * B'.eval z =
          4 * A.eval z * V.eval z * (A.eval z - V.eval z) *
            (A.eval z - z ^ N * V.eval z) := by
      constructor
      · simpa only [A, A', eval_mul, eval_pow, eval_X, eval_sub] using
          congrArg (eval z) p1
      · simpa only [A, B', eval_mul, eval_pow, eval_X, eval_sub, eval_ofNat] using
          congrArg (eval z) p2
    refine ⟨h1, h2, h3, e1, e2, ?_, ?_⟩
    · intro z; by_cases zz : z = 0
      · subst z; exact Or.inr e2
      · have ⟨f, g⟩ := evals z; rcases cov (pt z) (pow_ne_zero N zz) (bad z) with s | s
        · exact Or.inl (right_ne_zero_of_mul (f.trans_ne s))
        · exact Or.inr (right_ne_zero_of_mul (g.trans_ne s))
    · intro z hz; have ⟨f, g⟩ := evals z; rw [hz, one_mul] at f g; intro e
      change A'.eval z = B'.eval z at e
      have jt : (A.eval z - V.eval z) ^ 4 = 0 := by
        linear_combination -f + g + z ^ (2 * v) * e
      exact pow_ne_zero 4 (sub_ne_zero.mpr (bad z hz)) jt

private noncomputable abbrev nu (N a n : ℕ) :=
  (seq N a n).1

private noncomputable abbrev num (N a n : ℕ) : Poly :=
  X ^ (nu N a n) * (seq N a n).2.1

private noncomputable abbrev dn (N a n : ℕ) : Poly :=
  (seq N a n).2.2

private noncomputable abbrev hgt (N a n : ℕ) : ℕ :=
  (num N a n).natDegree

private noncomputable abbrev bot (N a n : ℕ) : ℕ :=
  (dn N a n).natDegree

private lemma numerNZ {N a n : ℕ} (g : ok N (seq N a n)) : num N a n ≠ 0 ∧ dn N a n ≠ 0 := by
  obtain ⟨_, _, _, u, v, _⟩ := g; constructor
  · apply mul_ne_zero (pow_ne_zero _ X_ne_zero); intro h; rw [h, eval_zero] at u
    exact u rfl
  · intro h; change (seq N a n).2.2 = 0 at h; rw [h, eval_zero] at v; exact v rfl

private lemma stepDegrees {N a n : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (h : bot N a n < hgt N a n) (k : hgt N a n < N + bot N a n) :
    hgt N a (n + 1) + 2 * nu N a n = 2 * max (2 * hgt N a n) (N + 2 * bot N a n) ∧
      bot N a (n + 1) + 2 * nu N a n = N + 2 * hgt N a n + 2 * bot N a n := by
  let A := num N a n; let B := dn N a n; let v := nu N a n; let T : Poly := X ^ N
  obtain ⟨an, bn⟩ := numerNZ (seqGood ho lo hi co n)
  obtain ⟨an', bn'⟩ := numerNZ (seqGood ho lo hi co (n + 1))
  have vN : v ≤ N := ((seqGood ho lo hi co n).2.1).le
  obtain ⟨p, q⟩ := stepId N v vN (seq N a n).2.1 B
  change X ^ (2 * v) * num N a (n + 1) = (A ^ 2 - T * B ^ 2) ^ 2 at p
  change X ^ (2 * v) * dn N a (n + 1) = 4 * A * B * (A - B) * (A - T * B) at q
  have td : T.natDegree = N := natDegree_X_pow _
  have tn : T ≠ 0 := pow_ne_zero _ X_ne_zero
  have sqA : (A ^ 2).natDegree = 2 * A.natDegree := natDegree_pow _ _
  have sqB : (B ^ 2).natDegree = 2 * B.natDegree := natDegree_pow _ _
  have td1 : (T * B).natDegree = N + B.natDegree := by rw [natDegree_mul tn bn, td]
  have td2 : (T * B ^ 2).natDegree = N + 2 * B.natDegree := by
    rw [natDegree_mul tn (pow_ne_zero _ bn), td, sqB]
  have a1 : (A - B).natDegree = A.natDegree := natDegree_sub_eq_left_of_natDegree_lt h
  have a2 : (A - T * B).natDegree = N + B.natDegree := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [td1]; exact k), td1]
  have ne1 : A - B ≠ 0 := by
    intro z; have e := sub_eq_zero.mp z
    change B.natDegree < A.natDegree at h; rw [e] at h; omega
  have ne2 : A - T * B ≠ 0 := by
    intro z; have e := congrArg natDegree (sub_eq_zero.mp z)
    rw [td1] at e; exact (Nat.ne_of_lt k) e
  have first :
    (A ^ 2 - T * B ^ 2).natDegree = max (2 * A.natDegree) (N + 2 * B.natDegree) := by
    rcases lt_or_gt_of_ne (show 2 * A.natDegree ≠ N + 2 * B.natDegree by omega) with e | e
    · rw [max_eq_right e.le, natDegree_sub_eq_right_of_natDegree_lt (by rwa [sqA, td2]),
        td2]
    · rw [max_eq_left e.le, natDegree_sub_eq_left_of_natDegree_lt (by rwa [sqA, td2]),
        sqA]
  constructor
  · have e := congrArg natDegree p
    rw [natDegree_X_pow_mul _ an', natDegree_pow, first] at e; exact e
  · have e := congrArg natDegree q
    rw [natDegree_X_pow_mul _ bn',
      natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) an) bn) ne1) ne2,
      natDegree_mul (mul_ne_zero (mul_ne_zero (by norm_num) an) bn) ne1,
      natDegree_mul (mul_ne_zero (by norm_num) an) bn, natDegree_mul (by norm_num) an,
      show (4 : Poly).natDegree = 0 by
    simp, a1, a2, zero_add] at e
    change
      natDegree (dn N a (n + 1)) + 2 * nu N a n =
        N + 2 * (num N a n).natDegree + 2 * (dn N a n).natDegree
    dsimp only [A, B, v] at e; omega

private lemma start (N a : ℕ) : hgt N a 0 = a ∧ bot N a 0 = 0 := by
  simp [hgt, bot, num, dn, nu, seq,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (by norm_num : (2 : Poly) ≠ 0)]

private lemma degInvariant {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n : ℕ) :
    bot N a n < hgt N a n ∧
      hgt N a n < N + bot N a n ∧ (0 < n → hgt N a n + nu N a n = N + bot N a n) := by
  induction n with
  | zero => rw [(start N a).1, (start N a).2]; omega
  | succ n ih =>
    have ⟨l, h⟩ := stepDegrees ho lo hi co ih.1 ih.2.1
    have vn : nu N a (n + 1) = tent N (nu N a n) := rfl
    have sq := seqGood ho lo hi co n; have q : 0 < nu N a n := sq.1
    have k : nu N a n < N := sq.2.1
    have aux :
      (nu N a n = hgt N a n - bot N a n) ∨ hgt N a n + nu N a n = N + bot N a n := by
      cases n with
      | zero => exact Or.inl (by rw [(start N a).1, (start N a).2]; rfl)
      | succ m => exact Or.inr (ih.2.2 (by omega))
    rw [vn]; unfold tent; rcases aux with e | e <;> omega

private lemma heightRec {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n : ℕ) (npos : 0 < n) :
    hgt N a (n + 1) + nu N a (n + 1) = 4 * hgt N a n := by
  obtain ⟨d, k, h⟩ := degInvariant ho lo hi co n; have e := h npos
  have ⟨f, _⟩ := stepDegrees ho lo hi co d k
  change hgt N a (n + 1) + tent N (nu N a n) = _; unfold tent; omega

private lemma firstHt {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) : hgt N a 1 = 2 * max a (N - a) := by
  obtain ⟨d, k, _⟩ := degInvariant ho lo hi co 0
  have ⟨f, _⟩ := stepDegrees ho lo hi co d k; rw [(start N a).1, (start N a).2] at f
  change hgt N a 1 + 2 * a = _ at f; omega

private def orbit (N a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => tent N (orbit N a n)

private lemma nuEq (N a n : ℕ) : nu N a n = orbit N a n := by
  induction n with
  | zero => rfl
  | succ n h => change tent N (nu N a n) = tent N (orbit N a n); rw [h]

private lemma formula {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (k : ℕ) :
    2 * N * hgt N a (k + 1) =
      4 ^ (k + 1) * (a ^ 2 + (N - a) ^ 2) + 2 * nu N a (k + 1) * (N - nu N a (k + 1)) := by
  induction k with
  | zero =>
    rw [firstHt ho lo hi co]
    change
      2 * N * (2 * max a (N - a)) =
        4 ^ 1 * (a ^ 2 + (N - a) ^ 2) + 2 * tent N a * (N - tent N a)
    unfold tent; rcases le_total a (N - a) with h | h
    · rw [max_eq_right h, min_eq_left h]; zify [show 2 * a ≤ N by omega, hi.le]; ring
    · rw [max_eq_left h, min_eq_right h]
      have bound : 2 * (N - a) ≤ N := by omega
      zify [bound, hi.le]; ring
  | succ k ih =>
    let v := nu N a (k + 1); let v' := nu N a (k + 2)
    have hv : v < N := (seqGood ho lo hi co (k + 1)).2.1
    have hv' : v' < N := (seqGood ho lo hi co (k + 2)).2.1
    have hh := heightRec ho lo hi co (k + 1) (by omega)
    change hgt N a (k + 2) + v' = 4 * hgt N a (k + 1) at hh
    change
      2 * N * hgt N a (k + 1) =
        4 ^ (k + 1) * (a ^ 2 + (N - a) ^ 2) + 2 * v * (N - v) at ih
    change
      2 * N * hgt N a (k + 2) = 4 ^ (k + 2) * (a ^ 2 + (N - a) ^ 2) + 2 * v' * (N - v')
    rw [pow_succ]
    have rho : v' = 2 * min v (N - v) := rfl
    zify [hv.le, hv'.le, hi.le] at hh ih ⊢; rcases le_total v (N - v) with h | h
    · rw [min_eq_left h] at rho
      have z : ((v' : ℕ) : ℤ) = 2 * (v : ℤ) := by exact_mod_cast rho
      rw [z] at hh ⊢; linear_combination 4 * ih + 2 * N * hh
    · rw [min_eq_right h] at rho; zify [hv.le] at rho; rw [rho] at hh ⊢
      linear_combination 4 * ih + 2 * N * hh

private noncomputable def rate (N a : ℕ) : ℝ :=
  ((a : ℝ) ^ 2 + ((N : ℝ) - a) ^ 2) / (2 * N)

private lemma realForm {N a n : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (hn : 0 < n) :
    (hgt N a n : ℝ) = 4 ^ n * rate N a + (nu N a n : ℝ) * (N - nu N a n : ℝ) / N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have q := formula ho lo hi co k
  have v : nu N a (k + 1) < N := (seqGood ho lo hi co _).2.1
  have cast :
    (2 : ℝ) * N * hgt N a (k + 1) =
      4 ^ (k + 1) * ((a : ℝ) ^ 2 + (N - a : ℝ) ^ 2) +
        2 * nu N a (k + 1) * (N - nu N a (k + 1) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow,
      Nat.cast_sub hi.le, Nat.cast_sub v.le] using congrArg (fun z : ℕ => (z : ℝ)) q
  have z : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold rate; rw [Nat.succ_eq_add_one] at *; field_simp; linear_combination cast

private lemma lim {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) :
    Tendsto (fun n : ℕ => (hgt N a n : ℝ) / 4 ^ n) atTop (𝓝 (rate N a)) := by
  have z : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have upper :
    Tendsto (fun n : ℕ => rate N a + (N : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 (rate N a)) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
              (by norm_num)).const_mul
          (N : ℝ) |>.const_add
        (rate N a)
  apply
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := rate N a)) upper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [realForm ho lo hi co (by omega : 0 < n)]
    have v : (nu N a n : ℝ) < N := by exact_mod_cast (seqGood ho lo hi co n).2.1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (nu N a n : ℝ) * (N - nu N a n) / N by positivity]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [realForm ho lo hi co (by omega : 0 < n), div_pow, one_pow]
    have v : (nu N a n : ℝ) < N := by exact_mod_cast (seqGood ho lo hi co n).2.1
    rw [div_le_iff₀ (by positivity)]; field_simp
    nlinarith [sq_nonneg ((N : ℝ) - nu N a n), sq_nonneg (nu N a n : ℝ)]

private lemma signIter {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n k : ℕ) :
    let v := nu N a n
    let w := nu N a (n + k)
    (w : ZMod N) = 2 ^ k * (v : ZMod N) ∨ (w : ZMod N) = -(2 ^ k * (v : ZMod N)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w := nu N a (n + k); let v := nu N a n
    have e : w ≤ N := (seqGood ho lo hi co _).2.1.le
    change (tent N w : ZMod N) = _ ∨ (tent N w : ZMod N) = _
    rcases le_total w (N - w) with h | h
    · simp only [tent, min_eq_left h, Nat.cast_mul, Nat.cast_ofNat]
      rcases ih with q | q <;> rw [q, pow_succ] <;>
        first
        |
          solve
          | left; ring
          |
            solve
            | right; ring
    · simp only [tent, min_eq_right h, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub e,
        ZMod.natCast_self, zero_sub]
      rcases ih with q | q <;> rw [q, pow_succ] <;>
        first
        |
          solve
          | left; ring
          |
            solve
            | right; ring

private lemma period {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n k : ℕ) :
    let v := nu N a n
    let w := nu N a (n + k)
    w * (N - w) = v * (N - v) ↔ (2 : ZMod N) ^ k = 1 ∨ (2 : ZMod N) ^ k = -1 := by
  intro v w; have ig := seqGood ho lo hi co n; have jg := seqGood ho lo hi co (n + k)
  have hv : v < N := ig.2.1; have hw : w < N := jg.2.1; have pos : 0 < v := ig.1
  have c : IsUnit (v : ZMod N) := (ZMod.isUnit_iff_coprime ..).mpr ig.2.2.1
  have plus : (w : ZMod N) = (v : ZMod N) ↔ w = v := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hv]
  have minus : (w : ZMod N) = -(v : ZMod N) ↔ w = N - v := by
    have eq : ((N - v : ℕ) : ZMod N) = -(v : ZMod N) := by
      rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub]
    rw [← eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (by omega)]
  have prod : w * (N - w) = v * (N - v) ↔ w = v ∨ w = N - v := by
    constructor
    · intro e; zify [hw.le, hv.le] at e
      have h : ((w : ℤ) - v) * (w + v - (N : ℤ)) = 0 := by linear_combination -e
      rcases mul_eq_zero.mp h with q | q <;> omega
    · rintro (h | h)
      · rw [h]
      · rw [h, Nat.sub_sub_self hv.le, mul_comm]
  rw [prod, ← plus, ← minus]; obtain q | q := signIter ho lo hi co n k
  · change (w : ZMod N) = 2 ^ k * (v : ZMod N) at q; rw [q]; constructor
    · rintro (h | h)
      · left; apply c.mul_right_cancel; simpa only [one_mul] using h
      · right; apply c.mul_right_cancel; simpa only [neg_one_mul] using h
    · rintro (h | h) <;> simp [h]
  · change (w : ZMod N) = -(2 ^ k * (v : ZMod N)) at q; rw [q]; constructor
    · rintro (h | h)
      · right; apply c.mul_right_cancel; rw [neg_one_mul]; exact neg_eq_iff_eq_neg.mp h
      · left; apply c.mul_right_cancel; rw [one_mul]; exact neg_inj.mp h
    · rintro (h | h) <;> simp [h]

private noncomputable abbrev inc : Poly →+* RatFunc ℂ :=
  algebraMap _ _

private noncomputable abbrev val (N a n : ℕ) : RatFunc ℂ :=
  inc (num N a n) / inc (dn N a n)

private lemma recursion {N a : ℕ} (ho : N % 2 = 1) (lo : 0 < a) (hi : a < N)
    (co : a.Coprime N) (n : ℕ) :
    let x := val N a n
    let T := inc (X ^ N)
    val N a (n + 1) = (x ^ 2 - T) ^ 2 / (4 * x * (x - 1) * (x - T)) := by
  intro x T; let A := num N a n; let B := dn N a n; let v := nu N a n
  let C := num N a (n + 1); let D := dn N a (n + 1)
  have ⟨p, q⟩ := stepId N v ((seqGood ho lo hi co n).2.1.le) (seq N a n).2.1 B
  change X ^ (2 * v) * C = (A ^ 2 - X ^ N * B ^ 2) ^ 2 at p
  change X ^ (2 * v) * D = 4 * A * B * (A - B) * (A - X ^ N * B) at q
  have e := congrArg inc p; have f := congrArg inc q
  simp only [map_mul, map_sub, map_pow, map_ofNat] at e f
  have ib : inc B ≠ 0 := RatFunc.algebraMap_ne_zero (numerNZ (seqGood ho lo hi co n)).2
  have hD : inc D ≠ 0 :=
    RatFunc.algebraMap_ne_zero (numerNZ (seqGood ho lo hi co (n + 1))).2
  have xx : inc X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have d0 : 4 * inc A * inc B * (inc A - inc B) * (inc A - inc X ^ N * inc B) ≠ 0 :=
    f ▸ mul_ne_zero (pow_ne_zero _ xx) hD
  have z1 : inc A ≠ 0 := RatFunc.algebraMap_ne_zero (numerNZ (seqGood ho lo hi co n)).1
  have z2 : inc A - inc B ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul d0)
  have z3 : inc A - inc X ^ N * inc B ≠ 0 := right_ne_zero_of_mul d0
  change
    inc C / inc D =
      ((inc A / inc B) ^ 2 - inc (X ^ N)) ^ 2 /
        (4 * (inc A / inc B) * (inc A / inc B - 1) * (inc A / inc B - inc (X ^ N)))
  rw [map_pow]
  have cross :
    inc C * (4 * inc A * inc B * (inc A - inc B) * (inc A - inc X ^ N * inc B)) =
      (inc A ^ 2 - inc X ^ N * inc B ^ 2) ^ 2 * inc D :=
    by rw [← e, ← f]; ring
  have z4 : inc A - inc B * inc X ^ N ≠ 0 := by rwa [mul_comm (inc B)]
  field_simp [ib, hD, z1, z2, z3, z4]; linear_combination cross

private lemma coprime {N a n : ℕ} (g : ok N (seq N a n)) :
    IsCoprime (num N a n) (dn N a n) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr; intro z
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using g.2.2.2.2.2.1 z

private lemma ordZero {N a n : ℕ} (g : ok N (seq N a n)) :
    (num N a n).natTrailingDegree = nu N a n ∧ (dn N a n).natTrailingDegree = 0 := by
  obtain ⟨_, _, _, u, v, _⟩ := g; rw [← coeff_zero_eq_eval_zero] at u v
  have un : (seq N a n).2.1 ≠ 0 := by intro e; rw [e, coeff_zero] at u; exact u rfl
  constructor
  · rw [num, natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) un, natTrailingDegree_X_pow,
      natTrailingDegree_eq_zero.mpr (Or.inr u), add_zero]
  · exact natTrailingDegree_eq_zero.mpr (Or.inr v)

/--
**The periodic correction to the height of a Legendre section.** Over $\mathbf C(s)$ take
$t=s^N$, with $N\ge3$ odd. Start at $x_0=2s^a$ with $0<a<N$ and $\gcd(a,N)=1$, and iterate
$$x_{n+1}=\frac{(x_n^2-s^N)^2}{4x_n(x_n-1)(x_n-s^N)}.$$
Let $H_n$ be the larger of the degrees of the relatively prime numerator and denominator of
$x_n$. Put $v_0=a$ and $v_{n+1}=2\min(v_n,N-v_n)$. Then $v_n$ is the order of $x_n$ at
$s=0$. For every $n\ge1$,
$$H_n=4^n\frac{a^2+(N-a)^2}{2N}+\frac{v_n(N-v_n)}{N}.$$
Thus $\lim_{n\to\infty}4^{-n}H_n=(a^2+(N-a)^2)/(2N)$. For all $n,k\ge0$,
$v_{n+k}(N-v_{n+k})=v_n(N-v_n)$ if and only if $2^k\equiv\pm1\pmod N$, and some $k>0$ has
$2^k\equiv\pm1\pmod N$. So from $n=1$ the bounded correction has exact period
$\min\{k>0:2^k\equiv\pm1\pmod N\}$ and takes distinct values within a period. For $N=11$,
$a=3$ the limit is $73/22$; the first four positive-iterate degrees are $16,54,214,852$; for
$n=1,\dots,5$ the correction numerators over 11 are $30,10,18,28,24$; and
$2^k\not\equiv\pm1\pmod{11}$ for $0<k<5$.

Source: Laura DeMarco, [Arithmetic dynamics and intersection problems](https://swc-math.github.io/aws/2023/2023DeMarcoNotes.pdf#page=14), §1.1, equation (1.2), p. 2, and §4.1, pp. 14–15, on geometric heights. The ramified family, exact degrees and period are derived here.
-/
public theorem periodic_degree_defects_under_ramified_legendre_duplication (N a : ℕ)
    (ho : N % 2 = 1) (hN : 3 ≤ N) (lo : 0 < a) (hi : a < N) (co : a.Coprime N) :
    let S := algebraMap ℂ[X] (RatFunc ℂ) X
    let t := S ^ N
    ∃ (A B : ℕ → ℂ[X]) (v : ℕ → ℕ),
      let x (n : ℕ) : RatFunc ℂ := (algebraMap _ _ (A n)) / (algebraMap _ _ (B n))
      let H (n : ℕ) := max (A n).natDegree (B n).natDegree
      let c : ℝ := ((a : ℝ) ^ 2 + ((N : ℝ) - a) ^ 2) / (2 * N)
      x 0 = 2 * S ^ a ∧
        v 0 = a ∧
          (∀ n,
              x (n + 1) = (x n ^ 2 - t) ^ 2 / (4 * x n * (x n - 1) * (x n - t)) ∧
                B n ≠ 0 ∧
                  IsCoprime (A n) (B n) ∧
                    (A n).natTrailingDegree = v n ∧
                      (B n).natTrailingDegree = 0 ∧ v (n + 1) = 2 * min (v n) (N - v n)) ∧
            (∀ n, 0 < n → (H n : ℝ) = 4 ^ n * c + (v n : ℝ) * (N - v n : ℝ) / N) ∧
              Filter.Tendsto (fun n : ℕ => (H n : ℝ) / 4 ^ n) Filter.atTop (𝓝 c) ∧
                (∀ n k,
                    v (n + k) * (N - v (n + k)) = v n * (N - v n) ↔
                      (2 : ZMod N) ^ k = 1 ∨ (2 : ZMod N) ^ k = -1) ∧
                  (∃ k : ℕ, 0 < k ∧ ((2 : ZMod N) ^ k = 1 ∨ (2 : ZMod N) ^ k = -1)) ∧
                    (N = 11 →
                      a = 3 →
                        c = 73 / 22 ∧
                          H 1 = 16 ∧
                            H 2 = 54 ∧
                              H 3 = 214 ∧
                                H 4 = 852 ∧
                                  (∀ n : Fin 5,
                                      v (n.val + 1) * (N - v (n.val + 1)) =
                                        (![30, 10, 18, 28, 24] : Fin 5 → ℕ) n) ∧
                                    (∀ k : ℕ,
                                      0 < k →
                                        k < 5 →
                                          ¬((2 : ZMod N) ^ k = 1 ∨
                                              (2 : ZMod N) ^ k = -1))) := by
  intro S t; refine ⟨num N a, dn N a, nu N a, ?_⟩; intro x H c
  have hH (n : ℕ) : H n = hgt N a n := max_eq_left (degInvariant ho lo hi co n).1.le
  refine ⟨?_, rfl, ?_, ?_, ?_, period ho lo hi co, ?_, ?_⟩
  · dsimp [x, num, nu, dn, seq, S]; simp [map_ofNat, mul_comm]
  · intro n; have g := seqGood ho lo hi co n; have e := recursion ho lo hi co n
    change val N a (n + 1) = _ at e
    refine ⟨?_, (numerNZ g).2, coprime g, (ordZero g).1, (ordZero g).2, rfl⟩
    simpa only [map_pow] using e
  · intro n hn; rw [hH]; exact realForm ho lo hi co hn
  · simpa only [hH, c, rate] using lim ho lo hi co
  · have nz : NeZero N := ⟨by omega⟩
    let u :=
      ZMod.unitOfCoprime 2
        (show Nat.Coprime 2 N from Nat.coprime_two_left.mpr ⟨N / 2, by omega⟩)
    refine ⟨orderOf u, orderOf_pos _, Or.inl ?_⟩; change (u : ZMod N) ^ orderOf u = 1
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : (ZMod N)ˣ => (v : ZMod N)) (pow_orderOf_eq_one u)
  · rintro rfl rfl
    have h (i : ℕ) (hi : 0 < i) :
      2 * 11 * H i = 4 ^ i * (3 ^ 2 + 8 ^ 2) + 2 * (orbit 11 3 i) * (11 - orbit 11 3 i) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simpa only [hH, nuEq] using
        formula (N := 11) (a := 3) (by decide) (by decide) (by decide) (by decide) j
    have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); norm_num [orbit, tent] at h1 h2 h3 h4
    refine ⟨by norm_num [c], by omega, by omega, by omega, by omega, ?_, ?_⟩
    · simp only [nuEq]; decide +kernel
    · intro k hpos hk; interval_cases k <;> decide +kernel


end RamifiedLegendreDegrees
