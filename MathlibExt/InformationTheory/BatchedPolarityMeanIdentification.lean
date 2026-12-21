/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def batchPeak (a b : ℝ) (n : ℕ) := (1-b^n)/(1-(a*b)^n)

private noncomputable def batchMean (a b : ℝ) (n : ℕ) :=
  let p := batchPeak a b n
  ((∑ j ∈ Finset.range n, a^(j+1)*p) +
    ∑ j ∈ Finset.range n, (1-b^(j+1)*(1-a^n*p))) / (2*n)

private noncomputable def oddsStretch (a : ℝ) := (1+a)/(1-a)

private theorem twoBatch {a b : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) :
    let A := oddsStretch a
    let B := oddsStretch b
    let u := (A-B)/(A+B)
    2 * batchMean a b 1 - 1 = u ∧
      2 * batchMean a b 2 - 1 = u * (A*B)/(A*B+1) := by
  have ab : a*b<1 := by nlinarith [mul_pos a0 (sub_pos.mpr b1)]
  have sq : (a*b)^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr ab) (show 0 < 1+a*b by positivity)]
  have sa : 0 < oddsStretch a := div_pos (by linarith) (by linarith)
  have sb : 0 < oddsStretch b := div_pos (by linarith) (by linarith)
  have ne1 := (add_pos sa sb).ne'
  have ne2 := (by positivity : 0 < oddsStretch a*oddsStretch b+1).ne'
  dsimp only
  simp only [batchMean, batchPeak, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat,
    Nat.cast_one, pow_one, zero_add, Nat.reduceAdd]
  constructor
  · field_simp [ne1,(sub_pos.mpr ab).ne']; unfold oddsStretch
    field_simp [(sub_pos.mpr a1).ne',(sub_pos.mpr b1).ne']; ring
  · rw [mul_pow] at sq
    simp only [mul_pow]
    field_simp [ne1,ne2,(sub_pos.mpr sq).ne']; unfold oddsStretch
    field_simp [(sub_pos.mpr a1).ne',(sub_pos.mpr b1).ne']; ring

private theorem stretch_inj {a b : ℝ} (a1 : a < 1) (b1 : b < 1)
    (h : oddsStretch a = oddsStretch b) : a=b := by
  unfold oddsStretch at h; field_simp at h; linarith

/-- **Two batch means identify opposite one-sided gates away from equal retentions.**
For $x,y\in(0,1)$ and $n\ge1$ put $p=(1-y^n)/(1-(xy)^n)$ and
$\mathrm{mean}(x,y,n)=\bigl(\sum_{j<n}x^{j+1}p+\sum_{j<n}(1-y^{j+1}(1-x^np))\bigr)/(2n)$, and
$\mathrm{flip}(x,y)=(1-x)(1-y)/(1-xy)$. For $a,b,c,d\in(0,1)$, the means at $n=1$ and $n=2$
agree for $(a,b)$ and $(c,d)$ exactly when $(a,b)=(c,d)$ or both $a=b$ and $c=d$. If moreover
$\mathrm{flip}(a,b)=\mathrm{flip}(c,d)$, then $(a,b)=(c,d)$, and conversely.

Reading, not proved here: a down step retains a one with probability $a$ and never creates
one, and an up step retains a zero with probability $b$ and never creates a zero. Then $p$ is
read as the periodic-equilibrium probability of a one, $\mathrm{mean}$ as the mean output at a
uniformly chosen phase of a cycle of $n$ down steps followed by $n$ up steps, and
$\mathrm{flip}$ as the fraction of adjacent outputs that differ at batch size one. The
equilibrium, the phase probabilities and the flip rate are not formalized here.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Figure 19.1, p. 380, for the binary channel with errors in only one direction.
Proved here: identification from the two periodic phase averages and the resolving flip rate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem batched_polarity_mean_identification {a b c d : ℝ}
    (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) (c0 : 0 < c) (c1 : c < 1)
    (d0 : 0 < d) (d1 : d < 1) :
    let mean := fun (x y : ℝ) (n : ℕ) =>
      let p := (1-y^n)/(1-(x*y)^n)
      ((∑ j ∈ Finset.range n, x^(j+1)*p) +
        ∑ j ∈ Finset.range n, (1-y^(j+1)*(1-x^n*p))) / (2*n)
    let flip := fun x y : ℝ => (1-x)*(1-y)/(1-x*y)
    ((mean a b 1=mean c d 1 ∧ mean a b 2=mean c d 2) ↔
      (a=c ∧ b=d) ∨ (a=b ∧ c=d)) ∧
      ((mean a b 1=mean c d 1 ∧ mean a b 2=mean c d 2 ∧ flip a b=flip c d) ↔ a=c ∧ b=d) := by
  change ((batchMean a b 1=batchMean c d 1 ∧ batchMean a b 2=batchMean c d 2) ↔ _) ∧ _
  let A := oddsStretch a; let B := oddsStretch b
  let C := oddsStretch c; let D := oddsStretch d
  have pos {x : ℝ} (hx : 0 < x) (hy : x < 1) : 0<oddsStretch x := div_pos (by linarith)
    (by linarith)
  have hA : 0<A := pos a0 a1; have hB : 0<B := pos b0 b1
  have hC : 0<C := pos c0 c1; have hD : 0<D := pos d0 d1
  let u := (A-B)/(A+B); let v := (C-D)/(C+D)
  obtain ⟨i,j⟩ := twoBatch a0 a1 b0 b1; obtain ⟨k,l⟩ := twoBatch c0 c1 d0 d1
  change 2*batchMean a b 1-1=u at i; change 2*batchMean c d 1-1=v at k
  change 2*batchMean a b 2-1=u*(A*B)/(A*B+1) at j
  change 2*batchMean c d 2-1=v*(C*D)/(C*D+1) at l
  constructor
  · constructor
    · rintro ⟨h,g⟩
      have uv : u=v := by linarith
      have cross : A*D=C*B := by
        have r := (div_eq_div_iff (add_pos hA hB).ne' (add_pos hC hD).ne').mp uv
        nlinarith
      by_cases z : u=0
      · have v0 : v=0 := uv ▸ z
        have aB : A=B := by simpa [u,(add_pos hA hB).ne',sub_eq_zero] using z
        have cD : C=D := by simpa [v,(add_pos hC hD).ne',sub_eq_zero] using v0
        exact Or.inr ⟨stretch_inj a1 b1 aB,stretch_inj c1 d1 cD⟩
      · have ee : u*(A*B)/(A*B+1)=u*(C*D)/(C*D+1) := by rw [← uv] at l; linarith
        have zz := (div_eq_div_iff (by positivity : 0<A*B+1).ne'
          (by positivity : 0<C*D+1).ne').mp ee
        have p : u*(A*B-C*D)=0 := by linear_combination zz
        have prod := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left z)
        have sq : (A-C)*(A+C)*B=0 := by linear_combination A*prod + C*cross
        have zz' := (mul_eq_zero.mp sq).resolve_right hB.ne'
        have ac := sub_eq_zero.mp ((mul_eq_zero.mp zz').resolve_right (add_pos hA hC).ne')
        have bd : B=D := by rw [ac] at prod; exact mul_left_cancel₀ hC.ne' prod
        exact Or.inl ⟨stretch_inj a1 c1 ac,stretch_inj b1 d1 bd⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨rfl,rfl⟩
      · have uz : u=0 := by simp [u,A,B]
        have vz : v=0 := by simp [v,C,D]
        rw [uz] at i j; rw [vz] at k l; simp only [zero_mul,zero_div] at j l
        exact ⟨by linarith,by linarith⟩
  · constructor
    · rintro ⟨h,g,flip⟩
      change (1-a)*(1-b)/(1-a*b)=(1-c)*(1-d)/(1-c*d) at flip
      -- Once the phase means agree, their adjacent flip rates settle the diagonal ambiguity.
      have uv : u=v := by change batchMean a b 1=batchMean c d 1 at h; linarith
      have rat := (div_eq_div_iff (add_pos hA hB).ne' (add_pos hC hD).ne').mp uv
      have ab : a*b<1 := by nlinarith [mul_pos a0 (sub_pos.mpr b1)]
      have cd : c*d<1 := by nlinarith [mul_pos c0 (sub_pos.mpr d1)]
      have recover (x y : ℝ) (px : 0 < x) (py : 0 < y) (hx : x < 1) (hy : y < 1) (xy : x * y < 1) :
          (1-x)*(1-y)/(1-x*y)=2/(oddsStretch x+oddsStretch y) := by
        field_simp [(add_pos (pos px hx) (pos py hy)).ne',(sub_pos.mpr xy).ne']; unfold oddsStretch
        field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne']; ring
      rw [recover a b a0 b0 a1 b1 ab,recover c d c0 d0 c1 d1 cd] at flip
      have su : A+B=C+D := by
        have e := (div_eq_div_iff (add_pos hA hB).ne' (add_pos hC hD).ne').mp flip; linarith
      rw [su] at rat
      have sub := mul_right_cancel₀ (add_pos hC hD).ne' rat
      exact ⟨stretch_inj a1 c1 (by linarith),stretch_inj b1 d1 (by linarith)⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end InformationTheory
