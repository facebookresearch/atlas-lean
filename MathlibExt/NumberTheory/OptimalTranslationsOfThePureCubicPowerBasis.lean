/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Independent translations of the cubic power basis -/

namespace MetaMathlibExt
private noncomputable def row (x : ℝ) (i : ℤ) := Real.sqrt (x^2+i*x+(i:ℝ)^2)
private noncomputable def bound (t : ℝ) (i j : ℤ) :=
  (1+|t-i|+|t^2-j|)*(1+row t i+row (t^2) j)^2
private lemma size (x : ℝ) (i : ℤ) (h : 5 / 4 ≤ x) : 1 ≤ row x i := by
  have R := sq_nonneg ((i:ℝ)+x/2)
  have S := sq_nonneg (x-5/4)
  apply (Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg x])).mpr; nlinarith
private lemma limits (t : ℝ) (H : 0 < t) (P : t ^ 3 = 2) :
    125991/100000<t ∧ t<125993/100000 ∧ 158739/100000<t^2 ∧ t^2<158742/100000 := by
  have L : (125991/100000:ℝ)<t := by
    by_contra! N; have := pow_le_pow_left₀ H.le N 3; norm_num at this; linarith
  have U : t<(125993/100000:ℝ) := by
    by_contra! N; have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤125993/100000) N 3
    norm_num at this; linarith
  refine ⟨L,U,?_,?_⟩
  · nlinarith [pow_lt_pow_left₀ L (by norm_num) (by decide : 2≠0)]
  · nlinarith [pow_lt_pow_left₀ U H.le (by decide : 2≠0)]
private lemma outer (t : ℝ) (H : 0 < t) (P : t ^ 3 = 2) (i j : ℤ) (B : bound t i j ≤ 51) :
    -4 ≤ i ∧ i ≤ 6 ∧ -4 ≤ j ∧ j ≤ 6 := by
  obtain ⟨a,b,c,d⟩ := limits t H P
  have sr := size t i (by linarith); have ss := size (t^2) j (by linarith)
  have D : (9:ℝ)≤(1+row t i+row (t^2) j)^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by linarith : 3≤1+row t i+row (t^2) j) 2
    norm_num at this; exact this
  have F := mul_le_mul_of_nonneg_left D (by positivity : 0≤1+|t-i|+|t^2-j|)
  change (1+|t-i|+|t^2-j|)*_≤51 at B
  have U : |t-i|≤14/3 := by linarith [abs_nonneg (t^2-j)]
  have V : |t^2-j|≤14/3 := by linarith [abs_nonneg (t-i)]
  rw [abs_le] at U V
  have I : (-5:ℝ) < i ∧ (i:ℝ)<7 := by constructor <;> linarith
  have J : (-5:ℝ) < j ∧ (j:ℝ)<7 := by constructor <;> linarith
  have ij : (-5:ℤ) < i ∧ i<7 ∧ -5 < j ∧ j<7 := by exact_mod_cast And.intro I.1 (And.intro I.2 J)
  omega
private lemma boxRow (x lo hi : ℝ) (i : ℤ) (L : lo ≤ x) (H : x ≤ hi) (P : 0 ≤ lo)
    (al au bl bu : ℝ) (Z : 0 ≤ bl) (W : 0 ≤ bu)
    (A : al ≤ max (lo - i) (i - hi)) (B : max (hi - i) (i - lo) ≤ au)
    (C : bl ^ 2 ≤ lo ^ 2 + min (i * lo) (i * hi) + (i : ℝ) ^ 2)
    (D : hi ^ 2 + max (i * lo) (i * hi) + (i : ℝ) ^ 2 ≤ bu ^ 2) :
    al≤|x-i| ∧ |x-i|≤au ∧ bl≤row x i ∧ row x i ≤ bu := by
  have s : lo^2≤x^2 := pow_le_pow_left₀ P L 2
  have t : x^2≤hi^2 := pow_le_pow_left₀ (P.trans L) H 2
  have E : min ((i:ℝ)*lo) (i*hi) ≤ i*x ∧ i*x≤max (i*lo) (i*hi) := by
    rcases le_total (0:ℝ) i with v|v
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left L v),
        (mul_le_mul_of_nonneg_left H v).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left H v),
        (mul_le_mul_of_nonpos_left L v).trans (le_max_left ..)⟩
  have NN : 0≤x^2+i*x+(i:ℝ)^2 := by nlinarith [E.1,sq_nonneg bl]
  refine ⟨A.trans (max_le (by linarith [le_abs_self (x-i)]) (by linarith [neg_le_abs (x-i)])),
    abs_le.mpr ⟨by linarith [le_max_right (hi-i) (i-lo)],by linarith [le_max_left (hi-i) (i-lo)]⟩,
    (Real.le_sqrt Z NN).mpr (by linarith [E.1]),(Real.sqrt_le_left W).mpr (by linarith [E.2])⟩
private def tab0 : Fin 11 → ℚ × ℚ × ℚ × ℚ :=
  ![(52599/10000,52600/10000,35422/10000,35423/10000),
    (42599/10000,42600/10000,26091/10000,26092/10000),
    (32599/10000,32600/10000,17514/10000,17515/10000),
    (22599/10000,22600/10000,11521/10000,11522/10000),
    (12599/10000,12600/10000,12599/10000,12600/10000),
    (2599/10000,2600/10000,19614/10000,19615/10000),
    (7400/10000,7401/10000,28473/10000,28474/10000),
    (17400/10000,17401/10000,37903/10000,37905/10000),
    (27400/10000,27401/10000,47567/10000,47568/10000),
    (37400/10000,37401/10000,57347/10000,57348/10000),
    (47400/10000,47401/10000,67191/10000,67192/10000)]
private def tab1 : Fin 11 → ℚ × ℚ × ℚ × ℚ :=
  ![(55873/10000,55875/10000,34885/10000,34887/10000),
    (45873/10000,45875/10000,25995/10000,25996/10000),
    (35873/10000,35875/10000,18289/10000,18290/10000),
    (25873/10000,25875/10000,13901/10000,13902/10000),
    (15873/10000,15875/10000,15873/10000,15875/10000),
    (5873/10000,5875/10000,22599/10000,22600/10000),
    (4125/10000,4127/10000,31136/10000,31137/10000),
    (14125/10000,14127/10000,40350/10000,40352/10000),
    (24125/10000,24127/10000,49869/10000,49870/10000),
    (34125/10000,34127/10000,59545/10000,59546/10000),
    (44125/10000,44127/10000,69313/10000,69315/10000)]
private abbrev idx (i : Fin 11) : ℤ := (i.val:ℤ)-4
private def lo (k : Bool) : ℚ := if k then 158739/100000 else 125991/100000
private def hi (k : Bool) : ℚ := if k then 158742/100000 else 125993/100000
private def tab (k : Bool) := if k then tab1 else tab0
private lemma cert (x : ℝ) (k : Bool) (i : Fin 11) (L : (lo k : ℝ) ≤ x) (H : x ≤ (hi k : ℝ)) :
    let (al,au,bl,bu) := tab k i
    (al:ℝ)≤|x-idx i| ∧ |x-idx i|≤au ∧ (bl:ℝ)≤row x (idx i) ∧ row x (idx i)≤bu := by
  have T : ∀ (k : Bool) (i : Fin 11), let (al,au,bl,bu) := tab k i; let j : ℚ := idx i
      let l := lo k; let h := hi k
      0≤l ∧ 0≤bl ∧ 0≤bu ∧ al≤max (l-j) (j-h) ∧ max (h-j) (j-l)≤au ∧
      bl^2≤l^2+min (j*l) (j*h)+j^2 ∧ h^2+max (j*l) (j*h)+j^2≤bu^2 := by decide +kernel
  obtain ⟨P,Z,W,A,B,C,D⟩ := T k i
  apply boxRow x (lo k) (hi k) (idx i) L H <;> first
    | exact_mod_cast P | exact_mod_cast Z | exact_mod_cast W | exact_mod_cast A
    | exact_mod_cast B | exact_mod_cast C | exact_mod_cast D
private def lower (i j : Fin 11) : ℚ :=
  (1+(tab0 i).1+(tab1 j).1)*(1+(tab0 i).2.2.1+(tab1 j).2.2.1)^2
private def upper (i j : Fin 11) : ℚ :=
  (1+(tab0 i).2.1+(tab1 j).2.1)*(1+(tab0 i).2.2.2+(tab1 j).2.2.2)^2
private lemma enclose (t : ℝ) (T : 0 < t) (P : t ^ 3 = 2) (i j : Fin 11) :
    (lower i j:ℝ)≤bound t (idx i) (idx j) ∧ bound t (idx i) (idx j)≤(upper i j:ℝ) := by
  obtain ⟨a,b,c,d⟩ := limits t T P
  obtain ⟨al,au,bl,bu⟩ := cert t false i (by norm_num [lo]; exact a.le)
    (by norm_num [hi]; exact b.le)
  obtain ⟨cl,cu,dl,du⟩ := cert (t^2) true j (by norm_num [lo]; exact c.le)
    (by norm_num [hi]; linarith)
  change (tab0 i).1≤|t-idx i| at al; change |t-idx i|≤((tab0 i).2.1:ℝ) at au
  change ((tab0 i).2.2.1:ℝ)≤row t (idx i) at bl; change row t (idx i)≤((tab0 i).2.2.2:ℝ) at bu
  change ((tab1 j).1:ℝ)≤|t^2-idx j| at cl; change |t^2-idx j|≤((tab1 j).2.1:ℝ) at cu
  change ((tab1 j).2.2.1:ℝ)≤row (t^2) (idx j) at dl
  change row (t^2) (idx j)≤((tab1 j).2.2.2:ℝ) at du
  have pos : ∀ (k : Bool) (i : Fin 11), 0≤(tab k i).1 ∧ 0≤(tab k i).2.2.1 := by decide +kernel
  have A : (0:ℝ)≤(tab0 i).1 := by exact_mod_cast (pos false i).1
  have B : (0:ℝ)≤(tab1 j).1 := by exact_mod_cast (pos true j).1
  have C : (0:ℝ)≤(tab0 i).2.2.1 := by exact_mod_cast (pos false i).2
  have D : (0:ℝ)≤(tab1 j).2.2.1 := by exact_mod_cast (pos true j).2
  dsimp only [lower,upper,bound]; simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_pow]
  constructor <;> gcongr <;> linarith
private noncomputable def beta (x : ℝ) : ℂ := ⟨-x/2,Real.sqrt 3*x/2⟩
private lemma normRow (x : ℝ) (i : ℤ) : ‖beta x-i‖=row x i := by
  rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]; apply congrArg Real.sqrt
  simp [beta,Complex.sub_re,Complex.sub_im]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),
    congrArg (fun y : ℝ ↦ y*(x^2/4)) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]

/-- **Translating both nonconstant powers by one minimizes the cubic Kronecker bound.**
For the real cube root $t$ of two, take the bases $(1,t-i,t^2-j)$ with $i,j$ integral.
Multiply the sums of the absolute values in the real embedding and the two nonreal ones,
and call this product $C(i,j)$. The minimum of $C$ lies strictly between 50 and 51 and
occurs only for $(i,j)=(1,1)$. For $z=(-t+\mathrm{i}\sqrt{3}\,t)/2$ we have $z^3=2$. The
unshifted basis gives $56<C(0,0)<57$, and the shift $(1,2)$ gives $61<C(1,2)<62$.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
Example 4.6, p. 12. Optimization over both independent integer translations is derived. -/
public theorem the_unique_optimal_pair_of_translations_in_the_pure_cubic_kronecker_bound
    (t : ℝ) (ht : 0 < t) (hc : t ^ 3 = 2) :
    let z : ℂ := ⟨-t/2,Real.sqrt 3*t/2⟩
    let C (i j : ℤ) := (1+|t-i|+|t^2-j|)*(1+‖z-i‖+‖z^2-j‖)^2
    z^3=2 ∧ 50<C 1 1 ∧ C 1 1<51 ∧ 56<C 0 0 ∧ C 0 0<57 ∧ 61<C 1 2 ∧ C 1 2<62 ∧
      ∀ i j, C 1 1≤C i j ∧ (C i j=C 1 1 ↔ i=1 ∧ j=1) := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have S : (beta t)^2=starRingEnd ℂ (beta (t^2)) := by
    apply Complex.ext
    · simp only [pow_two,Complex.mul_re,Complex.conj_re,beta]
      linear_combination -t^2/4*s
    · simp only [pow_two,Complex.mul_im,Complex.conj_im,beta]; ring
  have T : (beta t)^3=2 := by
    rw [pow_succ,S]; apply Complex.ext
    · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.re_ofNat,beta]
      linear_combination (t^3/4)*s+hc
    · simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.im_ofNat,beta]; ring
  let C (i j : ℤ) := (1+|t-i|+|t^2-j|)*(1+‖beta t-i‖+‖(beta t)^2-j‖)^2
  have F (i j : ℤ) : C i j=bound t i j := by
    dsimp only [C,bound]; rw [normRow,S,show starRingEnd ℂ (beta (t^2))-(j:ℂ)=
      starRingEnd ℂ (beta (t^2)-(j:ℂ)) by simp,Complex.norm_conj,normRow]
  have nums (i j : Fin 11) (l h : ℕ) (L : (l:ℚ)<lower i j) (H : upper i j<(h:ℚ)) :
      (l:ℝ)<C (idx i) (idx j) ∧ C (idx i) (idx j)<h := by
    rw [F]; obtain ⟨A,B⟩ := enclose t ht hc i j
    exact ⟨lt_of_lt_of_le (by exact_mod_cast L) A,lt_of_le_of_lt B (by exact_mod_cast H)⟩
  have A := nums 5 5 50 51 (by decide +kernel) (by decide +kernel)
  have B := nums 4 4 56 57 (by decide +kernel) (by decide +kernel)
  have D := nums 5 6 61 62 (by decide +kernel) (by decide +kernel)
  refine ⟨T,A.1,A.2,B.1,B.2,D.1,D.2,fun i j ↦ ?_⟩
  change C 1 1≤C i j ∧ (C i j=C 1 1 ↔ _)
  by_cases E : i=1 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := E; simp
  · have K : 51<C i j := by
      by_contra! small; have Sm := small; rw [F] at Sm
      obtain ⟨I,J,K,L⟩ := outer t ht hc i j Sm
      let x : Fin 11 := ⟨(i+4).toNat,by omega⟩; let y : Fin 11 := ⟨(j+4).toNat,by omega⟩
      have X : idx x=i := by change ((i+4).toNat:ℤ)-4=i; omega
      have Y : idx y=j := by change ((j+4).toNat:ℤ)-4=j; omega
      have cert : ∀ i j : Fin 11, ¬(idx i=1 ∧ idx j=1) → 51<lower i j := by decide +kernel
      have Z := cert x y (by simpa only [X,Y] using E); have V := (enclose t ht hc x y).1
      rw [X,Y] at V; exact (not_lt_of_ge Sm) (lt_of_lt_of_le (by exact_mod_cast Z) V)
    have Z := (show C 1 1<51 from A.2).trans K
    exact ⟨Z.le,iff_of_false Z.ne' E⟩

end MetaMathlibExt
