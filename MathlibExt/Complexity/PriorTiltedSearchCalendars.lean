/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Threshold orders behind prior-tilted search calendars

Motivation (not formalized here). A hidden target is at one of two sites, and an unsuccessful
test costs one turn. At the true site successive tests independently fail with probability
$x$ or $y$, both in $(0,1)$. The reward masses of the next tests after $i$ and $j$ misses are
proportional to $O(1-x)x^i$ and $(1-y)y^j$, where $O$ is the prior odds, and ordering the two
decreasing sequences gives a search calendar. Taking logarithms, a log-odds boost $s$ to site
one turns the comparison into the relation $ia-j\le u+sb$ of
`prior_tilted_search_calendars`, with $a=\log x/\log y$, $b=-1/\log y$ and
$u=b\log(O(1-x)/(1-y))$, ties going to site one; conversely $y=e^{-1/b}$, $x=e^{-a/b}$ and
$O=e^{u/b}(1-y)/(1-x)$. Read this way, the theorem says that two calendars identify $x$, $y$
and $O$ when $a$ is irrational, while for rational $a$ nearby distinct parameters give the same
calendars at every boost of a finite menu. Neither this reading nor the optimality of the
greedy order is proved in this file.
-/

@[expose] public section
namespace MathlibExt.Probability
open Filter Set Topology Finset

private theorem ladder {a v w : ℝ} (pa : 0 < a) (irr : Irrational a) (vw : v < w) :
    ∃ i j : ℕ,v<(i:ℝ)*a-j ∧ (i:ℝ)*a-j<w := by
  let d := min 1 (w-v); have pd : 0<d := lt_min zero_lt_one (sub_pos.mpr vw)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have pn : 0<n := by exact_mod_cast (div_pos zero_lt_one pd).trans hn
  obtain ⟨j,k,hk,_,ab⟩ := Real.exists_int_int_abs_mul_sub_le a pn
  have inv : 1/((n:ℝ)+1)<d := (div_lt_iff₀ (by positivity)).mpr (by
    have z := (div_lt_iff₀ pd).mp hn; linarith only [z,pd])
  have tight := abs_lt.mp (ab.trans_lt inv)
  have pr : (0:ℝ)<k := by exact_mod_cast hk
  have pj : 0≤j := by
    by_contra! neg; have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    have md : d≤1 := min_le_left ..; nlinarith only [mul_pos pr pa,e,md,tight.2]
  lift j to ℕ using pj; lift k to ℕ using hk.le
  let x := (k:ℝ)*a-j
  have non : x≠0 := by
    intro h; apply irr.ne_rational (j:ℤ) (k:ℤ); push_cast
    apply (eq_div_iff (show (k:ℝ)≠0 by exact_mod_cast (show k≠0 by omega))).mpr
    dsimp only [x] at h; linarith only [h]
  have grid (p t : ℝ) (pp : 0<p) (pt : 0≤t) :
      ∃ m : ℕ,t<(m:ℝ)*p ∧ (m:ℝ)*p≤t+p := by
    let m := ⌊t/p⌋₊; have h := Nat.floor_le (div_nonneg pt pp.le)
    have b := Nat.lt_floor_add_one (t/p)
    refine ⟨m+1,?_,?_⟩
    · push_cast; exact (div_lt_iff₀ pp).mp b
    · have q := (le_div_iff₀ pp).mp h; push_cast; dsimp only [m]; linarith only [q]
  have width : |x|<w-v := (ab.trans_lt inv).trans_le (min_le_right ..)
  rcases lt_or_gt_of_ne non with neg|pos
  · obtain ⟨J,pJ⟩ := exists_nat_gt (w/a); have b := (div_lt_iff₀ pa).mp pJ
    obtain ⟨m,lo,hi⟩ := grid (-x) ((J:ℝ)*a-w) (neg_pos.mpr neg) (by linarith)
    have u := (abs_lt.mp width).1; refine ⟨J+m*k,m*j,?_,?_⟩ <;> push_cast <;>
      dsimp only [x] at lo hi u <;> nlinarith only [lo,hi,u]
  · obtain ⟨J,pJ⟩ := exists_nat_gt (-v); obtain ⟨m,lo,hi⟩ := grid x (v+J) pos (by linarith)
    have u := (abs_lt.mp width).2; refine ⟨m*k,m*j+J,?_,?_⟩ <;> push_cast <;>
      dsimp only [x] at lo hi u <;> nlinarith only [lo,hi,u]

private theorem different {a b u v : ℝ} (pa : 0 < a) (ab : a < b) :
    ∃ i j : ℕ,(i:ℝ)*a-j≤u ∧ v<(i:ℝ)*b-j := by
  let h := (a+b)/2; let d := (b-a)/2; have ph : 0<h := by dsimp [h]; linarith
  have pd : 0<d := by dsimp [d]; linarith
  obtain ⟨i,K⟩ := exists_nat_gt ((|u|+|v|+2)/d); have large := (div_lt_iff₀ pd).mp K
  let j := ⌊(i:ℝ)*h⌋₊; have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg i) ph.le)
  have r := Nat.lt_floor_add_one ((i:ℝ)*h); dsimp [h,d] at l r large
  refine ⟨i,j,?_,?_⟩ <;> dsimp only [j,h] <;>
    nlinarith only [large,l,r,neg_abs_le u,le_abs_self v,abs_nonneg u,abs_nonneg v]

/-- **Two threshold orders with an irrational positive slope fix slope, offset and scale.**
For real numbers $a,b,u,s$ and natural numbers $i,j$, consider the relation
$ia-j\le u+sb$. Say that two triples $(a,b,u)$ and $(A,B,U)$ of real numbers agree at $s$
when, for every pair $(i,j)$ of natural numbers, $ia-j\le u+sb$ holds exactly when
$iA-j\le U+sB$ holds. Then:
- if $a>0$, $A>0$, $a$ is irrational, $d>0$, and $(a,b,u)$ and $(A,B,U)$ agree at $0$ and at
  $d$, then $a=A$, $b=B$ and $u=U$ (with $b,B,u,U$ arbitrary real numbers);
- if $a=h/k$ with $h,k$ natural numbers and $k\ge1$, then for all real $b,u$, every finite set
  $S$ of real numbers and every $\varepsilon>0$, there are $B$ with $b<B<b+\varepsilon$ and $U$
  with $u<U<u+\varepsilon$ such that $(a,b,u)$ and $(a,B,U)$ agree at every $s\in S$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent failures in each site
calendar. The two-boost identification and finite-menu aliases are proved here. -/
theorem prior_tilted_search_calendars :
    let cut := fun (a b u s : ℝ) (i j : ℕ) => (i:ℝ)*a-j≤u+s*b
    let agree := fun a b u A B U s => ∀ i j,cut a b u s i j ↔ cut A B U s i j
    (∀ a A b B u U d : ℝ,0<a → 0<A → Irrational a → 0<d →
      agree a b u A B U 0 → agree a b u A B U d → a=A ∧ b=B ∧ u=U) ∧
      ∀ h k : ℕ,0<k → ∀ b u : ℝ,∀ S : Finset ℝ,∀ e>0,∃ B∈Ioo b (b+e),∃ U∈Ioo u (u+e),
        ∀ s∈S,agree ((h:ℝ)/k) b u ((h:ℝ)/k) B U s := by
  classical
  intro cut agree; constructor
  · intro a A b B u U d pa pA irr pd same shifted
    have zero (i j : ℕ) : (i:ℝ)*a-j≤u ↔ (i:ℝ)*A-j≤U := by simpa [cut] using same i j
    have slope : a=A := by
      by_contra! ne; rcases lt_or_gt_of_ne ne with lt|gt
      · obtain ⟨i,j,x,y⟩ := different (u:=u) (v:=U) pa lt; exact y.not_ge ((zero i j).mp x)
      · obtain ⟨i,j,x,y⟩ := different (u:=U) (v:=u) pA gt; exact y.not_ge ((zero i j).mpr x)
    subst A
    have sameCut (r t : ℝ) (obs : ∀ i j : ℕ,(i:ℝ)*a-j≤r ↔ (i:ℝ)*a-j≤t) : r=t := by
      by_contra! ne; rcases lt_or_gt_of_ne ne with lt|gt
      · obtain ⟨i,j,x,y⟩ := ladder pa irr lt; exact x.not_ge ((obs i j).mpr y.le)
      · obtain ⟨i,j,x,y⟩ := ladder pa irr gt; exact x.not_ge ((obs i j).mp y.le)
    have z := sameCut u U zero; have zz := sameCut _ _ (fun i j => shifted i j)
    exact ⟨rfl,mul_left_cancel₀ pd.ne' (by linarith only [zz,z]),z⟩
  · intro h k pk b u S e pe; let M := 1+∑ s∈S,|s|
    have big s (hs : s∈S) : 0<M+s := by
      have z := single_le_sum (fun t _ => abs_nonneg t) hs
      dsimp only [M]; linarith only [z,neg_abs_le s]
    have pm : 0<M := by
      have z := sum_nonneg (s:=S) (fun s _ => abs_nonneg s); dsimp only [M]; linarith
    let t := fun s => (k:ℝ)*(u+s*b)
    have next s : t s<(⌊t s⌋:ℝ)+1 := Int.lt_floor_add_one _
    have stay : ∀ᶠ v in 𝓝 (0:ℝ),∀ s∈S,t s+(k:ℝ)*v*(M+s)<(⌊t s⌋:ℝ)+1 := by
      apply S.eventually_all.mpr; intro s _
      have cont : ContinuousAt (fun v : ℝ => t s+(k:ℝ)*v*(M+s)) 0 := by fun_prop
      exact cont.tendsto.eventually_lt_const (by simp)
    obtain ⟨δ,pδ,good⟩ := Metric.eventually_nhds_iff.mp stay
    let v := min δ (min e (e/M))/2
    have pv : 0<v := half_pos (lt_min pδ (lt_min pe (div_pos pe pm)))
    have lt := half_lt_self (lt_min pδ (lt_min pe (div_pos pe pm)))
    have vd : v<δ := lt.trans_le (min_le_left ..)
    have ve : v<e := lt.trans_le ((min_le_right ..).trans (min_le_left ..))
    have vm : v*M<e := (lt_div_iff₀ pm).mp (lt.trans_le ((min_le_right ..).trans (min_le_right ..)))
    refine ⟨b+v,⟨by linarith,by linarith⟩,u+v*M,⟨by linarith [mul_pos pv pm],by linarith⟩,?_⟩
    intro s hs i j; let z : ℤ := (i:ℤ)*h-(j:ℤ)*k
    have pk' : (0:ℝ)<k := by exact_mod_cast pk
    have rule a B : cut ((h:ℝ)/k) B a s i j ↔ (z:ℝ)≤(k:ℝ)*(a+s*B) := by
      dsimp only [cut,z]; push_cast; rw [←mul_le_mul_iff_left₀ pk']; field_simp
    rw [rule,rule]
    have ub := good (y:=v) (by simpa only [Real.dist_eq,sub_zero,abs_of_pos pv] using vd) s hs
    have val : (k:ℝ)*(u+v*M+s*(b+v))=t s+(k:ℝ)*v*(M+s) := by dsimp only [t]; ring
    rw [val]; change (z:ℝ)≤t s ↔ _; constructor
    · intro q; linarith only [q,mul_pos (mul_pos pk' pv) (big s hs)]
    · intro q; have bound : z<⌊t s⌋+1 := by exact_mod_cast q.trans_lt ub
      exact Int.le_floor.mp (by omega)

end MathlibExt.Probability
