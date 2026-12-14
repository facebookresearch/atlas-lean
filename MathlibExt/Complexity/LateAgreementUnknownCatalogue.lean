/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset Matrix

private theorem amplitudes {n : ℕ} (z : Fin n → ℝ) (sep : Function.Injective z)
    (v w : Fin n → ℝ) (eq : ∀ k : Fin n,(∑ i,(1-z i)^k.val*v i)=∑ i,(1-z i)^k.val*w i) : v=w := by
  let t := fun i => 1-z i
  have inj : Function.Injective t := fun _ _ e => sep (by dsimp only [t] at e; linarith only [e])
  have det : (vandermonde t).transpose.det≠0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr inj
  exact Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)) (funext eq)

/-- **A single late agreement audit separates return-gap catalogues of unknown size.**
With probability $s$ a process refreshes to an independent stationary label, otherwise
it holds the old one. A delayed return survey keeps only tracks whose first step left
the initial label. Its further survival across $k$ steps is $R_k$ below. A rate class
has pole $z_i=sp_i$, multiplicity $m_i$, and stationary mass $m_i p_i$. Take a common
distinct pole roster for the competing fits; unused classes can be given multiplicity
zero. $K=1-\sum_i m_i p_i^2$ and $L$ is the unconditional disagreement probability at
one independently chosen positive lag $h$. Agreement of $R_k$ on the first $n$ bins
and of this single $L$ identifies the total number of labels without supplying it
in advance. No separate inverse with known roster size is claimed. Dropping $L$ can hide
an unbounded catalogue enlargement
*with heterogeneous masses*: a two-name population and another with $3(n+2)$ names
have exactly the same conditional gap law at every depth. Both have two distinct poles.
The larger roster refreshes half the time, the smaller one strictly less. The last
construction lists the class masses as per-name probabilities; the two equal unscaled
class departure weights give the same half-and-half conditional mixture in each fit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent refresh decisions and
independent replacement draws. The one-lag calibration and unbounded heterogeneous catalogue
alias are proved here. -/
theorem late_agreement_unknown_catalogue :
    let prob := fun (z s : ℝ) => z/s
    let amp := fun (z s m : ℝ) => m*prob z s*(1-prob z s)
    let K := fun {n : ℕ} (z m : Fin n → ℝ) s => ∑ i,amp (z i) s (m i)
    let R := fun {n : ℕ} (z m : Fin n → ℝ) s k => ∑ i,(1-z i)^k*(amp (z i) s (m i)/K z m s)
    let L := fun {n : ℕ} (z m : Fin n → ℝ) s h => K z m s*(1-(1-s)^h)
    (∀ {n : ℕ} (z : Fin n → ℝ),Function.Injective z → ∀ s S : ℝ,s∈Ioc (0:ℝ) 1 → S∈Ioc (0:ℝ) 1 →
      (∀ i,0<z i ∧ z i<s ∧ z i<S) → ∀ m M : Fin n → ℝ,(∀ i,0≤m i ∧ 0≤M i) →
      (∑ i,m i*prob (z i) s)=1 → (∑ i,M i*prob (z i) S)=1 → ∀ h : ℕ,0<h →
      (∀ k<n,R z m s k=R z M S k) → L z m s h=L z M S h → (∑ i,m i)=∑ i,M i) ∧
      ∀ n : ℕ,let b := (n:ℝ)+2; let a := 2*b
        ∃ r z s : ℝ,1<r ∧ 0<z ∧ s∈Ioo (0:ℝ) (1/2) ∧ r*z<s ∧
          prob z s+prob (r*z) s=1 ∧ a*prob z (1/2)+b*prob (r*z) (1/2)=1 ∧
          amp z s 1=amp (r*z) s 1 ∧ amp z (1/2) a=amp (r*z) (1/2) b := by
  classical
  intro prob amp K R L; constructor
  · intro n z sep s S ps pS bounds m M counts one two h ph reads cal
    let mass := fun (m : Fin n → ℝ) (s : ℝ) i => m i*prob (z i) s
    let q := fun (m : Fin n → ℝ) (s : ℝ) i => amp (z i) s (m i)/K z m s
    have same := amplitudes z sep (q m s) (q M S) (fun k => reads k k.isLt)
    have positive (v : Fin n → ℝ) (r : ℝ) (live : 0<r) (few : ∀ i,z i<r) (nn : ∀ i,0≤v i)
        (unit : (∑ i,v i*prob (z i) r)=1) : 0<K z v r := by
      have p i : 0≤v i*prob (z i) r := mul_nonneg (nn i) (div_nonneg (bounds i).1.le live.le)
      have nz : ∃ i,0<v i*prob (z i) r := by
        by_contra! no; have zz := sum_eq_zero (s:=univ) (fun i _ => le_antisymm (no i) (p i))
        linarith only [zz,unit]
      obtain ⟨i,hi⟩ := nz
      apply Finset.sum_pos' (fun j _ =>
        mul_nonneg (p j) (sub_nonneg.mpr ((div_lt_one live).mpr (few j)).le))
      exact ⟨i,mem_univ _,mul_pos hi (sub_pos.mpr ((div_lt_one live).mpr (few i)))⟩
    have ks := positive m s ps.1 (fun i => (bounds i).2.1) (fun i => (counts i).1) one
    have kS := positive M S pS.1 (fun i => (bounds i).2.2) (fun i => (counts i).2) two
    have rule (v w : Fin n → ℝ) (a b : ℝ) (pa : a∈Ioc (0:ℝ) 1) (pb : b∈Ioc (0:ℝ) 1)
        (lt : a<b) (cap : ∀ i,z i<a) (nn : ∀ i,0≤w i) (ka : 0<K z v a) (kb : 0<K z w b)
        (u : (∑ i,mass v a i)=1) (t : (∑ i,mass w b i)=1) (qr : q v a=q w b)
        (obs : L z v a h=L z w b h) : False := by
      have inc := pow_lt_pow_left₀ (sub_lt_sub_left lt 1) (sub_nonneg.mpr pb.2) ph.ne'
      have zz : 0<1-(1-a)^h :=
        sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr pa.2) (by linarith [pa.1]) ph.ne')
      have kk : K z w b<K z v a := by
        by_contra! le; have e := mul_lt_mul_of_pos_left (sub_lt_sub_left inc 1) kb
        have f := mul_le_mul_of_nonneg_right le zz.le
        dsimp only [L] at obs; linarith only [e,f,obs]
      have cmp i : mass w b i≤mass v a i ∧ (0<w i → mass w b i<mass v a i) := by
        have left : 0<1-z i/a := sub_pos.mpr ((div_lt_one pa.1).mpr (cap i))
        have right := (div_lt_div_iff_of_pos_left (bounds i).1 pb.1 pa.1).mpr lt
        have p : 0≤mass w b i := mul_nonneg (nn i) (div_nonneg (bounds i).1.le pb.1.le)
        have rel := (div_eq_div_iff ka.ne' kb.ne').mp (congrFun qr i)
        change mass v a i*(1-z i/a)*K z w b=mass w b i*(1-z i/b)*K z v a at rel
        have price : K z w b*(1-z i/a)<K z v a*(1-z i/b) :=
          (mul_lt_mul_of_pos_right kk left).trans
            (mul_lt_mul_of_pos_left (sub_lt_sub_left right 1) ka)
        have den := mul_pos kb left
        constructor
        · apply (mul_le_mul_iff_left₀ den).mp
          linarith only [rel,mul_le_mul_of_nonneg_left price.le p]
        · intro pw; apply (mul_lt_mul_iff_left₀ den).mp
          nlinarith only [rel,mul_lt_mul_of_pos_left price (mul_pos pw (div_pos (bounds i).1 pb.1))]
      have nz : ∃ i,0<w i := by
        by_contra! no; have zero := sum_eq_zero (s:=univ) (f:=mass w b) (fun i _ => by
          dsimp only [mass]; rw [le_antisymm (no i) (nn i),zero_mul]); linarith only [t,zero]
      obtain ⟨i,pi⟩ := nz
      have bad := sum_lt_sum (s:=univ) (fun j _ => (cmp j).1) ⟨i,mem_univ _,(cmp i).2 pi⟩
      linarith only [u,t,bad]
    have eq : s=S := by
      rcases lt_trichotomy s S with lt|eq|gt
      · exact False.elim (rule m M s S ps pS lt (fun i => (bounds i).2.1)
          (fun i => (counts i).2) ks kS one two same cal)
      · exact eq
      · exact False.elim (rule M m S s pS ps gt (fun i => (bounds i).2.2)
          (fun i => (counts i).1) kS ks two one same.symm cal.symm)
    subst S; have live : 0<1-(1-s)^h :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ps.2) (by linarith [ps.1]) ph.ne')
    have eqK := mul_right_cancel₀ live.ne' cal; apply sum_congr rfl; intro i _
    have z := (div_eq_div_iff ks.ne' kS.ne').mp (congrFun same i); rw [eqK] at z
    have e := mul_right_cancel₀ kS.ne' z
    exact mul_right_cancel₀ (div_pos (bounds i).1 ps.1).ne'
      (mul_right_cancel₀ (sub_pos.mpr ((div_lt_one ps.1).mpr (bounds i).2.1)).ne' e)
  · intro n b a; let U := a*(a-1); let D := b*(b-1); let r := Real.sqrt (U/D)
    have b1 : 1<b := by dsimp [b]; linarith [Nat.cast_nonneg n (α:=ℝ)]
    have d : 0<D := mul_pos (by linarith) (by linarith)
    have gt : D<U := by dsimp only [D,U,a]; nlinarith only [b1,sq_nonneg (b-1)]
    have rr : r^2*D=U := by
      rw [show r^2=U/D from Real.sq_sqrt (div_pos (d.trans gt) d).le,div_mul_cancel₀ _ d.ne']
    have pr : 1<r := (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr (by
      rw [one_pow]; exact (one_lt_div d).mpr gt)
    let T := a+r*b; let z := 1/(2*T); let s := (1+r)*z
    have pT : 0<T := by dsimp only [T,a]; positivity
    have pz : 0<z := div_pos (by norm_num) (by positivity)
    have ps : 0<s := mul_pos (by linarith) pz
    have tz : 2*T*z=1 := by dsimp only [z]; field_simp
    have us : s<1/2 := by
      have v : 1+r<T := by
        dsimp only [T,a]; nlinarith only [b1,mul_pos (sub_pos.mpr b1) (zero_lt_one.trans pr)]
      dsimp only [s]; nlinarith only [mul_lt_mul_of_pos_right v pz,tz]
    refine ⟨r,z,s,pr,pz,⟨ps,us⟩,by dsimp only [s]; linarith only [pz],?_,?_,?_,?_⟩
    · dsimp only [prob,s]; field_simp
    · dsimp only [prob,T] at tz ⊢; linarith only [tz]
    · dsimp only [amp,prob,s]; field_simp; ring
    · have eq : a*(T-1)=b*r*(T-r) := by dsimp only [T,D,U] at rr ⊢; linarith only [rr]
      have p1 : prob z (1/2)=1/T := by dsimp only [prob,z]; ring
      have p2 : prob (r*z) (1/2)=r/T := by dsimp only [prob,z]; ring
      dsimp only [amp]; rw [p1,p2]; field_simp [pT.ne']; linarith only [eq]

end MathlibExt.Probability
