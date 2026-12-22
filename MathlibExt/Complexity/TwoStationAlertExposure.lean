/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem atPeak (V : ℕ → ℝ) (j : ℕ)
    (left : ∀ k, k < j → V k < V (k + 1)) (right : ∀ k, j ≤ k → V (k + 1) < V k) :
    ∀ k,k≠j → V k<V j := by
  intro k ne; rcases lt_or_gt_of_ne ne with h|h
  · have grow {b : ℕ} (p : k<b) (q : b≤j) : V k<V b := by
      induction b,p using Nat.le_induction with
      | base => exact left k (by omega)
      | succ n hn ih => exact (ih (by omega)).trans (left n (by omega))
    exact grow h le_rfl
  · induction k,h using Nat.le_induction with
    | base => exact right j le_rfl
    | succ n hn ih => exact (right n (by omega)).trans (ih (by omega))

/-- **A perfect common mode can remove every interior optimum of a two-station alert system.**
An alert needs at least one positive reading at each of two stations. Divide $2b$ independent
readings as $b-j,b+j$, $0\le j<b$. When a true signal is missed with probability $a$ and
an absent signal gives no response with probability $c$, $0<a<c<1$, every split uniquely
maximizes the true-alert rate minus a suitable positive multiple of the false-alert rate.
In contrast, keep absence at $a$, and on a present signal use perfect detection for the
whole batch except with probability $t$, in which case the miss chance is $c$. Even for
$0<t<1$ and $tc<a$ (better individual sensitivity), every nonendpoint split loses to a
neighbor for every real cost. The decreasing alert probabilities mean these intermediate
splits are not simply dominated. The common mode is sampled once, not once per reading.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides the independent finite trials in each
station. The exposure criterion and batch-mode reversal are local. -/
theorem two_station_alert_exposure (b : ℕ) (hb : 3 ≤ b) (a c t : ℝ)
    (pa : 0 < a) (ac : a < c) (uc : c < 1) (pt : 0 < t) (avg : t * c < a) :
    let A := fun (q : ℝ) (j : ℕ) => (1-q^(b-j))*(1-q^(b+j))
    let U := fun z j => A a j-z*A c j
    let V := fun z j => (1-t)+t*A c j-z*A a j
    (∀ j<b,∃ z>0,∀ k<b,k≠j → U z k<U z j) ∧
      (∀ z : ℝ,∀ j,0<j → j+1<b → V z j<V z (j-1) ∨ V z j<V z (j+1)) ∧
      (∀ i j,i<j → j<b → A a j<A a i ∧ (1-t)+t*A c j<(1-t)+t*A c i) ∧
      (1-a<1-t*c ∧ 1-t<1 ∧ ∃ j,0<j ∧ j+1<b) := by
  intro A U V
  have pc := pa.trans ac; have ua := ac.trans uc
  let D := fun (q : ℝ) (k : ℕ) => q⁻¹^k-q^(k+1)
  let H := fun q : ℝ => q^b*(1-q)/q
  let B := fun (q : ℝ) (j : ℕ) => 1+q^(2*b)-q^b*(q^j+q⁻¹^j)
  have phys q (pq : 0<q) j (jb : j≤b) : A q j=B q j := by
    have e : q^(b-j)*q^j=q^b := by rw [←pow_add,Nat.sub_add_cancel jb]
    have p := pow_ne_zero j pq.ne'; dsimp only [A,B]; rw [pow_add,inv_pow]
    have e2 : q^(2*b)=q^b*q^b := by rw [two_mul,pow_add]
    rw [e2]; field_simp; linear_combination (q^b*q^j-1)*e
  have dp q (p : 0<q) (u : q<1) j : 0<D q j := by
    have hi : 1≤q⁻¹ := (one_le_inv₀ p).mpr u.le
    exact sub_pos.mpr ((pow_lt_one₀ p.le u (by omega : j+1≠0)).trans_le (one_le_pow₀ hi))
  have hp q (p : 0<q) (u : q<1) : 0<H q := div_pos (mul_pos (pow_pos p _) (sub_pos.mpr u)) p
  have change q (p : 0<q) j : B q j-B q (j+1)=H q*D q j := by
    dsimp only [B,H,D]; simp only [pow_succ]; field_simp; ring
  let f := fun (q : ℝ) n => D q (n+1)/D q n
  have recu q (p : 0<q) (u : q<1) n : f q (n+1)=q+q⁻¹-(f q n)⁻¹ := by
    have e : D q (n+2)=(q+q⁻¹)*D q (n+1)-D q n := by
      dsimp only [D]; simp only [pow_succ]; field_simp; ring
    dsimp only [f]; rw [e,inv_div]; field_simp [(dp q p u (n+1)).ne']
  have scale : c+c⁻¹<a+a⁻¹ := by
    have prod : a*c<1 := (mul_lt_mul_of_pos_right ua pc).trans_le (by simpa using uc.le)
    have more := mul_pos (sub_pos.mpr ac) (sub_pos.mpr prod)
    field_simp; nlinarith only [more]
  have ordered n : f c n<f a n := by
    induction n with
    | zero =>
      have start q (p : 0<q) (u : q<1) : f q 0=q+q⁻¹+1 := by
        dsimp only [f,D]; simp only [pow_zero,pow_succ]; field_simp; ring
      rw [start c pc uc,start a pa ua]; linarith only [scale]
    | succ n ih =>
      rw [recu a pa ua,recu c pc uc]
      have z : 0<f c n := div_pos (dp c pc uc _) (dp c pc uc _)
      have inv := (inv_lt_inv₀ (z.trans ih) z).mpr ih
      linarith only [scale,inv]
  let R := fun n => (H a*D a n)/(H c*D c n)
  have rp n : 0<R n := div_pos (mul_pos (hp a pa ua) (dp a pa ua n))
    (mul_pos (hp c pc uc) (dp c pc uc n))
  have ratio : StrictMono R := by
    apply strictMono_nat_of_lt_succ; intro n
    have less := (div_lt_div_iff₀ (dp c pc uc n) (dp a pa ua n)).mp (ordered n)
    apply (div_lt_div_iff₀ (mul_pos (hp c pc uc) (dp c pc uc n))
      (mul_pos (hp c pc uc) (dp c pc uc (n+1)))).mpr
    nlinarith only [mul_lt_mul_of_pos_left less (mul_pos (hp a pa ua) (hp c pc uc))]
  have card n : H a*D a n=R n*(H c*D c n) :=
    (div_mul_cancel₀ _ (mul_pos (hp c pc uc) (dp c pc uc n)).ne').symm
  let L := fun (z : ℝ) j => B a j-z*B c j
  have step z k : L z k-L z (k+1)=(R k-z)*(H c*D c k) := by
    dsimp only [L]; linear_combination change a pa k-z*change c pc k+card k
  constructor
  · intro j jb; let z := if j=0 then R 0/2 else (R (j-1)+R j)/2
    have above : z<R j := by
      by_cases e : j=0
      · subst j; simp only [z,ite_eq_left rfl]; linarith only [rp 0]
      · simp only [z,ite_eq_right e]; linarith only [ratio (show j-1<j by omega)]
    have price : 0<z := by dsimp only [z]; split <;> positivity [rp 0,rp (j-1),rp j]
    refine ⟨z,price,?_⟩; intro k kb ne; dsimp only [U]; rw [phys _ pa _ kb.le,phys _ pc _ kb.le,
      phys _ pa _ jb.le,phys _ pc _ jb.le]; apply atPeak (L z) j _ _ k ne
    · intro n lt; have lo : R n≤R (j-1) := ratio.monotone (by omega)
      have cheap : R n<z := by
        dsimp only [z]; rw [ite_eq_right (by omega)]; linarith only [lo,ratio (show j-1<j by omega)]
      exact sub_neg.mp ((step z n).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr cheap)
        (mul_pos (hp c pc uc) (dp c pc uc n))))
    · intro n le; have strict := above.trans_le (ratio.monotone le)
      exact sub_pos.mp ((step z n).symm ▸ mul_pos (sub_pos.mpr strict)
        (mul_pos (hp c pc uc) (dp c pc uc n)))
  · refine ⟨?_,?_,⟨by linarith only [avg],by linarith only [pt],1,by decide,by omega⟩⟩
    · intro z j jp jb
      have mov k (hk : k+1<b) : V z k-V z (k+1)=(t-z*R k)*(H c*D c k) := by
        dsimp only [V]; rw [phys _ pa _ (by omega),phys _ pc _ (by omega),
          phys _ pa _ hk.le,phys _ pc _ hk.le]
        linear_combination t*change c pc k-z*change a pa k-z*card k
      have before := mov (j-1) (by omega); rw [show j-1+1=j by omega] at before
      have after := mov j jb
      by_cases e : z*R (j-1)<t
      · left; exact sub_pos.mp (before.symm ▸ mul_pos (sub_pos.mpr e)
          (mul_pos (hp c pc uc) (dp c pc uc _)))
      · right; have zz : 0<z := by
          by_contra! n
          linarith only [not_lt.mp e,pt,mul_nonpos_of_nonpos_of_nonneg n (rp (j-1)).le]
        have big := (not_lt.mp e).trans_lt (mul_lt_mul_of_pos_left (ratio (show j-1<j by omega)) zz)
        exact sub_neg.mp (after.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr big)
          (mul_pos (hp c pc uc) (dp c pc uc _))))
    · intro i j ij jb
      have falling q (p : 0<q) (u : q<1) : StrictAnti (B q) := by
        apply strictAnti_nat_of_succ_lt; intro k; apply sub_pos.mp; rw [change q p k]
        exact mul_pos (hp q p u) (dp q p u k)
      rw [phys _ pa _ jb.le,phys _ pa _ (by omega),phys _ pc _ jb.le,phys _ pc _ (by omega)]
      exact ⟨falling a pa ua ij,by linarith only [mul_lt_mul_of_pos_left (falling c pc uc ij) pt]⟩

end MathlibExt.Probability
