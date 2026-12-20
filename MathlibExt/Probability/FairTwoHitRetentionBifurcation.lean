/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Fair thinning of a two-hit source with two heavy labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan bounds source atom masses. The selective retention problem
with equal single-label marginals and the two support transitions are local.
-/

@[expose] public section

namespace MathlibExt.Probability.FairTwoHitRetentionBifurcation

open Finset

/-- **Fair retained pair masses for two heavy labels and a class of light labels.**
There are $n$ light labels of weight $a$ and two heavy labels of weight $b$. Only
unordered pairs of distinct labels can occur; their available masses are products of
weights, before a common normalization. A symmetric light-light table $L$ has zero
diagonal. Vectors $x,y$ give the masses incident to each heavy label from the light
labels, and $z$ is the mass of the heavy-heavy pair. A thinning is fair at degree $r$
when it respects every supply and gives each label the same total incident mass $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan bounds atoms of finite sources. The fair submass of the
two-hit product source is defined here. -/
def fair {n : ℕ} (a b r : ℝ) (L : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (z : ℝ) : Prop :=
  (∀ i j, L i j = L j i ∧ L i j ∈ Set.Icc 0 (a^2 - if i=j then a^2 else 0)) ∧
  (∀ i, x i ∈ Set.Icc 0 (a*b) ∧ y i ∈ Set.Icc 0 (a*b)) ∧ z ∈ Set.Icc 0 (b^2) ∧
  (∀ i, (∑ j,L i j)+x i+y i = r) ∧ (∑ i,x i)+z = r ∧ (∑ i,y i)+z = r

/-- **Increasing the heavy weights first expels their mutual pair and then allows no splits.**
Take $n=2m$ light labels with $m≥2$ and two heavy labels. Their weights are $0<a≤b$,
respectively.
Write $K=(n-1)a^2$, $g=K/(n-2)$, and $c=\min(ab,g)$. The largest fair retained degree is
$K+2c$. It is attained with every light pair full, each light-heavy mass $c$, and mutual
heavy mass $K-(n-2)c$. Every maximizing thinning saturates every light pair and has this
same heavy-heavy mass. An optimum in which each light label sends to at most one heavy
label exists exactly when $ab≥2g$. The weights are unnormalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan describes finite sources with a bounded largest atom.
These two transitions for fair pair retention are proved here. -/
theorem regimes (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 < a) (ab : a ≤ b) :
    let n := m+m; let N : ℝ := n; let K := (N-1)*a^2; let g := K/(N-2)
    let c := min (a*b) g; let r := K+2*c; let z := K-(N-2)*c
    let cap := fun i j : Fin n ↦ a^2 - if i=j then a^2 else 0
    fair a b r cap (fun _ ↦ c) (fun _ ↦ c) z ∧
      (∀ R L x y h, fair (n := n) a b R L x y h → R ≤ r ∧
        (R=r → L=cap ∧ h=z ∧ ∀ i,x i+y i=2*c)) ∧
      ((∃ L x y h, fair (n := n) a b r L x y h ∧ ∀ i, x i=0 ∨ y i=0) ↔ 2*g ≤ a*b) := by
  dsimp only
  let n := m+m; let N : ℝ := n; let K := (N-1)*a^2; let g := K/(N-2)
  let c := min (a*b) g; let r := K+2*c; let z := K-(N-2)*c
  let cap := fun i j : Fin n ↦ a^2 - if i=j then a^2 else 0
  have N4 : 4 ≤ N := by dsimp [N,n]; exact_mod_cast (by omega : 4 ≤ m+m)
  have den : 0 < N-2 := by linarith
  have geq : g*(N-2)=K := div_mul_cancel₀ _ den.ne'
  have sq : 0 < a^2 := sq_pos_of_pos ha
  have ag : a^2 ≤ g := (le_div_iff₀ den).2 (by dsimp [K]; nlinarith only [sq])
  have cross : a^2 ≤ a*b := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ab)]
  have ca : a^2 ≤ c := le_min cross ag
  have cp : 0 < c := sq.trans_le ca
  have bu : c ≤ a*b := min_le_left _ _; have bg : c ≤ g := min_le_right _ _
  have zp : 0 ≤ z := by dsimp [z]; nlinarith [mul_nonneg den.le (sub_nonneg.mpr bg)]
  have zb : z ≤ b^2 := by
    dsimp [z,K]; nlinarith [mul_nonneg den.le (sub_nonneg.mpr ca),
      mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ b+a by linarith)]
  have pair (i j : Fin n) : cap i j = cap j i ∧ cap i j ∈ Set.Icc 0 (cap i j) := by
    by_cases h : i=j
    · subst j; simp [cap]
    · simp [cap,h,Ne.symm h,sq.le]
  have sumcap (i : Fin n) : ∑ j,cap i j = K := by
    simp [cap,K,N,Finset.sum_sub_distrib]; ring
  have hz : N*c+z=r := by dsimp [r,z]; ring
  have bound (R : ℝ) (L : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (h : ℝ)
      (ok : fair a b R L x y h) : R ≤ r ∧ (R=r → L=cap ∧ h=z ∧ ∀ i,x i+y i=2*c) := by
    rcases ok with ⟨lp,xy,heavy,row,xc,yc⟩
    have lb (i : Fin n) : ∑ j,L i j ≤ K := by
      rw [← sumcap i]; exact sum_le_sum (fun j _ ↦ (lp i j).2.2)
    have all := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ ↦ row i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
    have total : (∑ i,∑ j,L i j) = (N-2)*R+2*h := by dsimp [N]; linarith only [all,xc,yc]
    have ub : (∑ i,∑ j,L i j) ≤ N*K := by
      have t := sum_le_sum (s := univ) (fun i _ ↦ lb i); simpa [N] using t
    let i : Fin n := ⟨0,by dsimp [n]; omega⟩
    have low : R ≤ K+2*(a*b) := by linarith only [row i,lb i,(xy i).1.2,(xy i).2.2]
    have high : R ≤ K+2*g := by
      by_contra! bad; nlinarith [mul_pos den (sub_pos.mpr bad),heavy.1]
    constructor
    · dsimp [r,c]; rcases le_total (a*b) g with x | x
      · rwa [min_eq_left x]
      · rwa [min_eq_right x]
    · rintro rfl
      have zh : h ≤ z := by
        dsimp [r] at total
        dsimp [z]; nlinarith only [total,ub]
      have eq : h=z := by
        apply le_antisymm zh; by_cases cheap : a*b ≤ g
        · have e : c=a*b := min_eq_left cheap
          have sumx : ∑ j,x j ≤ N*(a*b) := by
            have t := sum_le_sum (s := univ) (fun j _ ↦ (xy j).1.2); simpa [N] using t
          linarith only [xc,sumx,hz,show N*c=N*(a*b) by rw [e]]
        · have e : c=g := min_eq_right (le_of_not_ge cheap)
          have zero : z=0 := by dsimp [z]; rw [e]; nlinarith only [geq]
          rw [zero]; exact heavy.1
      have full : (∑ i,∑ j,L i j) = ∑ _ : Fin n,K := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; change _ = N*K
        rw [eq] at total; dsimp [r,z] at total; linarith only [total]
      have roweq := (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ lb j)).1 full
      have alleq : L=cap := by
        funext i j; have t := roweq i (mem_univ _); rw [← sumcap i] at t
        exact (sum_eq_sum_iff_of_le (fun j _ ↦ (lp i j).2.2)).1 t j (mem_univ _)
      refine ⟨alleq,eq,fun j ↦ ?_⟩
      have t := roweq j (mem_univ _)
      dsimp [r] at row; linarith only [row j,t]
  refine ⟨⟨pair,fun _ ↦ ⟨⟨cp.le,bu⟩,cp.le,bu⟩,⟨zp,zb⟩,?_,?_,?_⟩,bound,?_⟩
  · intro i; rw [sumcap]; dsimp [r]; ring
  · change (∑ _i : Fin n, c) + z = r
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hz
  · change (∑ _i : Fin n, c) + z = r
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hz
  constructor
  · rintro ⟨L,x,y,h,ok,off⟩; let i : Fin n := ⟨0,by dsimp [n]; omega⟩
    have t := ((bound r L x y h ok).2 rfl).2.2 i; have caps := ok.2.1 i
    have lim : 2*c ≤ a*b := by rcases off i with e | e <;> linarith [caps.1.2,caps.2.2]
    by_cases cheap : a*b ≤ g
    · have e : c=a*b := min_eq_left cheap; linarith
    · rwa [show c=g from min_eq_right (le_of_not_ge cheap)] at lim
  · intro budget; have e : c=g := min_eq_right (by linarith [ag])
    let x := fun i : Fin (m+m) ↦ if i.val < m then 2*c else 0
    let y := fun i : Fin (m+m) ↦ if i.val < m then 0 else 2*c
    have ax : ∑ i,x i = N*c := by
      rw [Fin.sum_univ_add]; simp [x,N,n,Fin.val_castAdd]; ring
    have ay : ∑ i,y i = N*c := by
      rw [Fin.sum_univ_add]; simp [y,N,n,Fin.val_castAdd]; ring
    refine ⟨cap,x,y,z,⟨pair,?_,⟨zp,zb⟩,?_,by rw [ax,hz],by rw [ay,hz]⟩,?_⟩
    · intro i; dsimp [x,y]; split <;> constructor <;> constructor <;> linarith
    · intro i; rw [sumcap]; dsimp [x,y,r]; split <;> ring
    · intro i; dsimp [x,y]; split <;> simp

end MathlibExt.Probability.FairTwoHitRetentionBifurcation
