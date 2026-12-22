/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FormalGroup
public import MathlibExt.RingTheory.FormalGroup.CoordinateChange
public import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.AlgebraicGeometry.CerednikDrinfeld.SpecialFormalFunctor
import Mathlib.Tactic

/-!
# Sums of formal elliptic maps factoring through Frobenius

Over a field of characteristic $p$, factoring through the source parameter $T^p$ means
having no coefficient at an exponent not divisible by $p$. For reflection of this property,
write $F(U,V)=V+U H(U,V)$. When the constant term of $U$ is zero, the coefficient of
degree $n$ of the correction depends on $V$ only through degrees strictly below $n$.
-/

namespace MathlibExt.NumberTheory
open MvPowerSeries Finsupp
noncomputable section
variable {K : Type*} [Field K]

private lemma axis (f : MvPowerSeries (Fin 2) K) (n : ℕ) :
    PowerSeries.coeff n (subst ![0,PowerSeries.X] f) = f.coeff (single 1 n) := by
  have adm0 : HasSubst (![0,PowerSeries.X] : Fin 2 → PowerSeries K) := HasSubst.zero_X
  have xp (j : ℕ) : MvPowerSeries.coeff (single () n) (PowerSeries.X (R := K)^j) =
      (if n=j then 1 else 0) := PowerSeries.coeff_X_pow _ _
  rw [PowerSeries.coeff,coeff_subst adm0,finsum_eq_single _ (single 1 n)]
  · simp [xp]
  · intro d hd; by_cases h0 : d 0 = 0
    · have h1 : d 1 ≠ n := fun eq ↦ hd (by ext i; fin_cases i <;> simp [h0,eq])
      rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]; simp [h0,xp,Ne.symm h1]
    · rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]; simp [h0]

private lemma correction (F : FormalGroup K) : ∃ H : MvPowerSeries (Fin 2) K,
    F.toPowerSeries = X 1 + X 0 * H := by
  have h : X 0 ∣ F.toPowerSeries - X 1 := by
    apply X_dvd_iff.mpr; intro d hd
    have eq : d=single 1 (d 1) := by ext i; fin_cases i <;> simp [hd]
    have adm0 : HasSubst (![0,PowerSeries.X] : Fin 2 → PowerSeries K) := HasSubst.zero_X
    rw [eq,map_sub,← axis,← axis,← FormalGroup.zeroX,F.zeroX_eq_X,subst_X adm0]
    simp
  obtain ⟨H,hH⟩ := h; exact ⟨H,by rw [← hH]; abel⟩

private abbrev sumF (F : FormalGroup K) (a b : PowerSeries K) : PowerSeries K :=
  subst ![a,b] F.toPowerSeries
private lemma adm {a b : PowerSeries K} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    HasSubst ![a,b] := hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> assumption)
private lemma expSum (F : FormalGroup K) (p : ℕ) (hp : p ≠ 0) (a b : PowerSeries K)
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    PowerSeries.expand p hp (sumF F a b) =
      sumF F (PowerSeries.expand p hp a) (PowerSeries.expand p hp b) := by
  change MvPowerSeries.expand p hp (subst ![a,b] F.toPowerSeries) = _
  rw [MvPowerSeries.expand_subst p hp (adm ha hb)]; congr 1; funext i; fin_cases i <;> rfl

/-- **Adding a Frobenius-factored formal elliptic map preserves and reflects factorization.**
Let $K$ be a field, $p$ a prime, $E$ and $G$ Weierstrass curves over $K$, and $\alpha$, $\beta$
homomorphisms from the formal group of $E$ to the formal group of $G$ (not necessarily coming
from isogenies). If the series $\alpha(T)$ lies in $K[[T^p]]$, the image of substituting $T^p$
for $T$, then $F_G(\alpha(T), \beta(T))$, the sum under the formal group law $F_G$ of $G$, lies
in $K[[T^p]]$ if and only if $\beta(T)$ does. The statement also carries the instances
`CharP K p`, `E.IsElliptic` and `G.IsElliptic`, which fix the intended setting (prime
characteristic $p$, elliptic curves); the proof uses only $p \ne 0$, the zero constant terms
of $\alpha$ and $\beta$, and the formal group law of $G$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 8,
Lemma 8.1, p. 1, <https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf>.
That lemma, about global isogenies, is the motivation; this formal analogue for formal group
homomorphisms is derived here. -/
public theorem inseparable_sum_on_elliptic_formal_groups (p : ℕ) [hp : Fact p.Prime]
    [_charP : CharP K p] (E G : WeierstrassCurve K) [_e : E.IsElliptic] [_g : G.IsElliptic]
    (α β : FormalGroup.LawHom E.formalGroup G.formalGroup)
    (hα : α.series ∈ (PowerSeries.expand p hp.out.ne_zero).range) :
    MvPowerSeries.subst ![α.series,β.series] G.formalGroup.toPowerSeries ∈
      (PowerSeries.expand p hp.out.ne_zero).range ↔
      β.series ∈ (PowerSeries.expand p hp.out.ne_zero).range := by
  let F := G.formalGroup; let Xp := PowerSeries.expand (R := K) p hp.out.ne_zero
  obtain ⟨a,ha⟩ := hα; have za : a.constantCoeff=0 := by
    simpa [← ha] using α.constantCoeff_series
  have zb := β.constantCoeff_series
  rw [← ha]; change sumF F (Xp a) β.series ∈ Xp.range ↔ β.series ∈ Xp.range
  constructor
  · rintro ⟨g,hg⟩
    let b := PowerSeries.mk (fun i ↦ β.series.coeff (p*i))
    have z0 : b.constantCoeff=0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [b,zb]
    let B := Xp b
    have zB : B.constantCoeff=0 := by simpa [B,Xp] using z0
    have zA : (Xp a).constantCoeff=0 := by simpa [Xp] using za
    have eq (i : ℕ) (hi : p ∣ i) : B.coeff i = β.series.coeff i := by
      obtain ⟨k,rfl⟩ := hi; simp [B,Xp,b]
    obtain ⟨H,hH⟩ := correction F
    let S (v : PowerSeries K) : PowerSeries K := subst ![Xp a,v] H
    have form (v : PowerSeries K) (z : v.constantCoeff=0) : sumF F (Xp a) v = v + (Xp a)*S v := by
      dsimp [sumF,S]; rw [hH,← substAlgHom_apply (adm zA z),map_add,map_mul];
      simp [substAlgHom_apply,subst_X (adm zA z)]
    have coeff (n : ℕ) : B.coeff n = β.series.coeff n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : p ∣ n
        · exact eq n hn
        have v1 := PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero g hn
        have v2 := PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero (sumF F a b) hn
        change Xp g = sumF F (Xp a) β.series at hg
        change (Xp g).coeff n = 0 at v1
        rw [hg,form _ zb] at v1; rw [expSum F p _ a b za z0,form _ zB] at v2
        simp only [map_add,PowerSeries.coeff_mul] at v1 v2
        have Hsame (u v : ℕ) (huv : (u,v) ∈ Finset.antidiagonal n) :
            (Xp a).coeff u * (S B).coeff v = (Xp a).coeff u * (S β.series).coeff v := by
          rcases eq_or_ne u 0 with rfl|hu
          · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,zA]
          have hv : v<n := by have := Finset.mem_antidiagonal.mp huv; omega
          congr 1; apply MvFormalGroup.coeff_subst_congr (fun i ↦ by fin_cases i <;> assumption)
            (fun i ↦ by fin_cases i <;> assumption) (n := v) _ H (Finsupp.degree_single () v).le
          intro i e he; fin_cases i
          · rfl
          · have Eeq : e=single () (e ()) := by apply Finsupp.ext; intro j; cases j; simp
            rw [Eeq] at he ⊢; rw [degree_single] at he; exact ih _ (by omega)
        have Hsum := Finset.sum_congr rfl
          (fun (k : ℕ × ℕ) (hk : k ∈ Finset.antidiagonal n) ↦ Hsame k.1 k.2 hk)
        dsimp [B,Xp] at v2 ⊢; dsimp [Xp] at v1 Hsum
        rw [Hsum] at v2; exact add_right_cancel (v2.trans v1.symm)
    exact ⟨b,PowerSeries.ext coeff⟩
  · rintro ⟨b,hb⟩; have z0 : b.constantCoeff=0 := by simpa [← hb,Xp] using zb
    exact ⟨sumF F a b,by rw [← hb]; exact expSum F p _ a b za z0⟩

end
end MathlibExt.NumberTheory
