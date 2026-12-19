/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# From progression discrepancy to a coprime twisted sum

Two finite inclusion-exclusions allow cancellation of a nonprincipal character on small
moduli. On large divisors one instead uses Cauchy–Schwarz and counts positive multiples.

## References

* K. S. Kedlaya, *The Bombieri-Vinogradov theorem (proof)*, §1, Lemma 1, pp. 1–2,
  <https://kskedlaya.org/18.785/bombieri2.pdf> (revised 9 May 2007).
-/

namespace MathlibExt.NumberTheory

open Finset Complex

private noncomputable abbrev weight (S : Finset ℕ) (f : ℕ → ℂ) (P : ℕ → Prop) :=
  open scoped Classical in ∑ n ∈ S, if P n then f n else 0
private lemma weighted {S : Finset ℕ} {f : ℕ → ℂ} (P : ℕ → Prop) [DecidablePred P] :
    weight S f P = ∑ n ∈ S, if P n then f n else 0 := by
  apply sum_congr rfl; intro n _; by_cases h : P n <;> simp [h]
private abbrev prodN (U : Finset ℕ) := ∏ p ∈ U, p
private def Primes (U : Finset ℕ) := ∀ p ∈ U, Nat.Prime p
private lemma avoid (X T : Finset ℕ) (f : ℕ → ℂ) (P : ℕ → ℕ → Prop) :
    ‖weight X f (fun n ↦ ∀ p ∈ T, ¬ P p n)‖ ≤
      ∑ U ∈ T.powerset, ‖weight X f (fun n ↦ ∀ p ∈ U, P p n)‖ := by
  classical
  have h (n : ℕ) : (if ∀ p ∈ T, ¬P p n then (1:ℂ) else 0) =
      ∑ U ∈ T.powerset, (-1:ℂ)^U.card*(if ∀ p ∈ U, P p n then 1 else 0) := by
    rw [← prod_boole]; calc _ = ∏ p ∈ T, (1+(-1:ℂ)*(if P p n then 1 else 0)) := by
                              apply prod_congr rfl; intro p _; by_cases H : P p n <;> simp [H]
                           _ = _ := by
                             simp only [prod_one_add,prod_mul_distrib,prod_const,prod_boole]
  have eq : weight X f (fun n ↦ ∀ p ∈ T, ¬P p n) =
      ∑ U ∈ T.powerset, (-1:ℂ)^U.card*weight X f (fun n ↦ ∀ p ∈ U, P p n) := by
    unfold weight; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro n _
    have aux := congrArg (· * f n) (h n)
    simp only [sum_mul,mul_assoc,ite_mul,one_mul,zero_mul,mul_ite,mul_zero] at aux ⊢
    convert! aux using 1
    split <;> rfl
  rw [eq]; simpa [norm_mul] using norm_sum_le T.powerset
    (fun U ↦ (-1:ℂ)^U.card * weight X f (fun n ↦ ∀ p ∈ U, P p n))
private lemma allDvd (U : Finset ℕ) (h : Primes U) (n : ℕ) :
    (∀ p ∈ U, p ∣ n) ↔ prodN U ∣ n :=
  ⟨Finset.prod_primes_dvd n (fun p hp ↦ (h p hp).prime),
    fun hh _p hp ↦ (dvd_prod_of_mem id hp).trans hh⟩
private lemma noDvd (U : Finset ℕ) (h : Primes U) (n : ℕ) :
    (∀ p ∈ U, ¬p ∣ n) ↔ n.Coprime (prodN U) := by
  rw [prodN,Nat.coprime_prod_right_iff]
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦
    (h p hp).coprime_iff_not_dvd.symm.trans Nat.coprime_comm
private lemma subPr {T U : Finset ℕ} (h : Primes T) (hu : U ∈ T.powerset) : Primes U :=
  fun p hp ↦ h p (mem_powerset.mp hu hp)
private lemma injProd (T : Finset ℕ) (h : Primes T) : (T.powerset:Set (Finset ℕ)).InjOn prodN :=
  fun _U hu _V hv e ↦ (Nat.primeFactors_prod (subPr h hu)).symm.trans
    ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (subPr h hv)))
private noncomputable abbrev av (X : Finset ℕ) (f : ℕ → ℂ) (N : ℕ) :=
  weight X f (fun n ↦ n.Coprime N)/(N.totient:ℂ)
private lemma restrictBound {X : Finset ℕ} {f : ℕ → ℂ} {B : ℝ}
    (hyp : ∀ N > 0, ∀ a : ZMod N, IsUnit a → ‖weight X f (fun n ↦ (n:ZMod N)=a)-av X f N‖ ≤ B)
    {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r} (hc : χ ≠ 1) (l : ℕ) (hl : 0 < l) :
    ‖weight X (fun n ↦ f n * χ n) (fun n ↦ n.Coprime l)‖ ≤ (r*l).totient * B := by
  classical
  let N := r*l; have hN : 0<N := Nat.mul_pos (NeZero.pos _) hl; have : NeZero N := ⟨hN.ne'⟩
  let ψ := χ.changeLevel (show r ∣ N from dvd_mul_right ..)
  have hp : ψ ≠ 1 := fun hh ↦ hc ((χ.changeLevel_eq_one_iff _).mp hh)
  let C (a : ZMod N) := weight X f (fun n ↦ (n:ZMod N)=a)
  have eqv (n : ℕ) : ψ n = if n.Coprime l then χ n else 0 := by
    by_cases H : n.Coprime N
    · rw [ite_eq_left (H.of_dvd_right (dvd_mul_left ..))]
      simpa [ψ] using χ.changeLevel_eq_cast_of_dvd' (show r ∣ N from dvd_mul_right ..)
        (a := (n:ℤ)) (Nat.isCoprime_iff_coprime.mpr H)
    · rw [ψ.map_nonunit (fun hu ↦ H ((ZMod.isUnit_iff_coprime ..).mp hu))]
      split_ifs with hh
      · exact (χ.map_nonunit (fun hu ↦ H (Nat.coprime_mul_iff_right.mpr
          ⟨(ZMod.isUnit_iff_coprime ..).mp hu,hh⟩))).symm
      · rfl
  have eq : weight X (fun n ↦ f n*χ n) (fun n ↦ n.Coprime l) =
      ∑ a : ZMod N, ψ a*(C a-av X f N) := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul,ψ.sum_eq_zero_of_ne_one hp,zero_mul,sub_zero]
    simp only [C,weight,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro n _
    simp [mul_ite,eqv,mul_comm]
  rw [eq]; apply (norm_sum_le ..).trans
  calc _ ≤ ∑ a : ZMod N, (1 : DirichletCharacter ℝ N) a*B := by
          apply sum_le_sum; intro a _; rw [norm_mul]; by_cases h : IsUnit a
          · rw [MulChar.one_apply h,one_mul,← h.unit_spec,ψ.unit_norm_eq_one,one_mul]
            exact hyp N hN a h
          · simp [MulChar.map_nonunit _ h]
       _ = _ := by rw [← sum_mul,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]

open scoped Classical in
/-- **A progression discrepancy bound controls a coprime Dirichlet character sum.**
Let $x\ge0$ and $\Delta>0$, and let $f$ be complex weights; all sums below, and the Euclidean
norm $E$ of $f$, run over the integers $1\le n\le x$. Suppose that for every positive modulus $N$
and every reduced class $a$ modulo $N$, the sum of $f(n)$ over $n\equiv a\pmod N$ differs from
$1/\varphi(N)$ times the sum over $n$ coprime to $N$ by at most $\sqrt{x}\,\Delta^9 E$. Then for
every nonprincipal Dirichlet character $\chi$ modulo $r\ge1$ and every positive integer $s$, the
sum of $f(n)\chi(n)$ over $n$ coprime to $s$ has modulus at most $\sqrt{x}\,\Delta^3r\tau(s)E$,
where $\tau(s)$ is the number of divisors of $s$. The hypothesis $\Delta\le1$ is the source's;
the proof does not use it, and the bound holds for every $\Delta>0$.

Source: K. S. Kedlaya, *The Bombieri-Vinogradov theorem (proof)*, revised 9 May 2007, §1,
Lemma 1 and proof, pp. 1–2, MIT 18.785, <https://kskedlaya.org/18.785/bombieri2.pdf>. -/
public theorem coprime_twist_discrepancy (x Δ : ℝ) (hx : 0 ≤ x) (hΔ : 0 < Δ) (_h₁ : Δ ≤ 1)
    (f : ℕ → ℂ) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hc : χ ≠ 1)
    (s : ℕ) (hs : 0 < s) :
    let X := Finset.Ioc 0 ⌊x⌋₊
    let E := Real.sqrt (∑ n ∈ X, ‖f n‖^2)
    (∀ N > 0, ∀ a : ZMod N, IsUnit a →
      ‖(∑ n ∈ X, if (n:ZMod N)=a then f n else 0) -
        (∑ n ∈ X, if n.Coprime N then f n else 0)/(N.totient:ℂ)‖ ≤ Real.sqrt x*Δ^9*E) →
    ‖∑ n ∈ X, if n.Coprime s then f n*χ n else 0‖ ≤ Real.sqrt x*Δ^3*r*s.divisors.card*E := by
  classical intro X E hyp
  let g (n : ℕ) := f n*χ n
  let L := Real.sqrt x*E
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have L0 : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) e0
  have hB : ∀ N > 0, ∀ a : ZMod N, IsUnit a → ‖weight X f (fun n ↦ (n:ZMod N)=a)-av X f N‖
      ≤ L*Δ^9 := by intro N h a hu; simpa [L,av,weighted,mul_right_comm] using hyp N h a hu
  have G0 : 0 ≤ L*Δ^3*r := by positivity
  have hd (T : Finset ℕ) (hT : Primes T) :
      ‖weight X g (fun n ↦ prodN T ∣ n)‖ ≤ L*Δ^3*r := by
    let k := prodN T; have hk : 0<k := prod_pos (fun p hp ↦ (hT p hp).pos)
    have hkr : (0:ℝ)<k := by exact_mod_cast hk
    by_cases hr : ¬r.Coprime k
    · have fz : weight X g (fun n ↦ k ∣ n)=0 := sum_eq_zero fun n _ ↦ by
        by_cases hd : k ∣ n
        · have H : ¬IsUnit (n:ZMod r) := fun u ↦
            hr (((ZMod.isUnit_iff_coprime ..).mp u).symm.of_dvd_right hd)
          simp [hd,g,χ.map_nonunit H]
        · simp [hd]
      rw [fz,norm_zero]; exact G0
    push Not at hr
    by_cases small : (k:ℝ)*Δ^6 ≤ 1
    · have avd := avoid X T g (fun p n ↦ ¬p ∣ n)
      simp only [not_not,allDvd T hT] at avd
      apply avd.trans
      have cmp (U : Finset ℕ) (hu : U ∈ T.powerset) :
          ‖weight X g (fun n ↦ ∀ p ∈ U, ¬p ∣ n)‖ ≤ (prodN U).totient*(r:ℝ)*(L*Δ^9) := by
        have hu' := subPr hT hu
        have hu0 : 0 < prodN U := prod_pos fun p hp ↦ (hu' p hp).pos
        have hdiv : prodN U ∣ k := Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hu)
        simp only [noDvd U hu']; have h := restrictBound hB hc (prodN U) hu0
        rw [Nat.totient_mul (hr.of_dvd_right hdiv),Nat.cast_mul,mul_comm (r.totient:ℝ)] at h
        exact h.trans (by gcongr; exact_mod_cast Nat.totient_le r)
      have sumle : ∑ U ∈ T.powerset, (prodN U).totient ≤ k := by
        rw [← Nat.sum_totient k]; rw [← sum_image (g := prodN) (f := Nat.totient) (injProd T hT)]
        apply sum_le_sum_of_subset; intro j hj
        obtain ⟨U,hu,rfl⟩ := mem_image.mp hj
        exact Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hu),hk.ne'⟩
      apply (sum_le_sum cmp).trans; rw [← sum_mul,← sum_mul,← Nat.cast_sum]
      calc _ ≤ (k:ℝ)*r*(L*Δ^9) := by gcongr
           _ = (L*Δ^3*r)*((k:ℝ)*Δ^6) := by ring
           _ ≤ _ := mul_le_of_le_one_right G0 small
    · let V := X.filter (fun n ↦ k ∣ n)
      have hn : ‖weight X g (fun n ↦ k ∣ n)‖ ≤ ∑ n ∈ V, ‖f n‖ := by
        rw [weighted,← sum_filter]; apply (norm_sum_le ..).trans
        apply sum_le_sum; intro n _; dsimp only [g]; rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      have hcard : (V.card:ℝ)*k ≤ x := by
        change (↑((Ioc 0 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card:ℝ)*k ≤ x
        rw [Nat.Ioc_filter_dvd_card_eq_div]; exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ k :
          (↑(⌊x⌋₊ / k):ℝ)*k ≤ ⌊x⌋₊).trans (Nat.floor_le hx)
      have sqE : E^2 = ∑ n ∈ X, ‖f n‖^2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
      have he : ∑ n ∈ V, ‖f n‖^2 ≤ E^2 := by
        rw [sqE]; exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ sq_nonneg _)
      have cs := sq_sum_le_card_mul_sum_sq (s := V) (f := fun n ↦ ‖f n‖)
      have ss : (∑ n ∈ V, ‖f n‖)^2 * k ≤ x*E^2 := by
        calc _ ≤ ((V.card:ℝ)*E^2)*k := by gcongr; exact cs.trans (by gcongr)
             _ ≤ _ := by rw [mul_right_comm]; gcongr
      have Lsq : L^2=x*E^2 := by rw [show L=Real.sqrt x*E from rfl,mul_pow,Real.sq_sqrt hx]
      have hsq : (∑ n ∈ V, ‖f n‖)^2 ≤ (L*Δ^3)^2 := by
        apply (le_of_mul_le_mul_right _ hkr)
        calc _ ≤ L^2 := by rwa [Lsq]
             _ ≤ L^2*((k:ℝ)*Δ^6) := le_mul_of_one_le_right (sq_nonneg _) (le_of_not_ge small)
             _ = _ := by ring
      have hle : (∑ n ∈ V, ‖f n‖) ≤ L*Δ^3 := by nlinarith [show 0≤L*Δ^3 by positivity]
      exact hn.trans (hle.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast NeZero.one_le (n := r))))
  let T := s.primeFactors; have hT : Primes T := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hmain := avoid X T g (fun p n ↦ p ∣ n)
  have equiv (n : ℕ) : (∀ p ∈ T, ¬p ∣ n) ↔ n.Coprime s := by
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]; push Not
    exact ⟨fun ⟨p,hp,hdv⟩ ↦ ⟨p,hT p hp,hdv,Nat.dvd_of_mem_primeFactors hp⟩,
      fun ⟨p,hp,hn,hdv⟩ ↦ ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdv,hs.ne'⟩,hn⟩⟩
  simp only [equiv] at hmain; rw [weighted] at hmain; apply hmain.trans
  have ct : T.powerset.card ≤ s.divisors.card := card_le_card_of_injOn prodN
    (fun U hu ↦ Nat.mem_divisors.mpr ⟨(allDvd U (subPr hT hu) s).mp
      (fun p hp ↦ Nat.dvd_of_mem_primeFactors (mem_powerset.mp hu hp)),hs.ne'⟩) (injProd T hT)
  calc _ ≤ ∑ _U ∈ T.powerset, L*Δ^3*r := sum_le_sum fun U hu ↦ by
             simp only [allDvd U (subPr hT hu)]; exact hd U (subPr hT hu)
       _ = (T.powerset.card:ℝ)*(L*Δ^3*r) := by simp
       _ ≤ (s.divisors.card:ℝ)*(L*Δ^3*r) := by gcongr
       _ = _ := by dsimp [L]; ring

end MathlibExt.NumberTheory
