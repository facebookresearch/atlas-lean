/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace MetaMathlibExt
open Finset
/-- The nonnegative common divisor for two integral affine forms at an integer argument. -/
public def affinePairGcd (a c : ℕ) (b d z : ℤ) := Int.gcd (a*z+b) (c*z+d)
private lemma part (D h : ℕ) (nz : D ≠ 0) : ∃ M : ℕ, 0 < M ∧ M ∣ D ∧ M.Coprime h ∧
    ∀ k, k∣D → k.Coprime h → k∣M := by
  let s := D.divisors.filter (fun k ↦ k.Coprime h)
  have mem (k : ℕ) : k∈s ↔ k∣D ∧ k.Coprime h := by simp [s,Nat.mem_divisors,nz]
  have one : 1∈s := (mem 1).mpr ⟨one_dvd _,Nat.coprime_one_left _⟩
  let M := s.max' ⟨1,one⟩
  have hm := (mem M).mp (Finset.max'_mem ..)
  refine ⟨M,Nat.pos_of_dvd_of_pos hm.1 (Nat.pos_of_ne_zero nz),hm.1,hm.2,?_⟩
  intro k kd kh; let l := k.lcm M
  have dl : l∣k*M := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have lh := Nat.Coprime.of_dvd_left dl (kh.mul_left hm.2)
  have lm := (mem l).mpr ⟨Nat.lcm_dvd kd hm.1,lh⟩
  have le : l≤M := Finset.le_max' s l lm
  have eq : l=M := le_antisymm le (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (Nat.lcm_dvd kd hm.1) (Nat.pos_of_ne_zero nz)) (Nat.dvd_lcm_right ..))
  exact eq ▸ (show k∣l from Nat.dvd_lcm_left k M)
private lemma castAbs (k : ℕ) (v : ℤ) : (k:ℤ)∣v ↔ k∣v.natAbs := by
  cases v with
  | ofNat n => exact Int.natCast_dvd_natCast
  | negSucc n =>
    change (k:ℤ) ∣ -((n+1:ℕ):ℤ) ↔ k∣n+1; rw [dvd_neg]; exact Int.natCast_dvd_natCast
private lemma same {a b : ℕ} (eq : ∀ k : ℕ, k∣a ↔ k∣b) : a=b :=
  Nat.dvd_antisymm ((eq _).mp dvd_rfl) ((eq _).mpr dvd_rfl)
private lemma castGcd (p : ℕ) (x y : ℤ) : p∣Int.gcd x y ↔ (p:ℤ)∣x ∧ (p:ℤ)∣y :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_coe_gcd_iff
private lemma commonCop (a c : ℕ) (b d n : ℤ) (k : ℕ)
    (prim : (a.gcd c).Coprime (Int.gcd b d))
    (f : (k : ℤ) ∣ a * n + b) (g : (k : ℤ) ∣ c * n + d) : k.Coprime (a.gcd c) := by
  apply Nat.coprime_of_dvd; intro p pp pk ph
  obtain ⟨pa,pc⟩ := Nat.dvd_gcd_iff.mp ph
  have pb : (p:ℤ)∣b := (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pa) n)).mp
    ((Int.natCast_dvd_natCast.mpr pk).trans f)
  have pd : (p:ℤ)∣d := (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pc) n)).mp
    ((Int.natCast_dvd_natCast.mpr pk).trans g)
  exact pp.not_dvd_one (prim ▸ Nat.dvd_gcd ph ((castGcd ..).mpr ⟨pb,pd⟩))
private lemma detDiv (a c : ℕ) (b d n : ℤ) (k : ℕ)
    (f : (k : ℤ) ∣ a * n + b) (g : (k : ℤ) ∣ c * n + d) : k ∣ (a * d - c * b).natAbs := by
  apply (castAbs ..).mp
  convert dvd_sub (dvd_mul_of_dvd_right g (a:ℤ)) (dvd_mul_of_dvd_right f (c:ℤ)) using 1; ring
private lemma reducedRoot (a c : ℕ) (b d : ℤ) (M : ℕ) (pos : 0 < M)
    (md : M ∣ (a * d - c * b).natAbs) (cop : M.Coprime (a.gcd c)) :
    ∃ r : ℤ, 0≤r ∧ r<M ∧ (M:ℤ)∣a*r+b ∧ (M:ℤ)∣c*r+d := by
  let A := Nat.gcdA a c; let B := Nat.gcdB a c; let h := a.gcd c
  let t := A*b+B*d
  have bez : (h:ℤ)=a*A+c*B := Nat.gcd_eq_gcd_ab a c
  let inv := Nat.gcdA h M
  have one : (1:ℤ)=h*inv+M*Nat.gcdB h M := by
    simpa only [show h.gcd M=1 from cop.symm,Nat.cast_one] using Nat.gcd_eq_gcd_ab h M
  let z := -inv*t
  obtain ⟨r,lo,hi,cong⟩ := Int.existsUnique_equiv z (by exact_mod_cast pos : (0:ℤ)<M)
  have delta : (M:ℤ)∣r-z := Int.modEq_iff_dvd.mp cong.symm
  have root : (M:ℤ)∣(h:ℤ)*r+t := by
    have vz : (M:ℤ)∣(h:ℤ)*z+t := ⟨(Nat.gcdB h M)*t,by dsimp only [z]; linear_combination t*one⟩
    convert dvd_add (dvd_mul_of_dvd_right delta (h:ℤ)) vz using 1; ring
  have dm := (castAbs ..).mpr md
  have cp : IsCoprime (M:ℤ) (h:ℤ) := (Nat.isCoprime_iff_coprime ..).mpr cop
  refine ⟨r,lo,hi,cp.dvd_of_dvd_mul_left ?_,cp.dvd_of_dvd_mul_left ?_⟩
  · convert dvd_sub (dvd_mul_of_dvd_right root (a:ℤ)) (dvd_mul_of_dvd_right dm B) using 1
    dsimp only [t]; rw [bez]; ring
  · convert dvd_add (dvd_mul_of_dvd_right root (c:ℤ)) (dvd_mul_of_dvd_right dm A) using 1
    dsimp only [t]; rw [bez]; ring
private lemma profile (a c : ℕ) (b d r : ℤ) (M : ℕ)
    (prim : (a.gcd c).Coprime (Int.gcd b d))
    (maximal : ∀ k, k ∣ (a * d - c * b).natAbs → k.Coprime (a.gcd c) → k ∣ M)
    (ar : (M : ℤ) ∣ a * r + b) (cr : (M : ℤ) ∣ c * r + d) (n : ℤ) :
    affinePairGcd a c b d n=Int.gcd (n-r) M := by
  apply same; intro k; rw [affinePairGcd,castGcd,castGcd]; constructor
  · rintro ⟨f,g⟩; have cp := commonCop _ _ _ _ _ _ prim f g
    have km := Int.natCast_dvd_natCast.mpr (maximal _ (detDiv _ _ _ _ _ _ f g) cp)
    have left := dvd_sub f (km.trans ar); have right := dvd_sub g (km.trans cr)
    have cp' : IsCoprime (k:ℤ) (a.gcd c:ℤ) := (Nat.isCoprime_iff_coprime ..).mpr cp
    refine ⟨cp'.dvd_of_dvd_mul_left ?_,km⟩
    convert dvd_add (dvd_mul_of_dvd_left left (Nat.gcdA a c))
      (dvd_mul_of_dvd_left right (Nat.gcdB a c)) using 1
    rw [Nat.gcd_eq_gcd_ab]; ring
  · rintro ⟨del,km⟩; constructor
    · convert dvd_add (dvd_mul_of_dvd_right del (a:ℤ)) (km.trans ar) using 1; ring
    · convert dvd_add (dvd_mul_of_dvd_right del (c:ℤ)) (km.trans cr) using 1; ring
private lemma consequences (G : ℤ → ℕ) (r : ℤ) (M : ℕ) (gcd : ∀ n, G n = Int.gcd (n - r) M) :
    (∀ T : ℕ, (∀ n : ℤ, G (n+T)=G n) ↔ M∣T) ∧
    (∀ e : ℕ, ((Finset.range M).filter (fun i : ℕ ↦ G (r+i)=e)).card =
      if e∣M then (M/e).totient else 0) := by
  constructor
  · intro T; constructor
    · intro hp; have eq := hp r; rw [gcd,gcd,add_sub_cancel_left,sub_self] at eq
      have dv := Int.gcd_dvd_left (T:ℤ) (M:ℤ); apply Int.natCast_dvd_natCast.mp; simpa [eq] using dv
    · intro mt n; rw [gcd,gcd]; apply same; intro k; rw [castGcd,castGcd]
      apply and_congr_left; intro km; have d := km.trans (Int.natCast_dvd_natCast.mpr mt)
      rw [show n+T-r=(n-r)+T by ring,dvd_add_left d]
  · intro e; have eq : ((Finset.range M).filter (fun i : ℕ ↦ G (r+i)=e))=
        ((Finset.range M).filter (fun i ↦ M.gcd i=e)) := by
      apply Finset.filter_congr; intro i _
      rw [gcd,add_sub_cancel_left,Int.gcd_natCast_natCast,Nat.gcd_comm]
    rw [eq]; by_cases em : e∣M
    · rw [ite_eq_left em,Nat.totient_div_of_dvd em]
    · rw [ite_eq_right em,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i _ h ↦ em (h ▸ Nat.gcd_dvd_left M i)

/-- **The period and value frequencies of the gcd of two affine forms.**
Let $a,c\ge0$ and $b,d$ be integers with $\gcd(a,b,c,d)=1$ and $D=ad-bc\ne0$, and let $m$ be $|D|$
with all prime powers of primes dividing $\gcd(a,c)$ removed. Then $n\mapsto\gcd(an+b,cn+d)$ has
least positive period $m$. The forms have a unique common zero $n_0$ modulo $m$, and
$\gcd(an+b,cn+d)=\gcd(n-n_0,m)$, so each divisor $e\mid m$ occurs for $\varphi(m/e)$ residues modulo
$m$. In particular $\frac{12n+1}{30n+2}$ is reduced for every $n\ge0$, while $\gcd(12n+1,30n+5)$ is
$5$ when $n\equiv2\pmod5$ and $1$ otherwise.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §2.6, Exercise 2.24, p. 47,
<https://wstein.org/ent/ent.pdf#page=54>. The general period and distribution and the nearby
example with period five are derived. -/
public theorem affine_form_gcd_period_and_totient_fibers (a c : ℕ) (b d : ℤ)
    (prim : (a.gcd c).Coprime (Int.gcd b d))
    (nz : (a : ℤ) * d - c * b ≠ 0) :
    (∃ (M : ℕ) (r : ℤ), 0<M ∧ 0≤r ∧ r<M ∧ M∣(a*d-c*b).natAbs ∧ M.Coprime (a.gcd c) ∧
      (∀ k, k∣(a*d-c*b).natAbs → k.Coprime (a.gcd c) → k∣M) ∧
      (∀ z : ℤ, (M:ℤ)∣a*z+b ∧ (M:ℤ)∣c*z+d ↔ (M:ℤ)∣z-r) ∧
      (∀ z : ℤ, affinePairGcd a c b d z=Int.gcd (z-r) M) ∧
      (∀ T : ℕ, (∀ z : ℤ,affinePairGcd a c b d (z+T)=affinePairGcd a c b d z) ↔ M∣T) ∧
      (∀ e : ℕ, ((Finset.range M).filter (fun i : ℕ ↦ affinePairGcd a c b d (r+i)=e)).card=
        if e∣M then (M/e).totient else 0)) ∧
    (∀ n : ℕ, (12*n+1).Coprime (30*n+2)) ∧
    (∀ n : ℕ, (12*n+1).gcd (30*n+5)=if n%5=2 then 5 else 1) := by
  obtain ⟨M,pos,dm,cp,mx⟩ := part _ (a.gcd c) (Int.natAbs_ne_zero.mpr nz)
  obtain ⟨r,lo,hi,ar,cr⟩ := reducedRoot a c b d M pos dm cp
  have H := profile a c b d r M prim mx ar cr
  obtain ⟨period,freq⟩ := consequences _ _ _ H
  refine ⟨⟨M,r,pos,lo,hi,dm,cp,mx,?_,H,period,freq⟩,?_,?_⟩
  · intro z; rw [← castGcd]; change M∣affinePairGcd a c b d z ↔ _
    rw [H,castGcd,and_iff_left (dvd_refl _)]
  · intro n; apply Nat.coprime_of_dvd; intro p pp f g
    have dv := Int.natCast_dvd_natCast.mpr f; have dw := Int.natCast_dvd_natCast.mpr g
    push_cast at dv dw; have eq : (p:ℤ)∣1 := by
      convert dvd_sub (dvd_mul_of_dvd_right dv (5:ℤ)) (dvd_mul_of_dvd_right dw (2:ℤ)) using 1; ring
    exact pp.not_dvd_one (by exact_mod_cast eq)
  · intro n; have g := profile 12 30 1 5 2 5 (by decide) (by
      intro k kd kh; norm_num at kd kh; exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mpr (by
        have le := Nat.le_of_dvd (by decide : 0<30) kd; interval_cases k <;> norm_num at *))
      (by decide) (by decide) (n:ℤ)
    rw [show (12*n+1).gcd (30*n+5)=affinePairGcd 12 30 1 5 n by
      unfold affinePairGcd; norm_cast]
    rw [g]; by_cases div : n%5=2
    · rw [ite_eq_left div]; apply Nat.dvd_antisymm
      · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ..)
      · exact (castGcd ..).mpr ⟨by omega,dvd_refl _⟩
    · rw [ite_eq_right div]
      apply ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
        (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ..))).resolve_right
      intro h; have d := Int.gcd_dvd_left ((n:ℤ)-2) 5
      change (n-(2:ℤ)).gcd 5=5 at h; rw [h] at d; omega

end MetaMathlibExt
