/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

/-!
# The only positive triangular fourth power

The two consecutive factors of twice a triangular number are coprime. Splitting a putative
fourth power between them reduces the problem to Fermat's sum and difference of biquadrates.
The difference case uses descent through two primitive Pythagorean parametrizations.

## References

* Keith Conrad, *Proofs by descent*, Theorems 3.1, 3.10 and Corollary 3.13, pp. 7–9 for
  the difference descent and the corollary,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma factors {a b c : ℕ} (g : a.Coprime b) {n : ℕ} (h : a * b = c ^ n) :
    ∃ x y : ℕ, a = x ^ n ∧ b = y ^ n := by
  have one {u v : ℕ} (g : u.Coprime v) (h : u * v = c^n) : ∃ x : ℕ, u = x^n :=
    exists_eq_pow_of_mul_eq_pow (show IsUnit (Nat.gcd u v) by
      rw [g.gcd_eq_one]; exact isUnit_one) h
  obtain ⟨x,hx⟩ := one g h; obtain ⟨y,hy⟩ := one g.symm (mul_comm a b ▸ h)
  exact ⟨x,y,hx,hy⟩

private lemma param {x y z : ℕ} (ho : x % 2 = 1) (hy : 0 < y) (hz : 0 < z) (g : x.Coprime y)
    (h : x ^ 2 + y ^ 2 = z ^ 2) : ∃ a b : ℕ, 0 < b ∧ b < a ∧ a.Coprime b ∧
    x + b ^ 2 = a ^ 2 ∧ y = 2 * a * b ∧ z = a ^ 2 + b ^ 2 := by
  have H : PythagoreanTriple (x:ℤ) (y:ℤ) (z:ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [sq] using h : x*x+y*y=z*z)
  obtain ⟨a,b,hx,hY,hZ,hab,_,ha⟩ := H.coprime_classification'
    (by exact_mod_cast g.gcd_eq_one) (by exact_mod_cast ho) (by exact_mod_cast hz)
  have hb : 0 < b := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*a by omega) hn; omega
  lift a to ℕ using ha; lift b to ℕ using hb.le
  have Hx : x+b^2=a^2 := by exact_mod_cast (show (x:ℤ)+b^2=a^2 by linarith)
  have Hy : y=2*a*b := by exact_mod_cast hY
  have Hz : z=a^2+b^2 := by exact_mod_cast hZ
  refine ⟨a,b,by exact_mod_cast hb,?_,by exact_mod_cast hab,Hx,Hy,Hz⟩
  by_contra! hn; have := Nat.pow_le_pow_left hn 2; omega

private lemma splitTriple {k l x : ℕ} (hk : 0 < k) (hl : 0 < l) (hx : 0 < x)
    (g : k.Coprime l) (e : k ^ 2 + l ^ 2 = x ^ 2) : ∃ a b t, 0 < b ∧ b < a ∧ a.Coprime b ∧
    0 < t ∧ t + b ^ 2 = a ^ 2 ∧ k * l = t * (2 * a * b) ∧ x = a ^ 2 + b ^ 2 := by
  have H {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (gc : i.Coprime j) (io : i%2=1)
      (eq : i^2 + j^2 = x^2) : ∃ a b t, 0 < b ∧ b < a ∧ a.Coprime b ∧
      0<t ∧ t+b^2=a^2 ∧ i*j=t*(2*a*b) ∧ x=a^2+b^2 := by
    obtain ⟨a,b,hb,hab,g,t,e,z⟩ := param io hj hx gc eq
    exact ⟨a,b,i,hb,hab,g,hi,t,by rw [← e],z⟩
  by_cases ko : k%2=1
  · exact H hk hl g ko e
  have lo : l%2=1 := by
    by_contra! h; have K : 2∣k := by omega
    have L : 2∣l := by omega
    exact (by decide : ¬2∣1) (g.gcd_eq_one ▸ Nat.dvd_gcd K L)
  simpa only [mul_comm l k] using H hl hk g.symm lo (by linarith)

-- The descent normalizes several quartic identities after two parametrizations.
set_option maxHeartbeats 1200000 in -- Needed for the successive quartic ring calculations.
private lemma diff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (g : x.Coprime y)
    (eq : y ^ 4 + z ^ 2 = x ^ 4) : False := by
  induction x using Nat.strong_induction_on generalizing y z with | ind x ih =>
    have gy : y.Coprime (z^2) := by
      rw [← Nat.coprime_add_iff_right (dvd_pow_self y (by decide : 4≠0)),eq]
      exact g.symm.pow_right 4
    have gyz : y.Coprime z := (Nat.coprime_pow_right_iff (by decide) ..).mp gy
    have E : (y^2)^2+z^2=(x^2)^2 := by linear_combination eq
    by_cases odd : z%2=1
    · obtain ⟨k,l,hl,hlk,gkl,_,eh,ex⟩ := param odd
        (by positivity : 0<y^2) (by positivity : 0<x^2) (gyz.symm.pow_right 2)
        (by rw [add_comm]; exact E)
      obtain ⟨a,b,t,hb,hba,gab,ht,et,prod,xx⟩ := splitTriple (by omega) hl hx gkl ex.symm
      have heven : 2∣y := Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ y^2 by rw [eh]; exact ⟨k*l,by ring⟩)
      obtain ⟨v,hv⟩ := heven
      have fact : t*(a*b)=v^2 := by
        rw [hv] at eh; nlinarith only [eh,congrArg (fun z : ℕ ↦ 2*z) prod]
      have gtA : a.Coprime t := by
        let e := a.gcd t; have dA : e ∣ a := Nat.gcd_dvd_left ..
        have dt : e ∣ t := Nat.gcd_dvd_right ..
        have db : e ∣ b^2 := (Nat.dvd_add_right dt).mp
          (et ▸ dA.trans (dvd_pow_self a (by decide : 2≠0)))
        exact Nat.dvd_one.mp ((gab.pow_right 2).gcd_eq_one ▸ Nat.dvd_gcd dA db)
      have gtB : b.Coprime t := by
        rw [← Nat.coprime_add_iff_left (dvd_pow_self b (by decide : 2≠0)),et]
        exact gab.symm.pow_right 2
      obtain ⟨s,r,es,er⟩ := factors (gtA.symm.mul_right gtB.symm) fact
      obtain ⟨u,v,eu,ev⟩ := factors gab er
      have gcdUV : u.Coprime v := by
        rw [eu,ev] at gab
        exact ((Nat.coprime_pow_left_iff (by decide) ..).mp
          ((Nat.coprime_pow_right_iff (by decide) ..).mp gab))
      have hh : u<x := by
        have h1 : u ≤ a := eu ▸ (Nat.le_self_pow (by decide : 2≠0) u)
        have h2 : a ≤ a^2 := Nat.le_self_pow (by decide) a
        have h3 : 0<b^2 := by positivity
        omega
      apply ih u hh (y := v) (z := s) (by grind) (by grind) (by grind) gcdUV
      rw [es,eu,ev] at et; nlinarith only [et]
    · have yo : (y^2)%2=1 := by
        have yg : y%2=1 := by
          by_contra! h
          have := Nat.dvd_gcd (m := y) (n := z) (by omega : 2∣y) (by omega : 2∣z)
          rw [gyz.gcd_eq_one] at this; omega
        simp [Nat.pow_mod,yg]
      obtain ⟨k,l,hl,hlk,gkl,ep,_,ex⟩ := param yo hz (by positivity : 0<x^2) (gyz.pow_left 2) E
      apply ih k (by
        by_contra! ge
        have hle := Nat.pow_le_pow_left ge 2
        have hl2 : 0<l^2 := by positivity
        omega) (by omega) (y := l) (z := x*y) hl (by positivity) gkl
      nlinarith only [congrArg (fun v : ℕ ↦ v*(x^2)) ep,
        congrArg (fun v : ℕ ↦ v*(y^2)) ex,congrArg (fun v : ℕ ↦ v*k^2) ex,
        congrArg (fun v : ℕ ↦ v*l^2) ex]

private lemma neighbors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (g : x.Coprime y)
    (h : x ^ 4 + 1 = 2 * y ^ 4 ∨ 2 * y ^ 4 + 1 = x ^ 4) : x = 1 ∧ y = 1 := by
  rcases h with h|h
  · by_cases z : y^4=1
    · constructor <;> nlinarith only [h,z,Nat.le_self_pow (by decide : 4≠0) x,
        Nat.le_self_pow (by decide : 4≠0) y,hx,hy]
    have gt : 1<y^4 := by
      have pos : 0<y^4 := by positivity
      omega
    have rel : y^4-1+1=y^4 := by omega
    exact False.elim (diff (x := y^2) (y := x) (z := y^4-1) (by positivity) hx (by omega)
      (g.symm.pow_left 2) (by
        rw [← rel] at h; nlinarith only [h,rel,congrArg (fun k : ℕ ↦ k^2) rel]))
  · have E : (y^2)^4+x^4=(y^4+1)^2 := by linear_combination -h
    exact False.elim (not_fermat_42 (a := (y:ℤ)^2) (b := (x:ℤ)) (c := (y:ℤ)^4+1)
      (by positivity) (by positivity) (by exact_mod_cast E))

/-- **One is the only positive triangular fourth power.**
For positive $m$ and a natural number $t$, the sum $1+2+\dots+m$ equals $t^4$ exactly
when $m=t=1$. In the formal sum the extra term at index zero is zero.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.13 and proof, pp. 8–9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf>. -/
public theorem triangular_fourth_power (m t : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range (m + 1), i) = t ^ 4 ↔ m = 1 ∧ t = 1 := by
  constructor
  · intro h
    have E := Finset.sum_range_id_mul_two (m+1); rw [h] at E; simp only [Nat.add_sub_cancel] at E
    have tpos : 0<t := by
      by_contra! z
      have : t=0 := by omega
      simp [this] at E; omega
    have H {a b : ℕ} (g : a.Coprime b) (ea : a*b=t^4) (nb : a=2*b+1 ∨ a+1=2*b)
        (ha : 0<a) (hb : 0<b) : a=1 ∧ b=1 := by
      obtain ⟨x,y,ex,ey⟩ := factors g ea
      have HE := neighbors (x := x) (y := y) (by grind) (by grind)
        ((Nat.coprime_pow_right_iff (by decide : 0<4) ..).mp
          ((Nat.coprime_pow_left_iff (by decide : 0<4) ..).mp (ex ▸ ey ▸ g)))
        (by rw [ex,ey] at nb; omega)
      simp [ex,ey,HE.1,HE.2]
    have g : m.Coprime (m+1) := by simp
    by_cases even : m%2=0
    · have em : m=2*(m/2) := by omega
      have co := g.symm.coprime_dvd_right (show m/2 ∣ m from ⟨2,by omega⟩)
      have F := H co (by nlinarith only [E,congrArg (fun k : ℕ ↦ (m+1)*k) em]) (Or.inl (by omega))
        (by omega) (by omega)
      omega
    · have em : m+1=2*((m+1)/2) := by omega
      have co := g.coprime_dvd_right (show (m+1)/2 ∣ m+1 from ⟨2,by omega⟩)
      have F := H co (by nlinarith only [E,congrArg (fun k : ℕ ↦ m*k) em]) (Or.inr em)
        hm (by omega)
      have hh := F.1; subst m; simp at E
      exact ⟨rfl,by nlinarith [Nat.le_self_pow (by decide : 4≠0) t]⟩
  · rintro ⟨rfl,rfl⟩; decide

end MathlibExt.NumberTheory
