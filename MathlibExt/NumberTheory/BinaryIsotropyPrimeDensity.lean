/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
public import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
public import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddFormula
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic

/-!
# Dirichlet density of primes of isotropy for a rational binary form

The nonsquare discriminant defines a nonprincipal quadratic character. Except at the
finitely many bad primes, the local isotropy indicator is half of one plus this character.
The untwisted prime series diverges at one, whereas the twisted prime sum stays bounded.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §3.1, exercise (b) following
  Theorem 15, p. 10,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Topology MetaMathlibExt MetaMathlibExt.NumberTheory.PrimeCounting

private lemma oddWitness {m : ℕ} (hm : Squarefree m) (hodd : Odd m) (hne : m ≠ 1) :
    ∃ n : ℕ, n % 8=1 ∧ jacobiSym (n:ℤ) m= -1 := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  obtain ⟨k,hk⟩ := Nat.minFac_dvd m
  have pk : p.Coprime k := Nat.coprime_of_squarefree_mul (hk ▸ hm)
  have p2 := hodd.ne_two_of_dvd_nat (Nat.minFac_dvd m)
  have p8 : p.Coprime 8 := by
    rw [show 8=2^3 by decide,Nat.coprime_pow_right_iff (by decide)]
    exact hp.coprime_iff_not_dvd.mpr (fun h ↦
      p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare ((ZMod.ringChar_zmod_n p).trans_ne p2)
  obtain ⟨n,hn,h1⟩ := Nat.chineseRemainder (p8.mul_right pk) u.val 1
  refine ⟨n,by have := h1.of_dvd (dvd_mul_right 8 k); exact this,?_⟩
  have ju : jacobiSym (n:ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rwa [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff ..).mpr hn,ZMod.natCast_zmod_val]
  have kn : k≠0 := by rintro rfl; simp at hk; simp [hk] at hodd
  have jk : jacobiSym (n:ℤ) k=1 := by
    rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (h1.of_dvd (dvd_mul_left k 8)))]; norm_num
  rw [hk,jacobiSym.mul_right' _ hp.ne_zero kn,ju,jk,mul_one]
private lemma signedWitness {d : ℤ} (hs : Squarefree d) (h1 : d ≠ 1) :
    ∃ n : ℕ, Odd n ∧ jacobiSym d n= -1 := by
  have hsq := Int.squarefree_natAbs.mpr hs
  by_cases ev : 2∣d.natAbs
  · obtain ⟨k,hk⟩ := ev; rw [hk] at hsq
    have ok : Odd k := Nat.odd_iff.mpr (by
      have := Nat.coprime_of_squarefree_mul hsq; rw [Nat.coprime_two_left] at this
      exact Nat.odd_iff.mp this)
    by_cases e : k=1
    · have abs : d.natAbs=2 := by simp [hk,e]
      rcases Int.natAbs_eq d with h|h <;> rw [abs] at h <;> rw [h]
      · exact ⟨3,by decide,by norm_num⟩
      · exact ⟨5,by decide,by norm_num⟩
    obtain ⟨n,hn,jn⟩ := oddWitness (hsq.of_mul_right) ok e
    have no : Odd n := Nat.odd_iff.mpr (by omega)
    have sign : jacobiSym (2:ℤ) n=1 := by
      rw [jacobiSym.at_two no,ZMod.χ₈_nat_eq_if_mod_eight]; simp [hn,Nat.odd_iff.mp no]
    have j : jacobiSym (d.natAbs:ℤ) n= -1 := by
      rw [hk,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,sign,one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' ok (by omega),jn]
    refine ⟨n,no,?_⟩; rcases Int.natAbs_eq d with h|h
    · conv_lhs => rw [h]; exact j
    · conv_lhs => rw [h]
      rw [jacobiSym.neg _ no,ZMod.χ₄_nat_one_mod_four (by omega),one_mul]; exact j
  · have odd : Odd d.natAbs := Nat.odd_iff.mpr (by omega)
    by_cases h : d.natAbs=1
    · have eq : d= -1 := by rcases Int.natAbs_eq d with e|e <;> rw [h] at e <;> omega
      exact ⟨3,by decide,by rw [eq]; norm_num⟩
    obtain ⟨n,hn,jn⟩ := oddWitness hsq odd h
    have no : Odd n := Nat.odd_iff.mpr (by omega)
    have j := (jacobiSym.quadratic_reciprocity_one_mod_four' odd (show n%4=1 by omega)).trans jn
    refine ⟨n,no,?_⟩; rcases Int.natAbs_eq d with e|e
    · conv_lhs => rw [e]; exact j
    · conv_lhs => rw [e]
      rw [jacobiSym.neg _ no,ZMod.χ₄_nat_one_mod_four (by omega),one_mul]; exact j

private def isot {F : Type*} [Field F] (a b : F) := ∃ x y : F, (x≠0 ∨ y≠0) ∧ a*x^2+b*y^2=0
private lemma isoSquare {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) :
    isot a b ↔ IsSquare (-(a*b)) := by
  constructor
  · rintro ⟨x,y,ne,eq⟩; have yn : y≠0 := by rintro rfl; simp [ha] at eq; simp [eq] at ne
    refine ⟨a*x/y,?_⟩; field_simp; linear_combination -eq
  · rintro ⟨r,e⟩; refine ⟨r/a,1,Or.inr one_ne_zero,?_⟩; field_simp; linear_combination -e
private lemma localSquare (p : Nat.Primes) (odd : p.val ≠ 2) (d : ℤ) (hn : ¬(p:ℤ)∣d) :
    letI : Fact p.val.Prime := ⟨p.prop⟩
    IsSquare (d:ℚ_[p]) ↔ legendreSym p.val d=1 := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  have nz : (d:ZMod p)≠0 := fun h ↦ hn ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  rw [legendreSym.eq_one_iff _ nz]; constructor
  · rintro ⟨r,hr⟩
    have fit : ‖r‖≤1 := by
      have h := Padic.norm_int_le_one (p := p.val) d; rw [hr,norm_mul] at h
      nlinarith [norm_nonneg r]
    have eq : (d:ℤ_[p])=(⟨r,fit⟩:ℤ_[p])*(⟨r,fit⟩:ℤ_[p]) := Subtype.ext hr
    simpa using (show IsSquare (d:ℤ_[p]) from ⟨_,eq⟩).map PadicInt.toZMod
  · intro h; have s := PadicInt.isSquare_of_isSquare_toZMod odd (w := (d:ℤ_[p]))
      (by simpa using nz) (by simpa using h)
    simpa using s.map (PadicInt.Coe.ringHom (p := p.val))

private noncomputable def wt (s : ℝ) (p : Nat.Primes) := (p.val:ℝ)^(-s)
private noncomputable def total (s : ℝ) := ∑' p : Nat.Primes, wt s p
private lemma totalTop : Tendsto total (𝓝[>] 1) atTop := by
  obtain ⟨C,hC⟩ := prime_sums_near_one.1.bound
  have logtop : Tendsto (fun s : ℝ ↦ Real.log (1/(s-1))) (𝓝[>] 1) atTop := by
    apply Real.tendsto_log_atTop.comp; simp only [one_div]; apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · have h : Tendsto (fun s : ℝ ↦ s-1) (𝓝 1) (𝓝 (1-1)) := tendsto_id.sub_const 1
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs
  apply tendsto_atTop.mpr; intro b
  filter_upwards [hC,logtop.eventually_ge_atTop (b+C)] with s h l
  change ‖total s-Real.log (1/(s-1))‖ ≤ C*‖(1:ℝ)‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_one,mul_one,abs_le] at h; linarith

open scoped Classical in
private lemma density {m : ℕ} [NeZero m] (χ : DirichletCharacter ℤ m) (hn : χ ≠ 1)
    (S : Set Nat.Primes)
    (ok : ∀ᶠ p : Nat.Primes in cofinite, (if p ∈ S then (2 : ℤ) else 0) - 1 = χ p.val) :
    Tendsto (fun s : ℝ ↦ (∑' p : S, wt s p.val)/total s) (𝓝[>] 1) (𝓝 (1/2)) := by
  classical
  let c := χ.ringHomComp (Int.castRingHom ℂ)
  have nc : c≠1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr hn
  obtain ⟨C,bound⟩ := (prime_sums_near_one.2 c nc).bound
  let err (p : Nat.Primes) : ℤ := (if p∈S then 2 else 0)-1-χ p.val
  let T := (eventually_cofinite.mp ok).toFinset
  let D := ∑ p ∈ T, |(err p:ℝ)|
  let N (s : ℝ) := ∑' p : S, wt s p.val
  have bnd : ∀ᶠ s in 𝓝[>] 1, |2*N s-total s| ≤ C+D := by
    filter_upwards [bound,self_mem_nhdsWithin] with s h hs
    have x : 1<s := hs
    have sm : Summable (wt s) := (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).subtype _
    have smC : Summable (fun p : Nat.Primes ↦ (χ p.val:ℝ)*wt s p) := by
      apply Summable.of_norm_bounded sm; intro p
      have le := DirichletCharacter.norm_le_one c (p.val : ZMod m)
      have h1 : |(χ p.val:ℝ)|≤1 := by simpa [c,MulChar.ringHomComp_apply] using le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤wt s p by dsimp [wt]; positivity)]
      exact mul_le_of_le_one_left (by dsimp [wt]; positivity) h1
    have eqchi : Complex.ofReal (∑' p : Nat.Primes, (χ p.val:ℝ)*wt s p) =
        ∑' p : Nat.Primes, c p.val * ((wt s p:ℝ):ℂ) := by
      rw [Complex.ofReal_tsum]; apply tsum_congr; intro p; simp [c,MulChar.ringHomComp_apply]
    have absC : |∑' p : Nat.Primes, ((χ p.val:ℤ):ℝ)*wt s p|≤C := by
      rw [← Real.norm_eq_abs,← Complex.norm_real,eqchi]; simp only [norm_one,mul_one] at h
      convert h using 2; apply tsum_congr; intro p; simp [wt]
    have off (p : Nat.Primes) (hp : p∉T) : err p=0 := by
      apply sub_eq_zero.mpr; by_contra no
      exact hp ((eventually_cofinite.mp ok).mem_toFinset.mpr no)
    have errEq : (∑' p : Nat.Primes, (err p:ℝ)*wt s p)=∑ p ∈ T, (err p:ℝ)*wt s p := by
      apply tsum_eq_sum; intro p hp; rw [off p hp,Int.cast_zero,zero_mul]
    have smE : Summable (fun p : Nat.Primes ↦ (err p:ℝ)*wt s p) := by
      apply summable_of_ne_finset_zero (s := T); intro p hp; rw [off p hp,Int.cast_zero,zero_mul]
    have smI := sm.indicator S
    have smC : Summable (fun p : Nat.Primes ↦ (χ p.val:ℝ)*wt s p) := by
      apply Summable.of_norm_bounded sm; intro p
      have le := DirichletCharacter.norm_le_one c (p.val : ZMod m)
      have h1 : |(χ p.val:ℝ)|≤1 := by simpa [c,MulChar.ringHomComp_apply] using le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤wt s p by dsimp [wt]; positivity)]
      exact mul_le_of_le_one_left (by dsimp [wt]; positivity) h1
    have ident : 2*N s-total s=(∑' p : Nat.Primes, (χ p.val:ℝ)*wt s p)+
        (∑' p : Nat.Primes,(err p:ℝ)*wt s p) := by
      rw [show N s = ∑' p : Nat.Primes, S.indicator (wt s) p from tsum_subtype S _,← tsum_mul_left]
      dsimp only [total]; rw [← (smI.mul_left 2).tsum_sub sm,← smC.tsum_add smE]
      apply tsum_congr; intro p; by_cases h : p∈S <;> simp [err,h,Set.indicator] <;> ring
    have ed : |∑' p : Nat.Primes,(err p:ℝ)*wt s p|≤D := by
      rw [errEq]; apply (Finset.abs_sum_le_sum_abs ..).trans; apply Finset.sum_le_sum; intro p _
      rw [abs_mul,abs_of_nonneg (show 0≤wt s p by dsimp [wt]; positivity)]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.prop.one_le) (by linarith)
    rw [ident]; exact (abs_add_le ..).trans (add_le_add absC ed)
  have lim : Tendsto (fun s ↦ (2*N s-total s)/total s) (𝓝[>] 1) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s ↦ (C+D)/total s) _ (tendsto_const_nhds.div_atTop totalTop)
    filter_upwards [bnd,totalTop.eventually_gt_atTop 0] with s h pos
    rw [Real.norm_eq_abs,abs_div,abs_of_pos pos]; exact div_le_div_of_nonneg_right h pos.le
  have lim' := (lim.add_const 1).div_const 2
  rw [zero_add] at lim'; apply lim'.congr'
  filter_upwards [totalTop.eventually_gt_atTop 0] with s h
  change ((2*N s-total s)/total s+1)/2=N s/total s; field_simp; ring

/-- **An anisotropic rational binary quadratic form is isotropic at half the primes.**
For nonzero rational coefficients of an anisotropic binary form, the finite-prime set of
local isotropy has relative Dirichlet density $1/2$. The limit is from above at one and is
normalized by the sum over all rational primes.

Source: posed as an exercise in Pete L. Clark, *Quadratic Forms over Global Fields*, §3.1,
exercise (b) following Theorem 15, p. 10,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
This is the rational case; the proof by a quadratic character is derived here. -/
public theorem binary_isotropy_prime_density (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (han : ¬∃ x y : ℚ, (x≠0 ∨ y≠0) ∧ a*x^2+b*y^2=0) :
    let S := {p : Nat.Primes | letI : Fact p.val.Prime := ⟨p.prop⟩
                               ∃ x y : ℚ_[p], (x≠0 ∨ y≠0) ∧ (a:ℚ_[p])*x^2+(b:ℚ_[p])*y^2=0}
    Tendsto (fun s : ℝ ↦ (∑' p : S, ((p.val.val:ℕ):ℝ)^(-s))/(∑' p : Nat.Primes,(p.val:ℝ)^(-s)))
      (𝓝[>] 1) (𝓝 (1/2)) := by
  classical
  intro S
  let r := -(a*b); have rn : r≠0 := neg_ne_zero.mpr (mul_ne_zero ha hb)
  obtain ⟨e,d,ed,hsq⟩ := exists_sq_mul_squarefree (r.num*(r.den:ℤ))
  let k := (e:ℚ)/r.den
  have en : e≠0 := fun h ↦ by simp [h,Rat.num_ne_zero.mpr rn,r.den_nz] at ed
  have kn : k≠0 := div_ne_zero (by exact_mod_cast en) (by exact_mod_cast r.den_nz)
  have rd : r=k^2*d := by
    have eq := congrArg (Int.cast : ℤ → ℚ) ed; push_cast at eq; dsimp [k]; field_simp
    linear_combination (r.den:ℚ)*r.mul_den_eq_num-eq
  have nonsq : ¬IsSquare r := fun h ↦ han ((isoSquare ha).mpr h)
  have d1 : d≠1 := fun h ↦ nonsq ⟨k,by rw [rd,h]; simp [sq]⟩
  let D := if d%4=1 then d else 4*d
  have fund : IsFundamentalDiscriminant D := by
    by_cases h : d%4=1
    · exact Or.inl ⟨by simpa [D,h] using hsq,by simp [D,h]⟩
    · refine Or.inr ⟨d,by simp [D,h],hsq,?_⟩
      have not4 : ¬4∣d := fun h ↦ (by decide : ¬IsUnit (2:ℤ)) (hsq 2 h)
      omega
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr fund.ne_zero⟩
  obtain ⟨χ,hχ,_⟩ := quadraticDirichletCharacter D fund
  obtain ⟨u,ou,hu⟩ := signedWitness hsq d1
  have chiu : χ u= -1 := by
    rw [hχ,kroneckerSym_eq_jacobiSym_of_odd _ _ ou]; dsimp [D]; split_ifs <;>
      simp [jacobiSym.mul_left,jacobiSym.at_four ou,hu]
  have nχ : χ≠1 := by
    intro h; rw [h] at chiu; by_cases unit : IsUnit (u:ZMod D.natAbs)
    · rw [MulChar.one_apply unit] at chiu; contradiction
    · rw [MulChar.map_nonunit _ unit] at chiu; contradiction
  refine density χ nχ S ?_
  have fin := (Set.finite_le_nat (2*D.natAbs)).preimage
    (show Function.Injective (Subtype.val : Nat.Primes → ℕ) from Subtype.val_injective).injOn
  filter_upwards [fin.compl_mem_cofinite] with p h
  let : Fact p.val.Prime := ⟨p.prop⟩
  have big : 2*D.natAbs<p.val := lt_of_not_ge h
  have odd : p.val≠2 := by have := NeZero.pos D.natAbs; omega
  have nd : ¬(p:ℤ)∣D := fun h ↦ by
    have := Nat.le_of_dvd (NeZero.pos D.natAbs) (Int.natCast_dvd.mp h); omega
  have eq : (p∈S) ↔ IsSquare (D:ℚ_[p]) := by
    change isot (a:ℚ_[p]) (b:ℚ_[p]) ↔ _; rw [isoSquare (Rat.cast_ne_zero.mpr ha)]
    have scal (z : ℚ_[p]) (hz : z≠0) (x : ℚ_[p]) : IsSquare (z^2*x) ↔ IsSquare x := by
      constructor
      · rintro ⟨t,ht⟩; refine ⟨t/z,?_⟩; field_simp; linear_combination ht
      · rintro ⟨t,rfl⟩; exact ⟨z*t,by ring⟩
    have lift := congrArg (Rat.cast : ℚ → ℚ_[p]) rd
    change ((-(a*b):ℚ):ℚ_[p])=_ at lift; push_cast at lift
    rw [lift,scal _ (Rat.cast_ne_zero.mpr kn)]; dsimp [D]; split_ifs
    · rfl
    · rw [Int.cast_mul,Int.cast_ofNat,show (4:ℚ_[p])=2^2 by norm_num,scal _ (by norm_num)]
  rw [eq,localSquare p odd D nd,hχ,kroneckerSym_prime _ _ p.prop]
  simp only [kroneckerAtPrime,odd,ite_false,p.prop,dite_true]
  rcases legendreSym.eq_one_or_neg_one p.val
    (fun e ↦ nd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)) with h|h <;> simp [h]

end MathlibExt.NumberTheory
