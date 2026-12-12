/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic

/-!
# Circle characters of the additive p-adic field

The standard character at $u/p^n$, for $u$ a p-adic integer, reads the residue of $u$
modulo $p^n$ as a $p^n$-th root of unity. For an arbitrary continuous character, first
scale its open kernel to contain the integers. Every bounded denominator then admits
an integral frequency; compactness selects one frequency simultaneously for all of them.

## References

* Keith Conrad, *The character group of Q*, §2 and Appendix A, pp. 9–10,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/characterQ.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Set
open scoped Topology

variable (p : ℕ) [hp : Fact p.Prime]

private noncomputable abbrev coord (n : ℕ) (u : ℤ_[p]) : ℚ_[p] := u/(p:ℚ_[p])^n
private noncomputable abbrev angle (n : ℕ) (u : ℤ_[p]) : Circle :=
  ZMod.toCircle (PadicInt.toZModPow n u)

private lemma coordShift (n k : ℕ) (u : ℤ_[p]) :
    coord p (n+k) ((p:ℤ_[p])^k*u)=coord p n u := by
  dsimp [coord]; rw [pow_add]; field_simp [hp.out.ne_zero]

private lemma angleShift (n k : ℕ) (u : ℤ_[p]) :
    angle p (n+k) ((p:ℤ_[p])^k*u)=angle p n u := by
  let a := (PadicInt.toZModPow n u).val
  have ha : PadicInt.toZModPow n u = (a : ZMod (p^n)) := (ZMod.natCast_zmod_val _).symm
  have hd : (p:ℤ_[p])^n ∣ u-a := by
    apply Ideal.mem_span_singleton.mp
    rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,ha,sub_self]
  have hm : PadicInt.toZModPow (n+k) ((p:ℤ_[p])^k*u) = ((p^k*a:ℕ):ZMod (p^(n+k))) := by
    apply sub_eq_zero.mp
    rw [← map_natCast (PadicInt.toZModPow (n+k)),← map_sub,← RingHom.mem_ker,
      PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    obtain ⟨b,hb⟩ := hd; refine ⟨b,?_⟩; push_cast; rw [pow_add]; linear_combination (p:ℤ_[p])^k*hb
  apply Subtype.ext; dsimp only [angle]; rw [hm,ha,ZMod.toCircle_natCast,ZMod.toCircle_natCast]
  push_cast; congr 1; rw [pow_add]; field_simp [hp.out.ne_zero]

private lemma cover (x : ℚ_[p]) : ∃ n u, coord p n u=x := by
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt p (show 0 < (‖x‖+1)⁻¹ by positivity)
  let u := (p:ℚ_[p])^n*x
  have small : ‖u‖ ≤ 1 := by
    rw [norm_mul,norm_pow,Padic.norm_p,inv_pow]; rw [zpow_neg,zpow_natCast] at hn
    have T := (inv_lt_inv₀ (by exact_mod_cast pow_pos hp.out.pos n) (by positivity)).mp hn
    rw [inv_mul_eq_div,div_le_one (by exact_mod_cast pow_pos hp.out.pos n)]; linarith
  refine ⟨n,⟨u,small⟩,?_⟩; dsimp [coord,u]; field_simp [hp.out.ne_zero]

private lemma compatible {n m : ℕ} {u v : ℤ_[p]} (h : coord p n u = coord p m v) :
    angle p n u=angle p m v := by
  wlog le : n ≤ m generalizing n m u v
  · exact (this h.symm (by omega)).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have e : (p:ℤ_[p])^k*u=v := by
    apply Subtype.ext; have H := (coordShift p n k u).trans h
    exact (div_left_inj₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mp H
  rw [← e,angleShift]

private noncomputable def phase (x : ℚ_[p]) : Circle :=
  angle p (cover p x).choose (cover p x).choose_spec.choose
private lemma phase_spec (n : ℕ) (u : ℤ_[p]) : phase p (coord p n u)=angle p n u :=
  compatible p (cover p (coord p n u)).choose_spec.choose_spec

private noncomputable def standard : AddChar ℚ_[p] Circle where
  toFun := phase p
  map_zero_eq_one' := by
    have h := phase_spec p 0 0
    simpa only [coord,PadicInt.coe_zero,zero_div,angle,map_zero,AddChar.map_zero_eq_one] using h
  map_add_eq_mul' x y := by
    obtain ⟨n,u,rfl⟩ := cover p x; obtain ⟨m,v,rfl⟩ := cover p y
    let U := (p:ℤ_[p])^m*u; let V := (p:ℤ_[p])^n*v
    have hx : coord p (n+m) U=coord p n u := coordShift ..
    have hy : coord p (n+m) V=coord p m v := by rw [add_comm n m]; exact coordShift ..
    rw [← hx,← hy,show coord p (n+m) U+coord p (n+m) V=coord p (n+m) (U+V) by simp [coord,add_div],
      phase_spec,phase_spec,phase_spec]
    simp [angle,AddChar.map_add_eq_mul]

private lemma standard_spec (n : ℕ) (u : ℤ_[p]) : standard p (coord p n u) = angle p n u :=
  phase_spec ..
private lemma integral_one (u : ℤ_[p]) : standard p (u : ℚ_[p])=1 := by
  have tr : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have H := standard_spec p 0 u
  simpa only [coord,pow_zero,div_one,angle,
    show PadicInt.toZModPow 0 u=0 from Subsingleton.elim ..,AddChar.map_zero_eq_one] using H
private lemma continuous_standard : Continuous (standard p) := by
  apply continuous_iff_continuousAt.mpr; intro x
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
  have h := integral_one p ⟨y-x,le_of_lt (by simpa [dist_eq_norm] using hy)⟩
  change standard p x=standard p y
  exact (div_eq_one.mp (by
    simpa only [AddChar.map_sub_eq_div] using h : standard p y / standard p x = 1)).symm


private lemma circle_small (z : Circle) (h : ∀ n : ℕ, ‖(z:ℂ)^n-1‖ < 1/2) : z=1 := by
  by_contra ne
  have nz : (z:ℂ)-1≠0 := sub_ne_zero.mpr (fun he ↦ ne (Subtype.ext he))
  have pos := norm_pos_iff.mpr nz
  obtain ⟨n,hn⟩ := exists_nat_gt (4/‖(z:ℂ)-1‖)
  let S := ∑ k ∈ Finset.range n, (z:ℂ)^k
  have lb : (n:ℝ)/2 ≤ S.re := by
    have each (k : ℕ) : (1:ℝ)/2 ≤ ((z:ℂ)^k).re := by
      have T := Complex.abs_re_le_norm ((z:ℂ)^k-1); rw [abs_le] at T
      simp only [Complex.sub_re,Complex.one_re] at T; linarith [h k,T.1]
    have H := Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ each i)
    simpa [S,Complex.re_sum,div_eq_mul_inv] using H
  have ub := congrArg (fun v : ℂ ↦ ‖v‖) (geom_sum_mul (z:ℂ) n)
  change ‖S*((z:ℂ)-1)‖=‖(z:ℂ)^n-1‖ at ub; rw [norm_mul] at ub
  have hn' := (div_lt_iff₀ pos).mp hn
  nlinarith only [ub,h n,hn',mul_le_mul_of_nonneg_right (lb.trans (Complex.re_le_norm S)) pos.le]

private lemma conductor (χ : AddChar ℚ_[p] Circle) (hc : Continuous χ) :
    ∃ s : ℕ, χ ((p:ℚ_[p])^s)=1 := by
  have cont : Continuous (fun x : ℚ_[p] ↦ (χ x : ℂ)) := continuous_subtype_val.comp hc
  obtain ⟨δ,hd,prop⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) (1/2) (by norm_num)
  obtain ⟨s,hs⟩ := PadicInt.exists_pow_neg_lt p hd
  refine ⟨s,circle_small _ (fun n ↦ ?_)⟩
  have small : dist (n • (p:ℚ_[p])^s) 0 < δ := by
    rw [dist_zero_right,nsmul_eq_mul,norm_mul,norm_pow,Padic.norm_p,inv_pow]
    have le : ‖(n:ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (n:ℤ_[p])
    exact (mul_le_of_le_one_left (by positivity) le).trans_lt (by simpa [zpow_neg] using hs)
  have E := prop small
  rw [χ.map_nsmul_eq_pow] at E
  simpa only [dist_eq_norm,AddChar.map_zero_eq_one,Circle.coe_one,Circle.coe_pow] using E

private lemma matching (χ : AddChar ℚ_[p] Circle) (hc : Continuous χ) (h1 : χ 1 = 1) :
    ∃ v : ℤ_[p], ∀ x : ℚ_[p], χ x=standard p ((v:ℚ_[p])*x) := by
  let S (n : ℕ) := {v : ℤ_[p] | ∀ u : ℤ_[p], χ (coord p n u)=standard p ((v:ℚ_[p])*coord p n u)}
  have closed (n : ℕ) : IsClosed (S n) := by
    change IsClosed {v : ℤ_[p] | ∀ u : ℤ_[p], _}; rw [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_eq continuous_const ((continuous_standard p).comp
      ((continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).mul continuous_const))
  have nested (n : ℕ) : S (n+1) ⊆ S n := by
    intro v hv u; rw [← coordShift p n 1 u]; exact hv _
  have inhabited (n : ℕ) : (S n).Nonempty := by
    let t := coord p n 1
    have pn : (p:ℚ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have E : (χ t)^(p^n)=1 := by
      rw [← χ.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_pow]; dsimp [t,coord]; simpa [pn] using h1
    let w : rootsOfUnity (p^n) Circle := ⟨(toUnits (χ t) : Circleˣ),by
      rw [mem_rootsOfUnity']; exact E⟩
    obtain ⟨k,hk⟩ := (bijective_rootsOfUnityAddChar (p^n)).surjective w
    have kval : ZMod.toCircle k=χ t :=
      congrArg (fun e : rootsOfUnity (p^n) Circle ↦ (e.val : Circle)) hk
    let v : ℤ_[p] := k.val
    have spec : standard p ((v:ℚ_[p])*t)=χ t := by
      rw [show (v:ℚ_[p])*t=coord p n v by simp [coord,t,div_eq_mul_inv],standard_spec]
      simpa [angle,v] using kval
    refine ⟨v,?_⟩; intro u
    apply congr_fun (f := fun x : ℤ_[p] ↦ χ (coord p n x))
      (g := fun x : ℤ_[p] ↦ standard p ((v:ℚ_[p])*coord p n x)) _ u
    apply PadicInt.denseRange_natCast.equalizer
    · exact hc.comp ((continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).div_const _)
    · exact (continuous_standard p).comp (continuous_const.mul
        ((continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).div_const _))
    funext j; change χ (coord p n (j:ℤ_[p])) = standard p ((v:ℚ_[p])*coord p n (j:ℤ_[p]))
    rw [show coord p n (j:ℤ_[p])=j • t by simp [coord,t,nsmul_eq_mul,div_eq_mul_inv],
      show (v:ℚ_[p])*(j • t)=j • ((v:ℚ_[p])*t) by simp [nsmul_eq_mul]; ring,
      AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,spec]
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S nested inhabited (closed 0).isCompact closed
  exact ⟨v,fun x ↦ by obtain ⟨n,u,rfl⟩ := cover p x; exact (mem_iInter.mp hv n) u⟩

/-- **Continuous circle-valued characters of the additive p-adic field.**
For a prime $p$, the standard circle character $\psi$ at $u/p^n$, $u\in\mathbb Z_p$, is
$\exp(2\pi i r/p^n)$, where $r$ is the least residue of $u$ modulo $p^n$. Equivalently this
is $\exp(2\pi i\{u/p^n\}_p)$. Every continuous additive character of $\mathbb Q_p$ into
the circle has the form $x\mapsto\psi(yx)$ for a unique $y\in\mathbb Q_p$.

Source: Keith Conrad, *The character group of Q*, §2 and Appendix A, pp. 9–10,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/characterQ.pdf>. The simultaneous choice
of a frequency by compactness is derived here. This is the local assertion of Appendix A. -/
public theorem padic_circle_characters (p : ℕ) [hp : Fact p.Prime] :
    ∃ ψ : AddChar ℚ_[p] Circle, Continuous ψ ∧
      (∀ (n : ℕ) (u : ℤ_[p]), ψ ((u : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        ZMod.toCircle (PadicInt.toZModPow n u)) ∧
      ∀ χ : AddChar ℚ_[p] Circle, Continuous χ → ∃! y : ℚ_[p], ∀ x, χ x = ψ (y * x) := by
  refine ⟨standard p,continuous_standard p,standard_spec p,?_⟩
  intro χ hc; obtain ⟨s,hs⟩ := conductor p χ hc
  let b := (p:ℚ_[p])^s; have nb : b≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let η : AddChar ℚ_[p] Circle := χ.compAddMonoidHom (AddMonoidHom.mulLeft b)
  have hη : Continuous η := by
    change Continuous (fun x : ℚ_[p] ↦ χ (b*x))
    exact hc.comp (show Continuous (fun x : ℚ_[p] ↦ b*x) by fun_prop)
  obtain ⟨v,hv⟩ := matching p η hη (by simpa [η,b] using hs)
  have e (x : ℚ_[p]) : χ x=standard p ((v/b)*x) := by
    have T := hv (x/b); change χ (b*(x/b))=standard p ((v:ℚ_[p])*(x/b)) at T
    convert T using 1 <;> congr 1 <;> field_simp [nb]
  refine ⟨v/b,e,?_⟩; intro y hy; by_contra diff
  let t := coord p 1 1; let x := t/(y-v/b)
  have H : standard p t=1 := by
    have tx : (y-(v:ℚ_[p])/b)*x=t := by
      dsimp only [x]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr diff)
    rw [← tx,sub_mul,AddChar.map_sub_eq_div,← hy,← e,div_self']
  have nonzero : (1 : ZMod (p^1))≠0 := by
    have : Nontrivial (ZMod (p^1)) := by rw [pow_one]; infer_instance
    exact one_ne_zero
  apply nonzero; apply ZMod.injective_toCircle; rw [AddChar.map_zero_eq_one]
  simpa only [t,standard_spec,angle,map_one] using H

end MathlibExt.NumberTheory
