/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Tactic

/-!
# The two five-adic square roots of minus one

## References

* J. S. Milne, *Algebraic Number Theory*, Example 7.28.
-/

namespace PadicInt
open Filter Topology PowerSeries
local instance fiveSqrtPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma lin : IsLinearTopology ℤ_[5] ℤ_[5] := by
  refine ⟨Metric.nhds_basis_ball.to_hasBasis ?_ ?_⟩
  · intro r hr; let J : Ideal ℤ_[5] := {
      carrier := {x | ‖x‖<r}
      zero_mem' := by simpa using hr
      add_mem' := fun ha hb => (PadicInt.nonarchimedean ..).trans_lt (max_lt ha hb)
      smul_mem' := fun a x hx => by
        change ‖a*x‖<r; rw [norm_mul]; exact lt_of_le_of_lt
          (mul_le_of_le_one_left (norm_nonneg _) a.2) hx }
    have eq : (J:Set ℤ_[5])=Metric.ball 0 r := by ext x; simp [J,Metric.mem_ball,dist_zero_right]
    exact ⟨J,eq ▸ Metric.ball_mem_nhds _ hr,eq.subset⟩
  · intro J h; exact Metric.mem_nhds_iff.mp h
private noncomputable def half : ℤ_[5] :=
  (Units.val (IsUnit.unit (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (by decide : Nat.Coprime 5 2))))⁻¹ : ℤ_[5])
private lemma two_half : 2*half=1 := by
  let h : IsUnit (2:ℤ_[5]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 2))
  change 2 * h.unit⁻¹.val=1
  exact (congrArg (· * h.unit⁻¹.val) h.unit_spec.symm).trans h.unit.val_inv
private lemma ev : HasEval (-5 : ℤ_[5]) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [norm_neg,show ‖(5:ℤ_[5])‖=(5:ℝ)⁻¹ from PadicInt.norm_p]; norm_num
private noncomputable def series : ℤ_[5] :=
  letI := lin
  half * (PowerSeries.aeval (R := ℤ_[5]) ev) (binomialSeries ℤ_[5] half)
private lemma series_spec : HasSum (fun n => half*Ring.choose half n*(-5:ℤ_[5])^n) series ∧
    series^2= -1 ∧ PadicInt.toZMod series=3 := by
  let := lin
  let B := binomialSeries ℤ_[5] half
  let E : PowerSeries ℤ_[5] →ₐ[ℤ_[5]] ℤ_[5] := PowerSeries.aeval ev
  have hs := (hasSum_aeval (R := ℤ_[5]) ev B).mul_left half
  have hb : B^2=1+X := by
    rw [sq,←binomialSeries_add,show half+half=1 by rw [←two_mul,two_half]]
    simpa using (binomialSeries_nat (R := ℤ_[5]) (A := ℤ_[5]) 1)
  have hX : E X = -5 := by
    change (PowerSeries.aeval (R := ℤ_[5]) ev) X=_
    rw [PowerSeries.coe_aeval,PowerSeries.eval₂_X]
  have pow : series^2= -1 := by
    change (half*E B)^2= -1; rw [mul_pow,←map_pow,hb,map_add,map_one,hX]
    linear_combination (-2*half-1)*two_half
  have aux : ∃ t : PowerSeries ℤ_[5], B=1+X*t := by
    obtain ⟨t,ht⟩ := (PowerSeries.X_dvd_iff).mpr (show constantCoeff (B-1)=0 by simp [B])
    exact ⟨t,by rw [←ht]; ring⟩
  obtain ⟨t,ht⟩ := aux
  have hr := congrArg (PadicInt.toZMod (p := 5)) two_half
  have h2 : PadicInt.toZMod half=3 := by
    change PadicInt.toZMod (2*half)=PadicInt.toZMod 1 at hr
    rw [map_mul,map_ofNat,map_one] at hr
    generalize PadicInt.toZMod half=y at *; revert hr; decide +revert +kernel
  refine ⟨?_,pow,?_⟩
  · simpa [B,Algebra.smul_def,mul_assoc,series,E] using hs
  · change PadicInt.toZMod (half*E B)=_
    have he : E B=1+(-5)*E t := (congrArg E ht).trans
      ((map_add E _ _).trans (by rw [map_one,map_mul,hX]))
    rw [he]; simp [h2,map_ofNat,show (5:ZMod 5)=0 by decide]
private lemma residues : PadicInt.toZModPow 2 (-series)=7 := by
  let r := PadicInt.toZModPow 2 (-series); have h : r^2= -1 := by
    change (PadicInt.toZModPow 2 (-series))^2=_
    rw [←map_pow,neg_sq,series_spec.2.1,map_neg,map_one]
  have e : ZMod.cast r=(2:ZMod 5) := by
    change ((ZMod.castHom (by decide : 5 ∣ 5^2) (ZMod 5)) (PadicInt.toZModPow 2 (-series)))=_
    have comp : (ZMod.castHom (by decide : 5 ∣ 5^2) (ZMod 5)).comp (PadicInt.toZModPow 2) =
        PadicInt.toZMod := by
      apply ZMod.ringHom_eq_of_ker_eq; ext x
      obtain ⟨m,hm⟩ := Ideal.mem_span_singleton.mp (appr_spec 2 x)
      have eq : x=(x.appr 2:ℤ_[5])+5^2*m := by linear_combination hm
      rw [eq,RingHom.mem_ker,RingHom.mem_ker]
      simp [map_add,map_natCast,map_mul,map_pow,map_ofNat,show (5:ZMod 5)=0 by decide]
    change (((ZMod.castHom (by decide : 5 ∣ 5^2) (ZMod 5)).comp (PadicInt.toZModPow 2)) (-series))=_
    rw [comp,map_neg,series_spec.2.2]; decide +kernel
  change r=7; generalize r=x at *; revert h e; decide +revert +kernel
private lemma digits (n : ℕ) (c : ℕ) (hc : c % 5 = 2) (hm : 5 ^ (n + 1) ∣ c ^ 2 + 1) :
    ∃! d : Fin 5, 5^(n+2) ∣ (c+d.val*5^(n+1))^2+1 := by
  let m := 5^(n+1); let q := (c^2+1)/m
  have mpos : 0<m := by positivity
  have qm : q*m=c^2+1 := Nat.div_mul_cancel hm
  have equiv (d : ℕ) : 5^(n+2)∣(c+d*m)^2+1 ↔ 5∣q+2*c*d+d^2*m := by
    have ex : (c+d*m)^2+1=(q+2*c*d+d^2*m)*m := by nlinarith only [qm]
    rw [ex,show 5^(n+2)=5*m by dsimp [m]; ring]; exact Nat.mul_dvd_mul_iff_right mpos
  have md : m%5=0 := by dsimp [m]; simp [pow_succ]
  have tst (d : ℕ) : 5∣q+2*c*d+d^2*m ↔ (q%5+4*(d%5))%5=0 := by
    rw [Nat.dvd_iff_mod_eq_zero]; simp [Nat.add_mod,Nat.mul_mod,hc,md]
  have ex : ∃! d : Fin 5, (q%5+4*(d.val%5))%5=0 := by
    refine ⟨⟨q%5,Nat.mod_lt _ (by decide)⟩,?_,?_⟩
    · change (q%5+4*(q%5%5))%5=0; omega
    · intro y hy; apply Fin.ext; change y.val=q%5; have := y.isLt; omega
  obtain ⟨d,hd,uniq⟩ := ex
  exact ⟨d,((equiv d).trans (tst d)).mpr hd,fun y hy => uniq y (((equiv y).trans (tst y)).mp hy)⟩

/-- **$\sum_{n\ge0}\tfrac12\binom{1/2}{n}(-5)^n$ sums to a five-adic root of minus one; digit lifts
are unique.**
The series $\sum_{n\ge0}\tfrac12\binom{1/2}{n}(-5)^n$ converges to a square root $S$ of $-1$ in
$\mathbb Z_5$ that is congruent to three modulo five, and $-S$ is congruent to seven modulo
twenty-five. The roots of $x^2=-1$ in
$\mathbb Q_5$ are exactly $\pm S$. For a natural number $c$ congruent to two modulo five with
$5^{n+1}\mid c^2+1$, exactly one digit $d$ gives $5^{n+2}\mid(c+d\,5^{n+1})^2+1$. The canonical
approximants of $-S$ converge to $-S$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 7.28, p. 118, gives the digit recursion and the binomial series; the explicit
comparison of their two residue branches is derived here. -/
public theorem five_adic_sqrt_neg_one_binomial_and_digits :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ h S : ℤ_[5], 2*h=1 ∧ HasSum (fun n => h*Ring.choose h n*(-5:ℤ_[5])^n) S ∧
    S^2= -1 ∧ PadicInt.toZMod S=3 ∧ PadicInt.toZModPow 2 (-S)=7 ∧
    (∀ x : ℚ_[5], x^2= -1 ↔ x=(S:ℚ_[5]) ∨ x= -(S:ℚ_[5])) ∧
    (∀ n c : ℕ, c%5=2 → 5^(n+1)∣c^2+1 → ∃! d : Fin 5, 5^(n+2)∣(c+d.val*5^(n+1))^2+1) ∧
    Tendsto (fun n : ℕ => (((-S).appr (n+1)):ℤ_[5])) atTop (𝓝 (-S)) := by
  refine ⟨half,series,two_half,series_spec.1,series_spec.2.1,series_spec.2.2,residues,?_,digits,?_⟩
  · intro x; have ss : (series:ℚ_[5])^2= -1 := by
      simpa only [PadicInt.coe_pow,PadicInt.coe_neg,PadicInt.coe_one] using
        congrArg (fun a : ℤ_[5] => (a:ℚ_[5])) series_spec.2.1
    rw [←ss,sq_eq_sq_iff_eq_or_eq_neg]
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (g := fun n : ℕ => (5:ℝ)^(-(n+1):ℤ))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · simp_rw [show ∀ n : ℕ, (5:ℝ)^(-(n+1):ℤ)=(5⁻¹:ℝ)^(n+1) from fun n => by
        rw [zpow_neg]; norm_cast; simp [inv_pow]]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤5⁻¹)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    · rw [norm_sub_rev]; exact (norm_le_pow_iff_mem_span_pow _ _).mpr (appr_spec _ _)
end PadicInt
