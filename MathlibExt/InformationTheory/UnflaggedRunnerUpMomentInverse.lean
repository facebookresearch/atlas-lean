/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Two moments calibrate unflagged loss of the largest uniform reading.**
In a batch of $n=k+2$ independent uniforms on $[0,t]$, independently report the runner-up
instead of the largest with unknown chance $d\in[0,1]$. Let $m>0$ and $v$ be the raw first
and second moments of the report. Set $h=v(n+2)/[m^2n(n+1)]$. Feasibility is exactly
$(n+1)/n^2\le h\le1/(n-1)$. At every feasible point, including both endpoints, put
$r=\sqrt{1-(n-1)h}$. Then $d=(1-nr)/(1-r)$ and $t=m(n+1)/(n-d)$ are the only fit.
The normalized moment deficit is quadratic as the largest reading disappears completely.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, asks about sufficiency of a uniform sample maximum.
Proved here: the moment range and inverse for an unflagged maximum/runner-up mixture.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unflagged_runner_up_moment_inverse (k : ℕ) (m v : ℝ) (mp : 0 < m) :
    let n := (k:ℝ)+2; let h := v*(n+2)/(m^2*n*(n+1))
    let M := fun d t : ℝ => fun j : ℕ => ∫ x in (0:ℝ)..1,
      ((1-d)*n*x^(k+1)+d*n*(n-1)*x^k*(1-x))*(t*x)^j
    let r := sqrt (1-(n-1)*h); let D := (1-n*r)/(1-r); let T := m*(n+1)/(n-D)
    let ok := h∈Icc ((n+1)/n^2) (1/(n-1))
    (∀ d t : ℝ,0<t ∧ d∈Icc (0:ℝ) 1 ∧ M d t 1=m ∧ M d t 2=v ↔ ok ∧ d=D ∧ t=T) ∧
      ((∃ d t : ℝ,0<t ∧ d∈Icc (0:ℝ) 1 ∧ M d t 1=m ∧ M d t 2=v) ↔ ok) := by
  intro n h M r D T ok
  have nk : 0≤(k:ℝ) := Nat.cast_nonneg _; have n₁ : 0<n-1 := by dsimp only [n]; linarith
  have np : 0<n := by linarith only [n₁]
  have raw d t j : M d t j=t^j*((1-d)*n/(n+j)+d*n*(n-1)*(1/(n+j-1)-1/(n+j))) := by
    have row (x : ℝ) : ((1-d)*n*x^(k+1)+d*n*(n-1)*x^k*(1-x))*(t*x)^j=
        t^j*((1-d)*n*x^(k+j+1)+d*n*(n-1)*(x^(k+j)-x^(k+j+1))) := by
      simp only [pow_add,mul_pow]; ring
    have int (e : ℕ) : IntervalIntegrable (fun x : ℝ => x^e) volume 0 1 :=
      (by fun_prop : Continuous (fun x : ℝ => x^e)).intervalIntegrable _ _
    dsimp only [M]; simp_rw [row]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((int _).const_mul _)
        (((int _).sub (int _)).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (int _) (int _),integral_pow,integral_pow]
    push_cast; simp; dsimp only [n]; ring_nf; simp
  have first d t : M d t 1=t*(n-d)/(n+1) := by
    rw [raw]; push_cast; have u : n+1-1=n := by ring
    rw [u]; field_simp; ring
  have second d t : M d t 2=t^2*n*(n+1-2*d)/((n+1)*(n+2)) := by
    rw [raw]; push_cast; rw [show n+2-1=n+1 by ring]; field_simp; ring
  have calcFit d t (dt : 0<t) (di : d∈Icc (0:ℝ) 1) (e : M d t 1=m)
      (f : M d t 2=v) : ok ∧ d=D ∧ t=T := by
    have nd : 0<n-d := by linarith only [n₁,di.2]
    rw [first] at e; rw [second] at f
    have z : h=(n+1-2*d)/(n-d)^2 := by dsimp only [h]; rw [←e,←f]; field_simp
    have gap : 1-(n-1)*h=((1-d)/(n-d))^2 := by rw [z]; field_simp; ring
    have rt : r=(1-d)/(n-d) := by
      dsimp only [r]; rw [gap,sqrt_sq (div_nonneg (sub_nonneg.mpr di.2) nd.le)]
    have up : r<1 := rt ▸ (div_lt_one nd).mpr (by linarith only [n₁])
    have cap : r≤1/n := by rw [rt,div_le_div_iff₀ nd np]; nlinarith only [mul_nonneg di.1 n₁.le]
    have hh : h∈Icc ((n+1)/n^2) (1/(n-1)) := by
      constructor
      · rw [z,div_le_div_iff₀ (sq_pos_of_pos np) (sq_pos_of_pos nd)]
        nlinarith only [mul_nonneg di.1
          (show 0≤2*n-(n+1)*d by nlinarith only [n₁,di.2,mul_nonneg np.le (sub_nonneg.mpr di.2)])]
      · rw [le_div_iff₀ n₁]; linarith only [gap,sq_nonneg ((1-d)/(n-d))]
    have eq : d=D := by apply (eq_div_iff (sub_pos.mpr up).ne').mpr; rw [rt]; field_simp; ring
    exact ⟨hh,eq,by
      dsimp only [T]; rw [←eq]; apply (eq_div_iff nd.ne').mpr
      exact (div_eq_iff (by positivity)).mp e⟩
  have back (fit : ok) : 0<T ∧ D∈Icc (0:ℝ) 1 ∧ M D T 1=m ∧ M D T 2=v := by
    have nrd : 0≤1-(n-1)*h := by have e := (le_div_iff₀ n₁).mp fit.2; linarith only [e]
    have sq : r^2=1-(n-1)*h := sq_sqrt nrd
    have rn : 0≤r := sqrt_nonneg _
    have cap : r≤1/n := by
      have z := (div_le_iff₀ (sq_pos_of_pos np)).mp fit.1
      apply (le_div_iff₀ np).mpr
      nlinarith only [mul_le_mul_of_nonneg_left z n₁.le,
        congrArg (fun q : ℝ => n^2*q) sq,sq_nonneg (r*n-1)]
    have ru : r<1 := cap.trans_lt ((div_lt_one np).mpr (by linarith only [n₁]))
    have dd := sub_pos.mpr ru
    have dn : 0≤D := div_nonneg (by have z := (le_div_iff₀ np).mp cap; linarith only [z]) dd.le
    have du : D≤1 := (div_le_one dd).mpr (by nlinarith only [mul_nonneg rn n₁.le])
    have nd : 0<n-D := by linarith only [n₁,du]
    have tp : 0<T := div_pos (mul_pos mp (by positivity)) nd
    refine ⟨tp,⟨dn,du⟩,?_,?_⟩
    · rw [first]; dsimp only [T]; field_simp
    · rw [second]; have t₁ : T*(n-D)=m*(n+1) := div_mul_cancel₀ _ nd.ne'
      have a : 1-D=r*(n-D) := by dsimp only [D]; field_simp; ring
      have hh : h*(n-D)^2=n+1-2*D := by
        have e := congrArg (fun q : ℝ => q*(n-D)^2) sq; have z := congrArg (fun q : ℝ => q^2) a
        apply (mul_left_cancel₀ n₁.ne'); linarith only [e,z]
      rw [←hh]; dsimp only [h,T]; field_simp
  have one d t : _ ↔ ok ∧ d=D ∧ t=T := ⟨fun ⟨a,b,c,e⟩ => calcFit _ _ a b c e,
    fun ⟨a,e,f⟩ => e ▸ f ▸ back a⟩
  exact ⟨one,⟨fun ⟨d,t,z⟩ => ((one _ _).mp z).1,fun z => ⟨D,T,back z⟩⟩⟩

end InformationTheory
