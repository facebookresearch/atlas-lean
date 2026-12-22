/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real Nat

/-- **Exposure-weighted Poisson splitting and the likelihood classes of a rate.**
Fix exposures $a, b > 0$, let $m(\mu,k) = e^{-\mu}\mu^k/k!$ (with $0^0 = 1$) and
$L(r,(i,j)) = m(ar,i)\, m(br,j)$. For every real $r$ and all counts $i, j$,
$L(r,(i,j)) = m((a+b)r,\, i+j)\binom{i+j}{i}(a/(a+b))^i(b/(a+b))^j$;
this is an algebraic identity, and for $r \ge 0$ it factors the joint mass of independent
Poisson counts with means $ar$ and $br$ into a Poisson mass with mean $(a+b)r$ for the total and
a binomial allocation that does not depend on $r$. Moreover, for count pairs $u, v$ there is a
constant $c > 0$ with $L(r,u) = c\,L(r,v)$ for every $r > 0$ exactly when $u$ and $v$ have the same
total.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.17, p. 178, asks for sufficiency of the sum for equal-rate
Poisson observations. The unequal exposures, allocation formula, and converse criterion
for likelihood proportionality are derived here for two counts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_exposure_split (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let mass := fun (μ : ℝ) (i : ℕ) => exp (-μ) * μ^i / i.factorial
    let L := fun (r : ℝ) (u : ℕ × ℕ) => mass (a*r) u.1 * mass (b*r) u.2
    (∀ (r : ℝ) (i j : ℕ), L r (i,j) = mass ((a+b)*r) (i+j) *
      (((i+j).choose i : ℝ) * (a/(a+b))^i * (b/(a+b))^j)) ∧
      ∀ u v : ℕ × ℕ, (∃ c > (0 : ℝ), ∀ r > (0 : ℝ), L r u = c * L r v) ↔
        u.1 + u.2 = v.1 + v.2 := by
  intro mass L
  let k := fun u : ℕ × ℕ => (a^u.1 / u.1.factorial) * (b^u.2 / u.2.factorial)
  have pos u : 0 < k u := by dsimp only [k]; positivity
  have shape r (u : ℕ × ℕ) : L r u = exp (-((a+b)*r)) * r^(u.1+u.2) * k u := by
    have ee : exp (-(a*r))*exp (-(b*r)) = exp (-((a+b)*r)) := by rw [← exp_add]; congr 1; ring
    dsimp only [L,mass,k]; rw [←ee,pow_add,mul_pow,mul_pow]; ring
  constructor
  · intro r i j; rw [shape]; dsimp only [mass,k,Prod.fst,Prod.snd]
    have coef : (((i+j).choose i : ℕ) : ℝ) * i.factorial * j.factorial = (i+j).factorial := by
      have e : (i+j).choose i * i.factorial * j.factorial = (i+j).factorial := by
        simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      exact_mod_cast e
    have zn : a+b ≠ 0 := (add_pos ha hb).ne'
    rw [mul_pow,div_pow,div_pow,pow_add (a+b)]; field_simp [zn]; rw [←coef]; ring
  · intro u v; constructor
    · rintro ⟨c,hc,h⟩; have h1 := h 1 zero_lt_one; have h2 := h 2 (by norm_num)
      simp only [shape,one_pow,mul_one] at h1
      have eq1 : k u = c*k v := by
        apply mul_left_cancel₀ (exp_pos (-(a+b))).ne'
        calc
          _ = c*(exp (-(a+b))*k v) := h1
          _ = _ := by ring
      simp only [shape,eq1] at h2
      have eq2 : (2:ℝ)^(u.1+u.2) = 2^(v.1+v.2) := by
        have z : exp (-((a+b)*2)) * (c*k v) * (2:ℝ)^(u.1+u.2) =
            exp (-((a+b)*2)) * (c*k v) * 2^(v.1+v.2) := by linarith only [h2]
        exact mul_left_cancel₀ (mul_ne_zero (exp_pos _).ne' (mul_ne_zero hc.ne' (pos v).ne')) z
      exact (pow_right_strictMono₀ (by norm_num : 1 < (2:ℝ)) |>.injective) eq2
    · intro h; refine ⟨k u/k v,div_pos (pos u) (pos v),?_⟩; intro r _
      rw [shape,shape,h]; field_simp [(pos v).ne']

end InformationTheory
