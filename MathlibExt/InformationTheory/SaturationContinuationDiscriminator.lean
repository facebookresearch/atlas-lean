/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Matching the first three readings orders all later hyperbolic and exponential responses.**
A rectangular hyperbola with positive amplitude and half-response dose is fitted against a
saturating exponential with positive amplitude and per-step retention in $(0,1)$. Both allow
an arbitrary additive baseline. Suppose their readings agree at zero, one and two dose units.
From dose two onward each additional unit produces a strictly larger rise under the hyperbola;
at every dose beyond two its reading is strictly larger as well. No fitted amplitude
or baseline needs to be known for this comparison.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation in a linear dynamical system.
Proved here: the extrapolation order for these two saturating response models.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem saturation_continuation_discriminator (a b c r u v : ℝ) (ap : 0 < a) (cp : 0 < c)
    (rp : 0 < r) :
    let H := fun n : ℕ => u+a*n/(c+n)
    let E := fun n : ℕ => v+b*(1-r^n)
    H 0=E 0 → H 1=E 1 → H 2=E 2 → ∀ n : ℕ,2≤n →
      E (n+1)-E n<H (n+1)-H n ∧ E (n+1)<H (n+1) := by
  intro H E z one two
  let h := fun n : ℕ => H (n+1)-H n; let e := fun n : ℕ => E (n+1)-E n
  have hf n : h n=a*c/((c+n)*(c+n+1)) := by dsimp only [h,H]; push_cast; field_simp; ring
  have ef n : e n=b*(1-r)*r^n := by dsimp only [e,E]; rw [pow_succ]; ring
  have hpos n : 0<h n := hf n ▸ div_pos (mul_pos ap cp) (by positivity)
  have recE n : e (n+1)=e n*r := by rw [ef,ef,pow_succ]; ring
  have recH n : h (n+1)*(c+n+2)=h n*(c+n) := by rw [hf,hf]; push_cast; field_simp; ring
  have eq0 : h 0=e 0 := by dsimp only [h,e]; rw [one,z]
  have eq1 : h 1=e 1 := by dsimp only [h,e]; rw [two,one]
  have rate : r*(c+2)=c := by
    have h := recH 0; rw [eq1,recE,←eq0] at h; norm_num at h
    apply mul_left_cancel₀ (hpos 0).ne'; linarith only [h]
  have r1 : r<1 := by by_contra! g; nlinarith only [rate,mul_nonneg (sub_nonneg.mpr g) cp.le,rp]
  have strict n (np : 0<n) : h n*r<h (n+1) := by
    have p : (0:ℝ)<n := by exact_mod_cast np
    have f : r*(c+n+2)<c+n := by nlinarith only [rate,mul_pos p (sub_pos.mpr r1)]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0<c+n+2)).mp
    rw [recH]; nlinarith only [mul_lt_mul_of_pos_left f (hpos n)]
  have pair k : e (k+2)<h (k+2) ∧ E (k+2)≤H (k+2) := by
    induction k with
    | zero =>
      exact ⟨by rw [show e 2=e 1*r from recE 1,←eq1]; exact strict 1 (by decide),two.symm.le⟩
    | succ k ih =>
      have g := strict (k+2) (by omega); have b := mul_lt_mul_of_pos_right ih.1 rp
      refine ⟨?_,?_⟩
      · change e ((k+2)+1)<h ((k+2)+1); rw [recE]; exact b.trans g
      · have l := ih.1; dsimp only [e,h] at l; linarith only [l,ih.2]
  intro n hn; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]; have z := pair k
  exact ⟨z.1,by have g := z.1; dsimp only [e,h] at g; linarith only [g,z.2]⟩

end InformationTheory
