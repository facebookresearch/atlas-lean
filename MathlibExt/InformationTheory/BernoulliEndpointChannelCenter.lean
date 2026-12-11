/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real Set

private lemma coin_tangent {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    binEntropy x ≤ -x * log y - (1-x)*log (1-y) ∧
      (binEntropy x = -x * log y - (1-x)*log (1-y) ↔ x = y) := by
  have xp := hx.1; have xq := sub_pos.mpr hx.2; have yp := hy.1; have yq := sub_pos.mpr hy.2
  have aux (u v : ℝ) (up : 0 < u) (vp : 0 < v) : u*(log v-log u) ≤ v-u := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos vp up)) up.le
    rw [log_div vp.ne' up.ne'] at h; convert h using 1; field_simp
  have one := aux x y xp yp; have two := aux (1-x) (1-y) xq yq
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; unfold negMulLog
  refine ⟨by linarith only [one,two],⟨?_,?_⟩⟩
  · intro eq; by_contra ne
    have z := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos yp xp)
      (fun h => ne ((div_eq_one_iff_eq xp.ne').mp h).symm)) xp
    rw [log_div yp.ne' xp.ne'] at z
    have zz : x*(y/x-1) = y-x := by field_simp
    rw [zz] at z
    linarith only [eq,two,z]
  · rintro rfl; ring

/-- **Optimal output bias for a channel with two distinct interior Bernoulli rows.**
Let the two output biases be $0<a<b<1$. Any attainable output bias $z$ fixes the input
mixing probability at $(z-a)/(b-a)$. Its information in nats is binary entropy minus the
chord through the two row entropies. The unique maximum occurs at the logistic transform
of the negative chord slope, strictly between the rows. The reference output at this bias
also has equal KL divergence from both channel rows.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.23(a), pp. 178–179, relates channel capacity to covering its rows
by relative-entropy balls. The explicit bias and uniqueness for two Bernoulli rows are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bernoulli_endpoint_channel_center (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    let s := (binEntropy b - binEntropy a)/(b-a)
    let r := 1/(1+exp s)
    let I := fun z => binEntropy z - binEntropy a - (z-a)*s
    let D := fun x => -x*log r-(1-x)*log (1-r)-binEntropy x
    r ∈ Ioo a b ∧ IsGreatest (I '' Icc a b) (I r) ∧
      (∀ z ∈ Icc a b, I z = I r ↔ z = r) ∧ D a = I r ∧ D b = I r := by
  intro s r I D
  have hdiff x (hx : x ∈ Ioo a b) := hasDerivAt_binEntropy (ha.trans hx.1).ne'
    (hx.2.trans hb).ne
  obtain ⟨c,hc,der⟩ := exists_hasDerivAt_eq_slope binEntropy _ hab
    binEntropy_continuous.continuousOn hdiff
  change log (1-c)-log c = s at der
  have cp := ha.trans hc.1; have cq := sub_pos.mpr (hc.2.trans hb)
  have es : exp s = (1-c)/c := by rw [←der,exp_sub,exp_log cq,exp_log cp]
  have rc : r = c := by dsimp only [r]; rw [es]; field_simp [cp.ne']; ring
  subst c
  have hterm : binEntropy r = -r*log r-(1-r)*log (1-r) :=
    (coin_tangent ⟨cp,lt_trans hc.2 hb⟩ ⟨cp,lt_trans hc.2 hb⟩).2.mpr rfl
  have ident z : I r-I z = (-z*log r-(1-z)*log (1-r))-binEntropy z := by
    dsimp only [I]; rw [←der,hterm]; ring
  have chord : (b-a)*s = binEntropy b-binEntropy a := by dsimp only [s]; field_simp
  refine ⟨hc,⟨⟨r,⟨hc.1.le,hc.2.le⟩,rfl⟩,?_⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; have l := (coin_tangent (x:=z) (y:=r)
      ⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩ ⟨cp,hc.2.trans hb⟩).1; linarith only [ident z,l]
  · intro z hz; refine ⟨?_,fun e => by rw [e]⟩; intro e
    apply (coin_tangent ⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩ ⟨cp,hc.2.trans hb⟩).2.mp
    linarith only [ident z,e]
  · dsimp only [D]; have z := ident a; simp [I] at z; linarith only [z]
  · dsimp only [D]; have z := ident b; have ib : I b = 0 := by dsimp only [I]; linarith
    linarith only [z,ib]

end InformationTheory
