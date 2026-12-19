/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.Pinsker
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.Convex.EntropyStrongConvexity

namespace InformationTheory

open Finset Real

/-- **Separating two input laws gives a quantitative KL convexity gap.**
On a finite alphabet take probability laws $p,q$ and a probability law $r$ that is positive at
every atom, and write $D(a\Vert b)=\sum_i a_i\log(a_i/b_i)$ (natural log, with
$0\log 0=0$). For $t\in[0,1]$ set $m=tp+(1-t)q$. Then $m$ sums to one, $D(m\Vert r)\ge0$, and
the gap $tD(p\Vert r)+(1-t)D(q\Vert r)-D(m\Vert r)$ equals $tD(p\Vert m)+(1-t)D(q\Vert m)$
and is at least $2t(1-t)\operatorname{TV}(p,q)^2$, where
$\operatorname{TV}(p,q)=\frac12\sum_i|p_i-q_i|$. At $t=0$ and $t=1$ the gap is zero, even for
disjoint supports.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.37, displayed strong convexity bound, p. 182. The
exercise asks for the strong convexity bound with factor $2t(1-t)\log e$. The finite-alphabet
identity for the gap as two weighted divergences, including both endpoints and the lower bound
in nats, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem strong_mixture_kl_gap {X : Type*} [Fintype X] (p q r : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (rn : ∑ i, r i = 1)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let D := fun (a b : X → ℝ) => ∑ i, a i * log (a i / b i)
    let m := fun i => t * p i + (1 - t) * q i
    let gap := t * D p r + (1 - t) * D q r - D m r
    (∑ i, m i) = 1 ∧ gap = t * D p m + (1 - t) * D q m ∧
      2 * t * (1 - t) * ((∑ i, |p i - q i|) / 2) ^ 2 ≤ gap ∧ 0 ≤ D m r := by
  intro D m gap
  have mn : ∑ i,m i=1 := by dsimp [m]; rw [sum_add_distrib,← mul_sum,← mul_sum,pn,qn]; ring
  have m0 i : 0≤m i := add_nonneg (mul_nonneg ht.1 (hp _)) (mul_nonneg (sub_nonneg.mpr ht.2) (hq _))
  have dr := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support m r m0
    (fun i => (hr i).le) mn rn (fun i h => ((hr i).ne' h).elim)
  have dn : 0≤D m r := by dsimp [D]; nlinarith [sq_nonneg (∑ i, |m i-r i|)]
  refine ⟨mn,?_⟩
  rcases ht.1.eq_or_lt with e|lo
  · subst t; simpa [gap,m,D] using dn
  rcases ht.2.eq_or_lt with e|hi
  · subst t; simpa [gap,m,D] using dn
  have u0 := sub_pos.mpr hi
  have ps i (e : m i=0) : p i=0 := by
    by_contra h
    have pos := lt_of_le_of_ne (hp i) (Ne.symm h)
    nlinarith [mul_pos lo pos,mul_nonneg u0.le (hq i),show t*p i+(1-t)*q i=0 from e]
  have qs i (e : m i=0) : q i=0 := by
    by_contra h
    have pos := lt_of_le_of_ne (hq i) (Ne.symm h)
    nlinarith [mul_pos u0 pos,mul_nonneg ht.1 (hp i),show t*p i+(1-t)*q i=0 from e]
  have atom i : t*(p i*log (p i/r i))+(1-t)*(q i*log (q i/r i))-m i*log (m i/r i) =
      t*(p i*log (p i/m i))+(1-t)*(q i*log (q i/m i)) := by
    by_cases e : m i=0
    · simp [e,ps i e,qs i e]
    have split x b (xb : 0≤x) (bp : 0<b) : x*log (x/b)=x*log x-x*log b := by
      rcases xb.eq_or_lt with h|h; · simp [← h]
      rw [log_div h.ne' bp.ne',mul_sub]
    rw [split _ _ (hp _) (hr _),split _ _ (hq _) (hr _),split _ _ (m0 _) (hr _),
      split _ _ (hp _) (lt_of_le_of_ne (m0 _) (Ne.symm e)),
      split _ _ (hq _) (lt_of_le_of_ne (m0 _) (Ne.symm e))]; dsimp [m]; ring
  have iden : gap=t*D p m+(1-t)*D q m := by
    have h := sum_congr (rfl : univ=(univ:Finset X)) fun i _ => atom i
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
    exact h
  refine ⟨iden,?_,dn⟩
  -- the lower bound is the strong convexity of the entropy after cancelling the linear terms
  classical
  let e := Fintype.equivFin X
  let toL : (X → ℝ) → MathlibExt.Analysis.Convex.MirrorDescentEntropy.L1 (Fintype.card X) :=
    fun v => WithLp.toLp 1 (fun k => v (e.symm k))
  have ent v : MathlibExt.Analysis.Convex.MirrorDescentEntropy.entropy (toL v) =
      ∑ i, v i * log (v i) := by
    simp only [MathlibExt.Analysis.Convex.MirrorDescentEntropy.entropy, toL]
    exact e.symm.sum_comp (fun i => v i * log (v i))
  have mem v (h0 : ∀ i, 0 ≤ v i) (h1 : ∑ i, v i = 1) :
      toL v ∈ MathlibExt.Analysis.Convex.MirrorDescentEntropy.simplex _ :=
    ⟨fun k => by simpa [toL] using h0 _, by simpa [toL, e.symm.sum_comp] using h1⟩
  have comb : t • toL p + (1 - t) • toL q = toL m := by ext k; simp [toL, m]
  have norm : ‖toL p - toL q‖ = ∑ i, |p i - q i| := by
    rw [PiLp.norm_eq_of_L1]; simp only [toL, PiLp.sub_apply, Real.norm_eq_abs]
    exact e.symm.sum_comp (fun i => |p i - q i|)
  have sc := MathlibExt.Analysis.Convex.EntropyStrongConvexity.strongConvexOn_entropy.2
    (mem p hp pn) (mem q hq qn) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [comb, ent, norm, smul_eq_mul] at sc
  have split x b (xb : 0≤x) (bp : 0<b) : x*log (x/b)=x*log x-x*log b := by
    rcases xb.eq_or_lt with h|h; · simp [← h]
    rw [log_div h.ne' bp.ne',mul_sub]
  have dsplit a (ha : ∀ i, 0 ≤ a i) : D a r = ∑ i, a i * log (a i) - ∑ i, a i * log (r i) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => split _ _ (ha i) (hr i)
  have linr : ∑ i, m i * log (r i) =
      t * ∑ i, p i * log (r i) + (1 - t) * ∑ i, q i * log (r i) := by
    simp only [m, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have lin : gap = t * ∑ i, p i * log (p i) + (1 - t) * ∑ i, q i * log (q i) -
      ∑ i, m i * log (m i) := by
    simp only [gap]; rw [dsplit p hp, dsplit q hq, dsplit m m0, linr]; ring
  rw [lin]; nlinarith [sc]

end InformationTheory
