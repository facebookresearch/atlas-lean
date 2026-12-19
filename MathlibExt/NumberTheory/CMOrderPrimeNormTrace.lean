/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Prime norms, trace coordinates, and the generated quadratic order

## References

* Andrew Sutherland, MIT 18.783, Fall 2025, Lecture 21, Theorem 21.5.
-/

namespace QuadraticAlgebra

private lemma order_index {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index = z.im.natAbs := by
  let O := QuadraticAlgebra ℤ a b
  let F : O →+ ZMod z.im.natAbs := {
    toFun w := (w.im:ZMod z.im.natAbs)
    map_zero' := by change ((0:ℤ):ZMod z.im.natAbs)=0; simp
    map_add' := by intro x y; change ((x.im+y.im:ℤ):ZMod z.im.natAbs)=_; rw [Int.cast_add] }
  have g (w : O) : F w=0 ↔ z.im ∣ w.im := by
    rw [show F w=(w.im:ZMod z.im.natAbs) from rfl,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ←Int.natAbs_dvd_natAbs]; simp
  have sur : Function.Surjective F := by
    intro t; obtain ⟨j,e⟩ := ZMod.intCast_surjective t; exact ⟨⟨0,j⟩,e⟩
  let S := Algebra.adjoin ℤ {z}
  have ker : S.toSubring.toAddSubgroup=F.ker := by
    ext w; change w ∈ S ↔ F w=0; rw [g]; constructor
    · intro hw; induction hw using Algebra.adjoin_induction with
      | mem x h => rw [Set.mem_singleton_iff.mp h]
      | algebraMap x => simp
      | add x y _ _ h₁ h₂ => simpa only [im_add] using dvd_add h₁ h₂
      | mul x y _ _ h₁ h₂ =>
        rw [im_mul]; obtain ⟨j,hj⟩ := h₁; obtain ⟨k,hk⟩ := h₂
        refine ⟨x.re*k+j*y.re+b*j*y.im,?_⟩; rw [hj,hk]; ring
    · rintro ⟨v,hv⟩
      have eqn : w=algebraMap ℤ O (w.re-v*z.re)+v • z := by
        apply QuadraticAlgebra.ext
        · change w.re=w.re-v*z.re+v*z.re; ring
        · change w.im=0+v*z.im; rw [hv]; ring
      rw [eqn]; exact S.add_mem (S.algebraMap_mem _) (S.smul_mem (Algebra.subset_adjoin rfl) v)
  rw [ker,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv,Nat.card_zmod]

/-- **Norm-$n$ elements of a quadratic order and signed trace coordinates.**
Let $a,b,n$ be integers, and use the integral basis $1,\omega$ with $\omega^2=b\omega+a$
and $D=b^2+4a$. There is a bijection $e$ from the elements $\lambda$ of norm $n$ to the
integer pairs $(t,v)$ with $4n=t^2-Dv^2$, given by $e(\lambda)=(t,v)$ where $t$ is the
trace of $\lambda$ and $v$ its coefficient of $\omega$. For every such $\lambda$,
the subring $\mathbb Z[\lambda]$ has additive index $|v|$ in the given order (index $0$
meaning infinite index, when $v=0$).

Source: Andrew Sutherland, [MIT 18.783, Lecture 21](https://math.mit.edu/classes/18.783/2025/LectureNotes21.pdf), Fall 2025, Theorem 21.5(i),(iv), pp. 4–5 and the trace/norm calculation on p. 8. -/
public theorem norm_trace_coordinates (a b n : ℤ) :
    let O := QuadraticAlgebra ℤ a b; let D := discr a b
    ∃ e : {z : O // z.norm=n} ≃ {q : ℤ × ℤ // 4*n=q.1^2-D*q.2^2},
      ∀ z, (e z).val=(trace z.val,z.val.im) ∧
        (Algebra.adjoin ℤ {z.val}).toSubring.toAddSubgroup.index=(e z).val.2.natAbs := by
  intro O D
  let S := {z : O // z.norm=n}; let T := {q : ℤ × ℤ // 4*n=q.1^2-D*q.2^2}
  have parity (q : T) : 2 ∣ q.val.1-b*q.val.2 := by
    have E := congrArg (Int.castRingHom (ZMod 2)) q.2
    simp only [map_mul,map_sub,map_pow,map_ofNat,D,discr_def,map_add] at E
    have eqn : ∀ t v a b p : ZMod 2, 4*p=t^2-(b^2+4*a)*v^2 → t-b*v=0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simpa using eqn _ _ _ _ _ E
  let f (z : S) : T := ⟨(trace z.val,z.val.im),by simpa only [z.2] using four_mul_norm_eq z.val⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨z,hz⟩ ⟨w,hw⟩ e; apply Subtype.ext
      have tr := congrArg (fun t : T => t.val.1) e
      have im := congrArg (fun t : T => t.val.2) e
      change trace z=trace w at tr; change z.im=w.im at im
      rw [trace_def,trace_def,im] at tr; apply QuadraticAlgebra.ext
      · change z.re=w.re; omega
      · exact im
    · intro q; obtain ⟨u,hu⟩ := parity q
      let z : O := ⟨u,q.val.2⟩
      have tr : trace z=q.val.1 := by change 2*u+b*q.val.2=q.val.1; omega
      have H := four_mul_norm_eq z; rw [tr] at H
      have eqn : 4*z.norm=4*n := H.trans q.2.symm
      exact ⟨⟨z,by omega⟩,Subtype.ext (Prod.ext tr rfl)⟩
  exact ⟨Equiv.ofBijective f bij,fun z => ⟨rfl,order_index z.val⟩⟩

-- No sign condition on `D` is needed: the imaginary case `D < 0` of the source (a CM
-- order) is a special case, and the sign only restricts the setting, not the algebra.
-- The prime hypotheses are used only for the trace nondivisibility; the bijection and
-- the index formula hold for every norm (`norm_trace_coordinates`).
/-- **Prime norms and signed trace coordinates in a quadratic order.**
Let $a,b$ be integers, use the integral basis $1,\omega$ with $\omega^2=b\omega+a$, and let
$D=b^2+4a$. For an odd prime $p$ not dividing $D$, there is a bijection $e$ from the
elements $\lambda$ of norm $p$ to the integer pairs $(t,v)$ with $4p=t^2-Dv^2$, given by
$e(\lambda)=(t,v)$ where $t$ is the trace of $\lambda$ and $v$ its coefficient of $\omega$.
For every such $\lambda$, $p$ does not divide $t$, and the subring $\mathbb Z[\lambda]$ has
additive index $|v|$ in the given order.

Source: Andrew Sutherland, [MIT 18.783, Lecture 21](https://math.mit.edu/classes/18.783/2025/LectureNotes21.pdf), Fall 2025, Theorem 21.5(i),(iv), pp. 4–5 and the trace/norm calculation on p. 8. -/
public theorem cm_order_prime_norm_trace_coordinates (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (hodd : p ≠ 2) (hun : ¬(p:ℤ) ∣ discr a b) :
    let O := QuadraticAlgebra ℤ a b; let D := discr a b
    ∃ e : {z : O // z.norm=(p:ℤ)} ≃ {q : ℤ × ℤ // 4*(p:ℤ)=q.1^2-D*q.2^2},
      ∀ z, (e z).val=(trace z.val,z.val.im) ∧ ¬(p:ℤ) ∣ (e z).val.1 ∧
        (Algebra.adjoin ℤ {z.val}).toSubring.toAddSubgroup.index=(e z).val.2.natAbs := by
  intro O D
  obtain ⟨e,he⟩ := norm_trace_coordinates a b (p:ℤ)
  refine ⟨e,fun z => ⟨(he z).1,?_,(he z).2⟩⟩
  rw [(he z).1]
  change ¬(p:ℤ)∣trace z.val; intro hpt
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have H := four_mul_norm_eq z.val; rw [z.2] at H
  have hpt2 : (p:ℤ)∣(trace z.val)^2 := dvd_pow hpt (by decide)
  have hv2 : (p:ℤ)∣(discr a b)*z.val.im^2 := by
    have eqn : (discr a b)*z.val.im^2=(trace z.val)^2-4*p := by linarith
    rw [eqn]; exact dvd_sub hpt2 (dvd_mul_left _ _)
  have pv := pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hv2).resolve_left hun)
  obtain ⟨t,ht⟩ := hpt; obtain ⟨v,hv⟩ := pv
  rw [ht,hv] at H
  have eqn : (p:ℤ)*4=(p:ℤ)*((p:ℤ)*(t^2-(discr a b)*v^2)) := by linear_combination H
  have bad : p ∣ 4 := Int.natCast_dvd_natCast.mp
    ⟨_,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0) eqn⟩
  have d2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from bad)
  exact hodd (((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left hp.ne_one)

end QuadraticAlgebra
