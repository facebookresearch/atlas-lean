/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial AdjoinRoot
private abbrev P := ℂ[X]
private abbrev T (n : ℕ) := AdjoinRoot ((X:P)^n)
private abbrev S (n : ℕ) := AdjoinRoot (((X:P)^2-4)^n)
private abbrev t (n : ℕ) := root ((X:P)^n)
private abbrev y (n : ℕ) := root (((X:P)^2-4)^n)
private def err (r : P) := r^2-4-X
private def approx : ℕ → P
  | 0 => 2
  | n + 1 => approx n - C (1 / 4 : ℂ) * err (approx n)
private lemma accuracy (n : ℕ) : X ∣ approx n - 2 ∧ X ^ (n + 1) ∣ err (approx n) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨0,by simp [approx]⟩
    · exact ⟨-1,by simp [approx,err]; ring⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih.1; obtain ⟨d,hd⟩ := ih.2
    have z : (X:P)^(n+1)=X*X^n := pow_succ' _ _
    constructor
    · exact ⟨c-C (1/4:ℂ)*X^n*d,by rw [approx,hd,z]; linear_combination hc⟩
    · refine ⟨d*(-C (1/2:ℂ)*c+C (1/16:ℂ)*X^n*d),?_⟩
      have ee : err (approx (n+1))=err (approx n)*(-C (1/2:ℂ)*(approx n-2)
          + C (1/16:ℂ)*err (approx n)) := by
        have c4 : 4*(C (1/4:ℂ):P)=1 := by
          simpa only [map_mul,map_ofNat,map_one] using
            congrArg (C : ℂ →+* P) (by norm_num : (4:ℂ)*(1/4)=1)
        have c2 : C (1/2:ℂ) = 2*C (1/4:ℂ) := by rw [← map_ofNat (C : ℂ →+* P) 2,← map_mul]; norm_num
        have c16 : C (1/16:ℂ) = (C (1/4:ℂ))^2 := by rw [← map_pow]; norm_num
        rw [approx,c2,c16]; change (approx n-C (1/4:ℂ)*err (approx n))^2-4-X=_
        dsimp [err]; linear_combination -((approx n)^2-4-X)*c4
      rw [ee,hc,hd,pow_succ X (n+1),z]; ring
private lemma stable (m n : ℕ) (h : m ≤ n) : X ^ (m + 1) ∣ approx n - approx m := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have z := (pow_dvd_pow (X:P) (Nat.succ_le_succ h)).trans (accuracy n).2
    convert dvd_sub ih (dvd_mul_of_dvd_right z (C (1/4:ℂ))) using 1; rw [approx]; ring
private def r (n : ℕ) := mk ((X:P)^(n+1)) (approx n)
private lemma square (n : ℕ) : (r n) ^ 2 = 4 + t (n + 1) := by
  have h := (mk_eq_zero (f := (X:P)^(n+1))).mpr (accuracy n).2
  simp only [err,map_sub,map_pow,map_ofNat,mk_X] at h; dsimp [r]; linear_combination h
private lemma nilT (n : ℕ) : t (n + 1) ^ (n + 1) = 0 := by
  exact (map_pow (mk ((X:P)^(n+1))) X (n+1)).symm.trans mk_self
private lemma unitT (n : ℕ) : IsUnit (r n) := by
  have nil : IsNilpotent (t (n+1)) := ⟨_,nilT n⟩
  have c4 : IsUnit (4 : T (n+1)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (4:ℂ) ≠ 0)).map
      (algebraMap ℂ (T (n+1)))
  apply (isUnit_pow_iff (by decide : 2≠0)).mp; rw [square]
  simpa only [add_comm (t (n+1)) 4] using nil.isUnit_add_right_of_commute c4 (Commute.all _ _)
private def res (n : ℕ) : T (n + 1) →ₐ[ℂ] ℂ := liftAlgHom _ (AlgHom.id ℂ ℂ) 0 (by simp)
private lemma res_r (n : ℕ) : res n (r n) = 2 := by
  rw [r,res,liftAlgHom_mk]; change (approx n).eval 0=2
  obtain ⟨c,h⟩ := (accuracy n).1; have e := congrArg (eval (0:ℂ)) h
  apply sub_eq_zero.mp; simpa using e
private lemma unitOfRes (n : ℕ) (z : T (n + 1)) (hz : res n z ≠ 0) : IsUnit z := by
  obtain ⟨p,rfl⟩ := mk_surjective z
  have pv : p.eval 0≠0 := hz
  have xv : ¬(X:P) ∣ p := by simpa [X_dvd_iff,coeff_zero_eq_eval_zero] using pv
  have cp : IsCoprime p (X^(n+1)) := (prime_X.coprime_iff_not_dvd.mpr xv).symm.pow_right
  obtain ⟨a,b,e⟩ := cp; apply isUnit_iff_dvd_one.mpr; refine ⟨mk _ a,?_⟩
  have h := congrArg (mk ((X:P)^(n+1))) e; simpa [mk_self,mul_comm] using h.symm
private lemma rootUnique (n : ℕ) (z : T (n + 1)) (sq : z ^ 2 = 4 + t (n + 1))
    (seed : res n z = 2) : z = r n := by
  have u := unitOfRes n (z+r n) (by rw [map_add,seed,res_r]; norm_num)
  apply sub_eq_zero.mp; apply u.mul_left_cancel; rw [mul_zero]; linear_combination sq-square n

private def evaluate (n : ℕ) (z : T (n + 1)) (sq : z ^ 2 = 4 + t (n + 1)) :
    S (n + 1) →ₐ[ℂ] T (n + 1) :=
  liftAlgHom _ (Algebra.ofId _ _) z (by
    simp only [eval₂_pow,eval₂_sub,eval₂_X,eval₂_ofNat,sq,add_sub_cancel_left]
    exact nilT n)
private def splitMap (n : ℕ) : S (n + 1) →ₐ[ℂ] T (n + 1) × T (n + 1) :=
  (evaluate n (r n) (square n)).prod (evaluate n (-r n) (by rw [neg_sq,square]))
private lemma xy (n : ℕ) : splitMap n (y (n + 1)) = (r n,-r n) := by
  apply Prod.ext <;> exact liftAlgHom_root ..
private lemma diag (n : ℕ) (z : T (n + 1)) : (z,z) ∈ (splitMap n).range := by
  obtain ⟨f,rfl⟩ := mk_surjective z; refine ⟨aeval ((y (n+1))^2-4) f,?_⟩
  change splitMap n (aeval ((y (n+1))^2-4) f) = _
  rw [← aeval_algHom_apply, map_sub,map_pow,map_ofNat,xy]
  have e : ((r n,-r n) : T (n+1) × T (n+1))^2-4=(t (n+1),t (n+1)) := by ext <;> simp [square]
  rw [e]; apply Prod.ext
  · exact (aeval_algHom_apply (AlgHom.fst ℂ _ _) (t (n+1),t (n+1)) f).symm.trans (aeval_eq _)
  · exact (aeval_algHom_apply (AlgHom.snd ℂ _ _) (t (n+1),t (n+1)) f).symm.trans (aeval_eq _)
private lemma onto (n : ℕ) : Function.Surjective (splitMap n) := by
  rintro ⟨a,b⟩; let u := (unitT n).unit
  let k := algebraMap ℂ (T (n+1)) (1/2); have two : (2:T (n+1))*k=1 := by
    have eq := congrArg (algebraMap ℂ (T (n+1))) (by norm_num : (2:ℂ)*(1/2)=1)
    simpa only [map_mul,map_ofNat,map_one] using eq
  let v := k*(a-b)*(↑u⁻¹ : T (n+1)); let w := k*(a+b)
  have h := (splitMap n).range.add_mem (diag n w)
    ((splitMap n).range.mul_mem (diag n v) (show (r n,-r n) ∈ _ from ⟨_,xy n⟩))
  have rr : (↑u⁻¹ : T (n+1))*r n=1 := u.inv_mul
  have vr : v*r n=k*(a-b) := by dsimp [v]; rw [mul_assoc,rr,mul_one]
  change (a,b) ∈ (splitMap n).range
  suffices eq : (a,b)=(w,w)+(v,v)*(r n,-r n) by rw [eq]; exact h
  apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
  · rw [vr]; dsimp [w]; linear_combination -a*two
  · rw [mul_neg,vr]; dsimp [w]; linear_combination -b*two
private def splitE (n : ℕ) : S (n + 1) ≃ₐ[ℂ] T (n + 1) × T (n + 1) := by
  have d : ((X:P)^2-4).natDegree=2 := by compute_degree!
  let finiteSquareMapSource : Module.Finite ℂ (S (n+1)) :=
    ((show ((X:P)^2-4).Monic by monicity; norm_num).pow _).finite_adjoinRoot
  let finiteSquareMapTarget : Module.Finite ℂ (T (n+1)) := (monic_X_pow _).finite_adjoinRoot
  have rank : Module.finrank ℂ (S (n+1))=Module.finrank ℂ (T (n+1) × T (n+1)) := by
    have rk (f : P) (hf : f ≠ 0) : Module.finrank ℂ (AdjoinRoot f) = f.natDegree :=
      (powerBasis hf).finrank
    have sn : (X^2-4:P) ≠ 0 := fun z ↦ by rw [z,natDegree_zero] at d; contradiction
    rw [Module.finrank_prod,rk _ (pow_ne_zero _ sn),rk _ (pow_ne_zero _ X_ne_zero),
      natDegree_pow,natDegree_pow,d,natDegree_X]; omega
  exact AlgEquiv.ofBijective (splitMap n)
    ⟨((splitMap n).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr (onto n),
      onto n⟩

/-- **Every finite neighborhood above four splits, while above zero the parameter squares.**
For $n\ge0$, $\mathbb C[Y]/((Y^2-4)^{n+1})\cong\mathbb C[t]/(t^{n+1})\times\mathbb C[t]/(t^{n+1})$
with $Y\mapsto(r,-r)$, where $r$ is the unique square root of $4+t$ in $\mathbb C[t]/(t^{n+1})$ with
$r\equiv2\pmod t$; these $r$ are compatible under truncation. Above $0$, $\mathbb
C[Y]/((Y^2)^{n+1})=\mathbb C[Y]/(Y^{2n+2})$ is a single branch of length $2n+2$.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 5, Example 5.29, p. 9,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes5.pdf#page=9>, gives the two prime
factorizations. The compatible descriptions at every positive precision are derived here. -/
public theorem square_map_split_and_ramified_thickenings :
    ∃ (r : ∀ n : ℕ, AdjoinRoot ((X : ℂ[X]) ^ (n + 1)))
      (E : ∀ n : ℕ, AdjoinRoot (((X : ℂ[X]) ^ 2 - 4) ^ (n + 1)) ≃ₐ[ℂ]
        AdjoinRoot ((X : ℂ[X]) ^ (n + 1)) × AdjoinRoot ((X : ℂ[X]) ^ (n + 1))),
      (∀ n, E n (root _) = (r n,-r n) ∧ (r n) ^ 2 = 4 + root _ ∧
        ∀ z : AdjoinRoot ((X : ℂ[X]) ^ (n + 1)), z ^ 2 = 4 + root _ →
          (liftAlgHom _ (AlgHom.id ℂ ℂ) 0 (by simp)) z = 2 → z = r n) ∧
      (∀ m n (h : m ≤ n), algHomOfDvd ℂ _ _ (pow_dvd_pow X (Nat.succ_le_succ h)) (r n) = r m) ∧
      ∀ n : ℕ, ∃ e : AdjoinRoot (((X : ℂ[X]) ^ 2) ^ (n + 1)) ≃ₐ[ℂ]
          AdjoinRoot ((X : ℂ[X]) ^ (2 * (n + 1))),
        e (root _) = root _ ∧ e ((root _) ^ 2) = (root _) ^ 2 := by
  refine ⟨r,splitE,fun n ↦ ⟨xy n,square n,rootUnique n⟩,?_,?_⟩
  · intro m n h
    change algHomOfDvd ℂ _ _ (pow_dvd_pow X (Nat.succ_le_succ h)) (mk _ (approx n))=mk _ (approx m)
    rw [← aeval_eq,← aeval_algHom_apply,algHomOfDvd_root,aeval_eq,mk_eq_mk]; exact stable _ _ h
  · intro n; let e := algEquivOfEq ℂ (((X:P)^2)^(n+1)) _ (pow_mul _ _ _).symm
    refine ⟨e,algEquivOfEq_root ..,by rw [map_pow,algEquivOfEq_root]⟩

end
end MetaMathlibExt
