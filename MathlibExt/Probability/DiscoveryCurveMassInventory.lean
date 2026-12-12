/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Atom-mass identification by discovery probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent uniform samples, p. 24; §6.1.2, finite laws and support, pp. 171–173. Vadhan
uses independent samples and discusses distributions on finite supports. The inverse
discovery-curve statement is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscoveryCurveMassInventory
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Expected discovery count.** For independent draws from a finite law, each
atom contributes one minus its avoidance probability after $n$ draws. Summing gives
the expected number of different labels seen. A label of mass zero never contributes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent uniform samples, p. 24; §6.1.2, finite laws and support, pp. 171–173. Vadhan
uses iid samples and discusses finite distribution support. This readout counts different
observed labels. -/
noncomputable def seen (p : I → ℝ) (n : ℕ) := ∑ i,(1-(1-p i)^n)

private theorem group {A : Type*} [Fintype A] (T : Finset ℝ) (nz : 0 ∉ T) (f : A → ℝ)
    (ok : ∀ i, f i ≠ 0 → f i ∈ T)
    (h : ℝ → ℝ) (zero : h 0 = 0) : (∑ i,h (f i))=∑ t ∈ T,(#{i | f i=t}:ℝ)*h t := by
  classical
  have atI i : (∑ t ∈ T,if f i=t then h t else 0)=h (f i) := by
    by_cases z : f i=0
    · simp [z,zero,nz]
    · simp [ok i z]
  rw [sum_congr rfl (fun i _ ↦ (atI i).symm),sum_comm]; apply sum_congr rfl; intro t _
  rw [← sum_filter]; simp

private theorem diff {A : Type*} [Fintype A] (f : A → ℝ) n :
    seen f (n+1)-seen f n=∑ i,f i*(1-f i)^n := by
  dsimp only [seen]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [pow_succ]; ring

/-- **A bounded initial discovery curve identifies the positive mass inventory.**
Suppose every nonzero mass in either of two finite laws belongs to a common set of at
most $m$ distinct nonzero levels. Their expected discovery counts at sample sizes zero
through $m$ coincide exactly when each nonzero level has the same multiplicity. In
particular $2k$ sample sizes beyond zero suffice when each profile has at most $k$
positive levels. The alphabet sizes and numbers of zero-mass labels may differ. The
algebraic statement for the supplied common set does not need normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent uniform samples, p. 24; §6.1.2, finite laws and support, pp. 171–173. Vadhan
discusses finite supports and independent sampling. Identification of the atom-mass inventory
from the truncated discovery curve is proved here. -/
theorem identify (p : I → ℝ) (q : J → ℝ) (T : Finset ℝ) (nz : 0 ∉ T)
    (pt : ∀ i, p i ≠ 0 → p i ∈ T) (qt : ∀ j, q j ≠ 0 → q j ∈ T) :
    (∀ n≤T.card,seen p n=seen q n) ↔ ∀ t : ℝ,t≠0 → #{i | p i=t}=#{j | q j=t} := by
  classical
  let countP := fun t ↦ (#{i | p i=t}:ℝ); let countQ := fun t ↦ (#{j | q j=t}:ℝ)
  constructor
  · intro same
    let c := fun t : T ↦ (countP t-countQ t)*t.val
    let f := fun t : T ↦ 1-t.val
    let e := Fintype.equivFin T
    have moments (k : Fin (Fintype.card T)) :
        (∑ j : Fin (Fintype.card T),c (e.symm j)*(f (e.symm j))^k.val)=0 := by
      rw [Equiv.sum_comp e.symm (fun t ↦ c t*(f t)^k.val)]
      have hk : k.val<T.card := by simpa using k.isLt
      have eq : (∑ i,p i*(1-p i)^k.val)=∑ j,q j*(1-q j)^k.val := by
        rw [← diff p k.val,← diff q k.val,same _ (by omega),same _ hk.le]
      rw [group T nz p pt (fun t ↦ t*(1-t)^k.val) (by simp),
        group T nz q qt (fun t ↦ t*(1-t)^k.val) (by simp)] at eq
      rw [← sub_eq_zero] at eq; rw [← sum_sub_distrib] at eq
      rw [← Finset.sum_attach] at eq
      simpa only [c,f,countP,countQ,sub_mul,mul_assoc,Finset.attach_eq_univ] using eq
    have inj : Function.Injective (fun j ↦ f (e.symm j)) := by
      intro j k eq; apply e.symm.injective; apply Subtype.ext; dsimp [f] at eq; linarith
    have vanished := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj moments
    intro t hn; by_cases present : t ∈ T
    · let u : T := ⟨t,present⟩; have z := congrFun vanished (e u)
      change c (e.symm (e u))=0 at z; rw [e.symm_apply_apply] at z
      have equal := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hn)
      change (#{i | p i=t}:ℝ)=(#{j | q j=t}:ℝ) at equal
      exact_mod_cast equal
    · have lp (i : I) : p i≠t := by rintro eq; exact present (eq ▸ pt i (eq ▸ hn))
      have lq (j : J) : q j≠t := by rintro eq; exact present (eq ▸ qt j (eq ▸ hn))
      simp [lp,lq]
  · intro same n _; dsimp only [seen]
    rw [group T nz p pt (fun t ↦ 1-(1-t)^n) (by simp),group T nz q qt (fun t ↦ 1-(1-t)^n) (by simp)]
    apply sum_congr rfl; intro t ht; rw [same t (fun e ↦ nz (e ▸ ht))]

end MathlibExt.Probability.DiscoveryCurveMassInventory
