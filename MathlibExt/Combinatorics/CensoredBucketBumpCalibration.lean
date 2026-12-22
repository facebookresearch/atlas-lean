/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Repeated directory increments with censored loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses addresses in a static directory. The repeated
load-increment experiment and its saturation ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CensoredBucketBumpCalibration

/-- **One-round difference in marked bucket masses on the visible load axis.** A
marked bucket independently gains $h$ residents with probability $p$, otherwise its
load is unchanged. Each starting level has mass $x_i$. Values at or beyond the counter
cutoff are invisible and cannot flow back into the visible bins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions in static buckets. The upward
increment operator for marked loads is defined here. -/
noncomputable def delta (h : ℕ) (p : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  p*((if h ≤ i then x (i-h) else 0)-x i)

/-- **Two independent bump rounds have an exact overflow equivalence.** Read all load
bins below $C$ at baseline and after one and two rounds. A fixed binwise background is
absorbed in the baseline. Assume the reference has a first nonzero marked mass at a
visible level $m$, both increments are positive, and both activation probabilities
are positive. All visible marked masses, baselines and probabilities are identifiable.
Distinct steps fit exactly when neither moves the lowest marked level back into view.
No assumption is made on unobserved masses or on the competing lowest active bin.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes address tables. The censored histogram
inverse and its precise loss of step resolution are proved here. -/
theorem identify (C m h H : ℕ) (p P : ℝ) (x y b B : ℕ → ℝ) (mh : m < C) (first : x m ≠ 0)
    (zero : ∀ i < m, x i = 0) (ph : 0 < h) (pH : 0 < H) (rate : 0 < p) (alt : 0 < P) :
    let d := delta h p x; let D := delta H P y
    let read := fun (h : ℕ) (p : ℝ) (b d : ℕ → ℝ) i ↦
      (b i,b i+d i,b i+2*d i+delta h p d i)
    (∀ i<C,read h p b d i=read H P B D i) ↔
      p=P ∧ (h=H ∨ (C≤m+h ∧ C≤m+H)) ∧ ∀ i<C,b i=B i ∧ x i=y i := by
  intro d D read
  let shift := fun (s : ℕ) (v : ℕ → ℝ) (i : ℕ) ↦ if s ≤ i then v (i-s) else 0
  have early (v : ℕ → ℝ) (s : ℕ) (ps : 0<s) (z : ∀ i<m,v i=0) i (hi : i≤m) : shift s v i=0 := by
    dsimp [shift]; split <;> first | apply z; omega | rfl
  have dz i (hi : i<m) : d i=0 := by
    change p*(shift h x i-x i)=0; rw [early x h ph zero i hi.le,zero i hi]; ring
  have dm : d m≠0 := by
    change p*(shift h x m-x m)≠0; rw [early x h ph zero m le_rfl,zero_sub]
    exact mul_ne_zero rate.ne' (neg_ne_zero.mpr first)
  have tail (s : ℕ) (v : ℕ → ℝ) (z : ∀ i<m,v i=0) (out : C≤m+s) i (hi : i<C) : shift s v i=0 := by
    dsimp [shift]; split <;> first | apply z; omega | rfl
  constructor
  · intro obs
    have vals i (hi : i<C) : b i=B i ∧ d i=D i ∧ delta h p d i=delta H P D i := by
      have k := obs i hi; simp only [read,Prod.mk.injEq] at k
      obtain ⟨z,v,w⟩ := k; exact ⟨z,by linarith,by linarith⟩
    have Dz i (hi : i<m) : D i=0 := ((vals i (by omega)).2.1.symm.trans (dz i hi))
    have pEq : p=P := by
      have z := (vals m mh).2.2; change p*(shift h d m-d m)=P*(shift H D m-D m) at z
      rw [early d h ph dz m le_rfl,early D H pH Dz m le_rfl,← (vals m mh).2.1] at z
      exact mul_right_cancel₀ (by simpa using dm : 0-d m≠0) z
    subst P
    have seen i (hi : i<C) : shift h d i=shift H D i := by
      have z := mul_left_cancel₀ rate.ne'
        (show p*(shift h d i-d i)=p*(shift H D i-D i) from (vals i hi).2.2)
      rw [← (vals i hi).2.1] at z; exact sub_left_inj.mp z
    have limits : h=H ∨ C≤m+h ∧ C≤m+H := by
      rcases lt_trichotomy h H with l|l|l
      · right; by_contra! bad; have vis : m+h<C := by omega
        have z := seen (m+h) vis; dsimp [shift] at z; split_ifs at z <;> simp_all; grind
      · exact .inl l
      · right; by_contra! bad; have vis : m+H<C := by omega
        have z := seen (m+H) vis; dsimp [shift] at z; split_ifs at z <;> simp_all; grind
    refine ⟨rfl,limits,?_⟩
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; refine ⟨(vals i hi).1,?_⟩
      have recEq := (mul_left_cancel₀ rate.ne'
        (show p*(shift h x i-x i)=p*(shift H y i-y i) from (vals i hi).2.1))
      suffices sh : shift h x i=shift H y i by linarith only [recEq,sh]
      by_cases e : h=H
      · subst H; dsimp [shift]; split <;> first | exact (ih _ (by omega) (by omega)).2 | rfl
      · obtain ⟨l,r⟩ := limits.resolve_left e; rw [tail h x zero l i hi]
        dsimp [shift]; split
        · have j : i-H<m := by omega
          rw [← (ih (i-H) (by omega) (by omega)).2,zero _ j]
        · rfl
  · rintro ⟨rfl,gauge,known⟩ i hi
    have sh (v V : ℕ → ℝ) (z : ∀ i<m,v i=0) (eq : ∀ i<C,v i=V i) j (hj : j<C) :
        shift h v j=shift H V j := by
      rcases gauge with e|⟨l,r⟩
      · subst H; dsimp [shift]; split <;> first | exact eq _ (by omega) | rfl
      · rw [tail h v z l j hj,tail H V (fun i hi ↦ (eq i (by omega)).symm.trans (z i hi)) r j hj]
    have dEq j (hj : j<C) : d j=D j := by
      change p*(shift h x j-x j)=p*(shift H y j-y j)
      rw [sh x y zero (fun k hk ↦ (known k hk).2) j hj,(known j hj).2]
    have e := sh d D dz dEq i hi; change shift h d i=shift H D i at e
    have final : delta h p d i=delta H p D i := by
      change p*(shift h d i-d i)=p*(shift H D i-D i); rw [e,dEq i hi]
    dsimp only [read]; rw [(known i hi).1,dEq i hi,final]

end MathlibExt.Combinatorics.CensoredBucketBumpCalibration
