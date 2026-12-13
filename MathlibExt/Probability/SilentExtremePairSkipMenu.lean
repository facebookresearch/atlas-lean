/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Sparse extreme-pair calibration without singleton frequencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan discusses lookup at named addresses. The model here records two distinct
extreme successful positions and discards empty and singleton scans.
-/

@[expose] public section
namespace MathlibExt.Probability.SilentExtremePairSkipMenu

/-- **Reports for all adjacent endpoint pairs and selected one-site skips on a known path.**
The path runs through $a_0,b_0,\ldots,a_n,b_n$. With independent positive
activation odds, a distinct first-last pair has mass equal to its endpoint
odds product times one plus each interior odds, times the empty-set mass.
The latter and the instrument gain are absorbed in $g$. Menus $S,T$ select
skips through $b_i,a_{i+1}$ respectively. No singleton reports are supplied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates lookup at named positions. The endpoint-only reader and its
missing reports are additional restrictions. -/
def fits (n : ℕ) (S T : Finset ℕ) (a b : ℕ → ℝ) (g : ℝ) (A B : ℕ → ℝ) (G : ℝ) :=
  (∀ i≤n,G*A i*B i=g*a i*b i) ∧ (∀ i<n,G*B i*A (i+1)=g*b i*a (i+1)) ∧
    (∀ i∈S,G*A i*A (i+1)*(1+B i)=g*a i*a (i+1)*(1+b i)) ∧
    ∀ i∈T,G*B i*B (i+1)*(1+A (i+1))=g*b i*b (i+1)*(1+a (i+1))

private theorem gauges (n : ℕ) (S T : Finset ℕ) (bounds : ∀ i, i ∈ S ∨ i ∈ T → i < n)
    (a b A B : ℕ → ℝ) (g G : ℝ) (pos : ∀ i ≤ n, 0 < a i ∧ 0 < b i ∧ 0 < A i ∧ 0 < B i)
    (pG : 0 < G) (f : fits n S T a b g A B G) :
    ∃ s t : ℝ,0<s ∧ 0<t ∧ G*s*t=g ∧ (∀ i≤n,A i=s*a i ∧ B i=t*b i) ∧
      (∀ i∈S,s*(1+t*b i)=t*(1+b i)) ∧ ∀ i∈T,t*(1+s*a (i+1))=s*(1+a (i+1)) := by
  let s := A 0/a 0; let t := B 0/b 0; have p := pos 0 (Nat.zero_le _)
  have ps : 0<s := div_pos p.2.2.1 p.1; have pt : 0<t := div_pos p.2.2.2 p.2.1
  have l : s*a 0=A 0 := div_mul_cancel₀ _ p.1.ne'; have r : t*b 0=B 0 := div_mul_cancel₀ _ p.2.1.ne'
  have den : G*s*t=g := by
    apply mul_right_cancel₀ (mul_pos p.1 p.2.1).ne'
    linear_combination (f.1 0 (Nat.zero_le _)) +G*B 0*l+G*s*a 0*r
  have sides i (hi : i≤n) : A i=s*a i ∧ B i=t*b i := by
    induction i with
    | zero => exact ⟨l.symm,r.symm⟩
    | succ i ih =>
      obtain ⟨_,b0⟩ := ih (by omega); have d := f.2.1 i (by omega); rw [b0,←den] at d
      have u : A (i+1)=s*a (i+1) := by
        apply mul_left_cancel₀ (mul_pos (mul_pos pG pt) (pos i (by omega)).2.1).ne'
        linear_combination d
      have e := f.1 (i+1) hi; rw [u,←den] at e
      refine ⟨u,?_⟩; apply mul_left_cancel₀ (mul_pos (mul_pos pG ps) (pos _ hi).1).ne'
      linear_combination e
  refine ⟨s,t,ps,pt,den,sides,?_,?_⟩
  · intro i hi; have h := bounds i (Or.inl hi); have eq := f.2.2.1 i hi
    rw [(sides i (by omega)).1,(sides (i+1) (by omega)).1,(sides i (by omega)).2,←den] at eq
    apply mul_left_cancel₀ (mul_pos (mul_pos (mul_pos pG ps) (pos i (by omega)).1) (pos (i+1)
        (by omega)).1).ne'
    linear_combination eq
  · intro i hi; have h := bounds i (Or.inr hi); have eq := f.2.2.2 i hi
    rw [(sides i (by omega)).2,(sides (i+1) (by omega)).2,(sides (i+1) (by omega)).1,←den] at eq
    apply mul_left_cancel₀ (mul_pos (mul_pos (mul_pos pG pt) (pos i (by omega)).2.1) (pos (i+1)
        (by omega)).2.1).ne'
    linear_combination eq

private theorem one (s t x y : ℝ) (ps : 0 < s) (pt : 0 < t) (px : 0 < x) (py : 0 < y)
    (e : s * (1 + t * x) = t * (1 + x)) (f : t * (1 + s * y) = s * (1 + y)) : s = 1 ∧ t = 1 := by
  have u : s-t=t*x*(1-s) := by linear_combination e
  have v : t-s=s*y*(1-t) := by linear_combination f
  rcases lt_trichotomy s t with l|l|l
  · have h : 1-s<0 := neg_of_mul_neg_right (u ▸ sub_neg.mpr l) (mul_pos pt px).le
    have k : 0<1-t := pos_of_mul_pos_right (v ▸ sub_pos.mpr l) (mul_pos ps py).le; linarith
  · subst t; have zero : s*x*(1-s)=0 := by linarith only [u]
    have h := (mul_eq_zero.mp zero).resolve_left (mul_pos ps px).ne'
    exact ⟨by linarith,by linarith⟩
  · have h : 0<1-s := pos_of_mul_pos_right (u ▸ sub_pos.mpr l) (mul_pos pt px).le
    have k : 1-t<0 := neg_of_mul_neg_right (v ▸ sub_neg.mpr l) (mul_pos ps py).le; linarith

private theorem vary (s t x y : ℝ) (pt : 0 < t) (ne : x ≠ y) (e : s * (1 + t * x) = t * (1 + x))
    (f : s * (1 + t * y) = t * (1 + y)) : s = 1 ∧ t = 1 := by
  have z : t*(x-y)*(s-1)=0 := by linear_combination e-f
  have h := (mul_eq_zero.mp z).resolve_left (mul_ne_zero pt.ne' (sub_ne_zero.mpr ne))
  have eq := sub_eq_zero.mp h; subst s; exact ⟨rfl,by linarith only [e]⟩

/-- **Two skip parities, or unequal middle odds on one, eliminate both scale ambiguities.**
Require strictly positive odds throughout the finite path and a positive
common measurement scale. A rival is compared only through the last path
site. All positive rivals agreeing on the specified measurements have the
same scale and all the same odds if and only if the menu uses both middle
parities or samples two different middle odds within one parity. The empty
menu, the one-pair path and a constant tested parity are included. There
are no bounds on the common positive measurement scale.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan supplies the lookup setting. The criterion uses only adjacent and selected
one-skip pairs; it does not reconstruct an unknown order. -/
theorem calibrated (n : ℕ) (S T : Finset ℕ) (bounds : ∀ i, i ∈ S ∨ i ∈ T → i < n)
    (a b : ℕ → ℝ) (g : ℝ) (pos : ∀ i ≤ n, 0 < a i ∧ 0 < b i) (pg : 0 < g) :
    (∀ A B G,0<G → (∀ i≤n,0<A i ∧ 0<B i) → fits n S T a b g A B G →
      G=g ∧ ∀ i≤n,A i=a i ∧ B i=b i) ↔
      (S.Nonempty ∧ T.Nonempty) ∨ (∃ i∈S,∃ j∈S,b i≠b j) ∨ ∃ i∈T,∃ j∈T,a (i+1)≠a (j+1) := by
  classical
  constructor
  · intro rigid; by_contra! bad
    have realize (s t : ℝ) (ps : 0<s) (pt : 0<t) (es : ∀ i∈S,s*(1+t*b i)=t*(1+b i))
        (et : ∀ i∈T,t*(1+s*a (i+1))=s*(1+a (i+1))) : s=1 ∧ t=1 := by
      let G := g/(s*t); have den : G*(s*t)=g := div_mul_cancel₀ _ (mul_pos ps pt).ne'
      have fit : fits n S T a b g (fun i ↦ s*a i) (fun i ↦ t*b i) G := by
        refine ⟨?_,?_,?_,?_⟩ <;> intro i hi <;> rw [←den]
        · ring
        · ring
        · linear_combination G*s*a i*a (i+1)*es i hi
        · linear_combination G*t*b i*b (i+1)*et i hi
      have e := (rigid _ _ G (div_pos pg (mul_pos ps pt)) (fun i hi ↦ ⟨mul_pos ps (pos i
          hi).1,mul_pos pt (pos i hi).2⟩) fit).2 0 (by omega)
      constructor
      · apply mul_right_cancel₀ (pos 0 (by omega)).1.ne'; simpa using e.1
      · apply mul_right_cancel₀ (pos 0 (by omega)).2.ne'; simpa using e.2
    by_cases ss : S.Nonempty
    · obtain ⟨j,hj⟩ := ss; have pe := (pos j (by have := bounds j (Or.inl hj); omega)).2
      let d := 2+b j; have pd : 0<d := by dsimp [d]; linarith
      have h := realize (1/2) (1/d) (by norm_num) (one_div_pos.mpr pd) (by
        intro i hi; rw [bad.2.1 i hi j hj]; dsimp [d]; field_simp; ring) (by
        intro i hi; have emp := bad.1 ⟨j,hj⟩; simp [emp] at hi)
      norm_num at h
    · have constant : ∃ v : ℝ,0≤v ∧ ∀ i∈T,a (i+1)=v := by
        by_cases tt : T.Nonempty
        · obtain ⟨j,hj⟩ := tt
          exact ⟨_,(pos _ (bounds j (Or.inr hj))).1.le,fun i hi ↦ bad.2.2 i hi j hj⟩
        · exact ⟨0,le_rfl,fun i hi ↦ (tt ⟨i,hi⟩).elim⟩
      obtain ⟨v,pv,eq⟩ := constant; have pd : 0<2+v := by linarith
      have h := realize (1/(2+v)) (1/2) (one_div_pos.mpr pd) (by norm_num)
        (fun i hi ↦ (ss ⟨i,hi⟩).elim) (by intro i hi; rw [eq i hi]; field_simp; ring)
      norm_num at h
  · intro good A B G pG pos' fit
    obtain ⟨s,t,ps,pt,den,sides,eb,ea⟩ := gauges n S T bounds a b A B g G (fun i hi ↦ ⟨(pos i
        hi).1,(pos i hi).2,pos' i hi⟩) pG fit
    have unit : s=1 ∧ t=1 := by
      rcases good with ⟨⟨i,hi⟩,⟨j,hj⟩⟩|⟨i,hi,j,hj,ne⟩|⟨i,hi,j,hj,ne⟩
      · have room := bounds i (Or.inl hi)
        exact one _ _ _ _ ps pt (pos i room.le).2 (pos _ (bounds j (Or.inr hj))).1
          (eb i hi) (ea j hj)
      · exact vary _ _ _ _ pt ne (eb i hi) (eb j hj)
      · exact (vary _ _ _ _ ps ne (ea i hi) (ea j hj)).symm
    obtain ⟨rfl,rfl⟩ := unit; exact ⟨by simpa using den,fun i hi ↦ by simpa using sides i hi⟩

end MathlibExt.Probability.SilentExtremePairSkipMenu
