/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.PresburgerLanguage
public import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Quantifier elimination over the natural numbers

Split the quantified variable into residue classes modulo a common period. On each
class the congruences are constant, and the remaining atoms are thresholds in the
quotient. The least witness is zero or is the first point past one of these thresholds.
An equation for such a point permits substitution by cross multiplication; a congruence
and a lower bound ensure that the equation really has a natural-number solution.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerQEWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.PresburgerWanted

/-- The standard structure on `ℕ` for the Presburger language. -/
instance presburgerNat : PresburgerLanguage.Structure ℕ where
  funMap f xs := match f with
    | .zero => 0
    | .succ => xs 0 + 1
    | .add => xs 0 + xs 1
  RelMap R xs := match R with
    | .lt => xs 0 < xs 1

/-- Quantifier-free Presburger normal forms with `n` bound variables: Boolean
combinations of equalities, inequalities, and congruence atoms `t ≡ r (mod m + 1)`
over Presburger terms. -/
inductive PresburgerQF (n : ℕ) where
  /-- Falsity. -/
  | falsum : PresburgerQF n
  /-- Equality of two Presburger terms. -/
  | eq : PresburgerLanguage.Term (Empty ⊕ Fin n) →
      PresburgerLanguage.Term (Empty ⊕ Fin n) → PresburgerQF n
  /-- Less-than of two Presburger terms. -/
  | lt : PresburgerLanguage.Term (Empty ⊕ Fin n) →
      PresburgerLanguage.Term (Empty ⊕ Fin n) → PresburgerQF n
  /-- Congruence atom `t ≡ r (mod m + 1)`. -/
  | cong : (m r : ℕ) → PresburgerLanguage.Term (Empty ⊕ Fin n) → PresburgerQF n
  /-- Implication. -/
  | imp : PresburgerQF n → PresburgerQF n → PresburgerQF n

/-- Satisfaction of a quantifier-free Presburger normal form in the standard model `ℕ`. -/
def PresburgerQF.Holds {n : ℕ} (v : Empty → ℕ) (xs : Fin n → ℕ) : PresburgerQF n → Prop
  | .falsum => False
  | .eq s t => s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs)
  | .lt s t => @Structure.RelMap PresburgerLanguage ℕ _ _ PresburgerRelations.lt
      ![s.realize (Sum.elim v xs), t.realize (Sum.elim v xs)]
  | .cong m r t => t.realize (Sum.elim v xs) % (m + 1) = r % (m + 1)
  | .imp ψ χ => ψ.Holds v xs → χ.Holds v xs

private abbrev Tm (n : ℕ) := PresburgerLanguage.Term (Empty ⊕ Fin n)
private abbrev Env (n : ℕ) := Fin n → ℕ
private abbrev val {n : ℕ} (t : Tm n) (xs : Env n) := t.realize (Sum.elim Empty.elim xs)
private abbrev Sat {n : ℕ} (p : PresburgerQF n) (xs : Env n) := p.Holds Empty.elim xs

private def zeroT {n : ℕ} : Tm n := .func .zero Fin.elim0
private def succT {n : ℕ} (s : Tm n) : Tm n := .func .succ ![s]
private def addT {n : ℕ} (s t : Tm n) : Tm n := .func .add ![s, t]
private def numT {n : ℕ} : ℕ → Tm n
  | 0 => zeroT
  | k + 1 => succT (numT k)
private def scaleT {n : ℕ} (s : Tm n) : ℕ → Tm n
  | 0 => zeroT
  | k + 1 => addT (scaleT s k) s

private theorem val_zero {n : ℕ} (xs : Env n) : val zeroT xs = 0 := rfl
private theorem val_succ {n : ℕ} (s : Tm n) (xs : Env n) : val (succT s) xs = val s xs + 1 := rfl
private theorem val_add {n : ℕ} (s t : Tm n) (xs : Env n) :
    val (addT s t) xs = val s xs + val t xs := rfl
private theorem val_num {n : ℕ} (xs : Env n) (k : ℕ) : val (numT k) xs = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

private theorem val_scale {n : ℕ} (s : Tm n) (xs : Env n) (k : ℕ) :
    val (scaleT s k) xs = k * val s xs := by
  induction k with
  | zero => simp [scaleT, val_zero]
  | succ k ih => rw [scaleT, val_add, ih, Nat.succ_mul]

-- A term is affine in the last variable; its intercept is still a term.
private theorem splitTerm {n : ℕ} (t : Tm (n + 1)) :
    ∃ (c : ℕ) (s : Tm n), ∀ xs x, val t (Fin.snoc xs x) = c * x + val s xs := by
  induction t with
  | var i =>
    cases i with
    | inl e => exact e.elim
    | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine ⟨1, zeroT, fun xs x => ?_⟩
        change (Fin.snoc xs x : Env (n + 1)) (Fin.last n) = 1 * x + 0
        simp
      · refine ⟨0, .var (.inr j), fun xs x => ?_⟩
        change (Fin.snoc xs x : Env (n + 1)) j.castSucc = 0 * x + xs j
        simp
  | func f ts ih =>
    cases f with
    | zero =>
      refine ⟨0, zeroT, fun xs x => ?_⟩
      change 0 = 0 * x + 0
      simp
    | succ =>
      obtain ⟨a, s, hs⟩ := ih 0
      refine ⟨a, succT s, fun xs x => ?_⟩
      change val (ts 0) (Fin.snoc xs x) + 1 = a * x + (val s xs + 1)
      rw [hs, Nat.add_assoc]
    | add =>
      obtain ⟨a, s, hs⟩ := ih 0
      obtain ⟨b, t, ht⟩ := ih 1
      refine ⟨a + b, addT s t, fun xs x => ?_⟩
      change val (ts 0) (Fin.snoc xs x) + val (ts 1) (Fin.snoc xs x) = _
      rw [hs, ht, val_add, Nat.add_mul]
      omega

private def Rep {n : ℕ} (P : Env n → Prop) : Prop := ∃ p, ∀ xs, Sat p xs ↔ P xs

private theorem repCongr {n : ℕ} {P Q : Env n → Prop} (h : Rep P) (e : ∀ xs, P xs ↔ Q xs) :
    Rep Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun xs => (hp xs).trans (e xs)⟩

private theorem repFalse {n : ℕ} : Rep (fun _ : Env n => False) := ⟨.falsum, fun _ => Iff.rfl⟩

private theorem repImp {n : ℕ} {P Q : Env n → Prop} (h : Rep P) (g : Rep Q) :
    Rep fun xs => P xs → Q xs := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨.imp p q, fun xs => imp_congr (hp xs) (hq xs)⟩

private theorem repNot {n : ℕ} {P : Env n → Prop} (h : Rep P) : Rep fun xs => ¬P xs :=
  repImp h repFalse

private theorem repOr {n : ℕ} {P Q : Env n → Prop} (h : Rep P) (g : Rep Q) :
    Rep fun xs => P xs ∨ Q xs :=
  repCongr (repImp (repNot h) g) fun _ => by tauto

private theorem repAnd {n : ℕ} {P Q : Env n → Prop} (h : Rep P) (g : Rep Q) :
    Rep fun xs => P xs ∧ Q xs :=
  repCongr (repNot (repImp h (repNot g))) fun _ => by tauto

private theorem repFin {n m : ℕ} (P : Fin m → Env n → Prop) (h : ∀ i, Rep (P i)) :
    Rep fun xs => ∃ i, P i xs := by
  induction m with
  | zero => exact repCongr repFalse fun xs => ⟨False.elim, fun ⟨i, _⟩ => i.elim0⟩
  | succ m ih =>
    exact repCongr (repOr (h 0) (ih (fun i => P i.succ) (fun i => h i.succ)))
      fun xs => (show (∃ i, P i xs) ↔ _ from Fin.exists_fin_succ).symm

private def leQ {n : ℕ} (s t : Tm n) : PresburgerQF n := .lt s (succT t)
private theorem sat_leQ {n : ℕ} (s t : Tm n) (xs : Env n) :
    Sat (leQ s t) xs ↔ val s xs ≤ val t xs := Nat.lt_succ_iff

-- A residue on each side is compared with the same constant, as required by `cong`.
private theorem repSameMod {n : ℕ} (m : ℕ) (s t : Tm n) :
    Rep fun xs => val s xs % (m + 1) = val t xs % (m + 1) := by
  let P (i : Fin (m + 1)) (xs : Env n) := Sat (.cong m i s) xs ∧ Sat (.cong m i t) xs
  refine repCongr (repFin P (fun i => repAnd ⟨.cong m i s, fun _ => Iff.rfl⟩
    ⟨.cong m i t, fun _ => Iff.rfl⟩)) ?_
  intro xs
  constructor
  · rintro ⟨i, h, g⟩
    exact h.trans g.symm
  · intro h
    let i : Fin (m + 1) := ⟨_, Nat.mod_lt (val s xs) (Nat.succ_pos m)⟩
    exact ⟨i, (Nat.mod_eq_of_lt i.isLt).symm, h.symm.trans (Nat.mod_eq_of_lt i.isLt).symm⟩

-- On a residue class, every comparison reduces to a threshold in the quotient `k`.
private inductive Slice (n : ℕ) where
  | param (p : PresburgerQF n)
  | cut (c : ℕ) (s t : Tm n)
  | imp (p q : Slice n)

private def Slice.eval {n : ℕ} (xs : Env n) (k : ℕ) : Slice n → Prop
  | .param p => Sat p xs
  | .cut c s t => val t xs ≤ c * k + val s xs
  | .imp p q => p.eval xs k → q.eval xs k

private def Slice.boundary {n : ℕ} (xs : Env n) (k : ℕ) : Slice n → Prop
  | .param _ => False
  | .cut c s t => ∃ i : Fin c, c * k + val s xs = val t xs + i
  | .imp p q => p.boundary xs k ∨ q.boundary xs k

private theorem stable {n : ℕ} (p : Slice n) (xs : Env n) (k : ℕ)
    (h : ¬p.boundary xs (k + 1)) : p.eval xs (k + 1) ↔ p.eval xs k := by
  induction p with
  | param => exact Iff.rfl
  | cut c s t =>
    change (val t xs ≤ c * (k + 1) + val s xs) ↔ val t xs ≤ c * k + val s xs
    rw [Nat.mul_succ]
    constructor
    · intro h₁
      by_contra h₀
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h₁
      exact h ⟨⟨i, by omega⟩, by rwa [Nat.mul_succ]⟩
    · omega
  | imp p q hp hq =>
    exact imp_congr (hp (fun b => h (Or.inl b))) (hq (fun b => h (Or.inr b)))

-- Substitute the equation `(d+1) * k + s = t` without forming a difference of terms.
private def substAt {n : ℕ} (d : ℕ) (s t : Tm n) : Slice n → PresburgerQF n
  | .param p => p
  | .cut c a b => leQ (addT (scaleT b (d + 1)) (scaleT s c))
      (addT (scaleT t c) (scaleT a (d + 1)))
  | .imp p q => .imp (substAt d s t p) (substAt d s t q)

private theorem substAt_spec {n : ℕ} (d : ℕ) (s t : Tm n) (p : Slice n) (xs : Env n) (k : ℕ)
    (he : (d + 1) * k + val s xs = val t xs) : Sat (substAt d s t p) xs ↔ p.eval xs k := by
  induction p with
  | param => exact Iff.rfl
  | imp p q hp hq => exact imp_congr hp hq
  | cut c a b =>
    rw [substAt, sat_leQ, val_add, val_add, val_scale, val_scale, val_scale, val_scale]
    change _ ↔ val b xs ≤ c * k + val a xs
    have e : c * val t xs + (d + 1) * val a xs = (d + 1) * (c * k + val a xs) + c * val s xs := by
      rw [← he]
      ring
    rw [e, Nat.add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ (Nat.succ_pos d)

private theorem affineRoot (d s t : ℕ) :
    (∃ k, (d + 1) * k + s = t) ↔ s ≤ t ∧ s % (d + 1) = t % (d + 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.le_add_left _ _, by simp [Nat.add_comm, Nat.mul_comm]⟩
  · rintro ⟨h, hm⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right h : s / (d + 1) ≤ t / (d + 1))
    refine ⟨k, ?_⟩
    have hs := Nat.mod_add_div s (d + 1)
    have ht := Nat.mod_add_div t (d + 1)
    rw [hk, Nat.mul_add, ← hm] at ht
    omega

private theorem repRoot {n : ℕ} (p : Slice n) (d : ℕ) (s t : Tm n) :
    Rep fun xs => ∃ k, (d + 1) * k + val s xs = val t xs ∧ p.eval xs k := by
  refine repCongr (repAnd (repAnd ⟨leQ s t, sat_leQ s t⟩ (repSameMod d s t))
    ⟨substAt d s t p, fun _ => Iff.rfl⟩) ?_
  intro xs
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨k, he⟩ := (affineRoot d _ _).2 g
    exact ⟨k, he, (substAt_spec d s t p xs k he).1 h⟩
  · rintro ⟨k, he, h⟩
    exact ⟨(affineRoot d _ _).1 ⟨k, he⟩, (substAt_spec d s t p xs k he).2 h⟩

private theorem repBoundary {n : ℕ} (p b : Slice n) :
    Rep fun xs => ∃ k, b.boundary xs k ∧ p.eval xs k := by
  induction b with
  | param => exact repCongr repFalse fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  | cut c s t =>
    cases c with
    | zero => exact repCongr repFalse fun _ => ⟨False.elim, fun ⟨_, ⟨i, _⟩, _⟩ => i.elim0⟩
    | succ d =>
      refine repCongr (repFin _ (fun i : Fin (d + 1) => repRoot p d s (addT t (numT i)))) ?_
      intro xs
      simp only [val_add, val_num, Slice.boundary]
      constructor
      · rintro ⟨i, k, he, h⟩
        exact ⟨k, ⟨i, he⟩, h⟩
      · rintro ⟨k, ⟨i, he⟩, h⟩
        exact ⟨i, k, he, h⟩
  | imp a b ha hb =>
    refine repCongr (repOr ha hb) fun xs => ?_
    simp only [Slice.boundary]
    grind

private theorem projectSlice {n : ℕ} (p : Slice n) : Rep fun xs => ∃ k, p.eval xs k := by
  classical
  refine repCongr (repOr (repRoot p 0 zeroT zeroT) (repBoundary p p)) fun xs => ?_
  constructor
  · rintro (⟨k, _, h⟩ | ⟨k, _, h⟩) <;> exact ⟨k, h⟩
  · intro h
    have hw := Nat.find_spec h
    cases e : Nat.find h with
    | zero => exact Or.inl ⟨0, rfl, e ▸ hw⟩
    | succ k =>
      right
      refine ⟨k + 1, ?_, e ▸ hw⟩
      by_contra hn
      have hk := (stable p xs k hn).1 (e ▸ hw)
      exact Nat.find_min h (by omega : k < Nat.find h) hk

-- Comparison of two affine expressions, cancelling the smaller coefficient.
private theorem compareAffine {n : ℕ} (a b : ℕ) (s t : Tm n) :
    ∃ p : Slice n, ∀ xs k, p.eval xs k ↔ a * k + val s xs ≤ b * k + val t xs := by
  rcases le_total a b with hab | hba
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    refine ⟨.cut c t s, fun xs k => ?_⟩
    change _ ≤ _ ↔ _ ≤ _
    rw [Nat.add_mul]
    omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
    refine ⟨.imp (.cut c s (succT t)) (.param .falsum), fun xs k => ?_⟩
    change (¬val t xs + 1 ≤ c * k + val s xs) ↔ (b + c) * k + val s xs ≤ b * k + val t xs
    rw [not_le, Nat.lt_succ_iff, Nat.add_mul, Nat.add_assoc, Nat.add_le_add_iff_left]

private theorem splitRay {n : ℕ} (t : Tm (n + 1)) (D r : ℕ) :
    ∃ (a : ℕ) (s : Tm n), ∀ xs k, val t (Fin.snoc xs (D * k + r)) = a * k + val s xs := by
  obtain ⟨a, s, hs⟩ := splitTerm t
  refine ⟨a * D, addT (numT (a * r)) s, fun xs k => ?_⟩
  rw [hs, val_add, val_num, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem compareRay {n : ℕ} (s t : Tm (n + 1)) (D r : ℕ) :
    ∃ p : Slice n, ∀ xs k, p.eval xs k ↔ val s (Fin.snoc xs (D * k + r)) ≤
      val t (Fin.snoc xs (D * k + r)) := by
  obtain ⟨a, u, hu⟩ := splitRay s D r
  obtain ⟨b, w, hw⟩ := splitRay t D r
  obtain ⟨p, hp⟩ := compareAffine a b u w
  exact ⟨p, fun xs k => by rw [hu, hw, hp]⟩

private def period {n : ℕ} : PresburgerQF n → ℕ
  | .cong m _ _ => m + 1
  | .imp p q => period p * period q
  | _ => 1

private theorem period_pos {n : ℕ} (p : PresburgerQF n) : 0 < period p := by
  induction p with
  | imp _ _ hp hq => exact Nat.mul_pos hp hq
  | cong m => exact Nat.succ_pos m
  | falsum | eq | lt => exact Nat.zero_lt_one

private theorem onRay {n : ℕ} (p : PresburgerQF (n + 1)) (D r : ℕ) (hD : period p ∣ D) :
    ∃ b : Slice n, ∀ xs k, b.eval xs k ↔ Sat p (Fin.snoc xs (D * k + r)) := by
  induction p with
  | falsum => exact ⟨.param .falsum, fun _ _ => Iff.rfl⟩
  | eq s t =>
    obtain ⟨p, hp⟩ := compareRay s t D r
    obtain ⟨q, hq⟩ := compareRay t s D r
    refine ⟨.imp (.imp p (.imp q (.param .falsum))) (.param .falsum), fun xs k => ?_⟩
    change (¬(p.eval xs k → ¬q.eval xs k)) ↔
      val s (Fin.snoc xs (D * k + r)) = val t (Fin.snoc xs (D * k + r))
    simp only [hp, hq, not_imp, not_not]
    exact ⟨fun h => Nat.le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  | lt s t =>
    obtain ⟨p, hp⟩ := compareRay (succT s) t D r
    refine ⟨p, fun xs k => ?_⟩
    rw [hp, val_succ]
    exact Nat.succ_le_iff
  | cong m j t =>
    obtain ⟨a, s, hs⟩ := splitTerm t
    obtain ⟨u, hu⟩ := hD
    change D = (m + 1) * u at hu
    refine ⟨.param (.cong m j (addT (numT (a * r)) s)), fun xs k => ?_⟩
    change (val (addT (numT (a * r)) s) xs % (m + 1) = j % (m + 1)) ↔
      val t (Fin.snoc xs (D * k + r)) % (m + 1) = j % (m + 1)
    rw [val_add, val_num, hs, hu]
    rw [show a * ((m + 1) * u * k + r) + val s xs =
        a * r + val s xs + (a * u * k) * (m + 1) by ring, Nat.add_mul_mod_self_right]
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp ((show period p ∣ period p * period q from ⟨_, rfl⟩).trans hD)
    obtain ⟨b, hb⟩ := hq ((show period q ∣ period p * period q from ⟨_, Nat.mul_comm ..⟩).trans hD)
    exact ⟨.imp a b, fun xs k => imp_congr (ha xs k) (hb xs k)⟩

private theorem projectQF {n : ℕ} (p : PresburgerQF (n + 1)) :
    Rep fun xs => ∃ x, Sat p (Fin.snoc xs x) := by
  let D := period p
  have hr (r : Fin D) : Rep fun xs => ∃ k, Sat p (Fin.snoc xs (D * k + r)) := by
    obtain ⟨b, hb⟩ := onRay p D r (dvd_refl _)
    exact repCongr (projectSlice b) fun xs => exists_congr (hb xs)
  refine repCongr (repFin _ hr) fun xs => ?_
  constructor
  · rintro ⟨r, k, h⟩
    exact ⟨_, h⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x % D, Nat.mod_lt x (period_pos p)⟩, x / D, ?_⟩
    change Sat p (Fin.snoc xs (D * (x / D) + x % D))
    rwa [Nat.add_comm (D * (x / D)), Nat.mod_add_div]

/-- Quantifier elimination for Presburger arithmetic: every formula is equivalent, in
the standard model `ℕ`, to a quantifier-free normal form with the same bound
variables, where the normal form is a Boolean combination of equalities,
inequalities, and congruence atoms. The congruence atoms are essential: the
base-language quantifier-free fragment does not suffice even over `ℕ`, since e.g.
parity `∃y. x = y + y` is not equivalent in `ℕ` to any quantifier-free formula in the
language `{0, S, +, <}`. Together with completeness of the Presburger axioms, this
yields the usual provable equivalence, hence decidability of Presburger arithmetic
(see `PresburgerDecidabilityWanted.lean`).
Source: M. Presburger, "Über die Vollständigkeit eines gewissen Systems der Arithmetik
ganzer Zahlen in welchem die Addition die einzige Operation ist", in Comptes Rendus du
I Congrès des Mathématiciens des Pays Slaves, Warsaw, 1929, 92-101; see also H. Enderton,
A Mathematical Introduction to Logic, 2nd ed., Academic Press, 2001, §3.2, and G. Boolos,
J. Burgess, R. Jeffrey, Computability and Logic, 5th ed., Cambridge University Press,
2007, Chapter 28. -/
public theorem presburger_quantifier_elimination {n : ℕ}
    (φ : PresburgerLanguage.BoundedFormula Empty n) :
    ∃ ψ : PresburgerQF n,
      ∀ (v : Empty → ℕ) (xs : Fin n → ℕ),
        ψ.Holds v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact ⟨.falsum, fun _ _ => Iff.rfl⟩
  | equal s t => exact ⟨.eq s t, fun _ _ => Iff.rfl⟩
  | rel R ts =>
    cases R with
    | lt => exact ⟨.lt (ts 0) (ts 1), fun _ _ => Iff.rfl⟩
  | imp _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨.imp p q, fun v xs => imp_congr (hp v xs) (hq v xs)⟩
  | all φ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := projectQF (.imp p .falsum)
    refine ⟨.imp q .falsum, fun v xs => ?_⟩
    have hv : v = Empty.elim := funext fun e => e.elim
    subst v
    change (¬Sat q xs) ↔ ∀ x, φ.Realize Empty.elim (Fin.snoc xs x)
    rw [hq]
    change (¬∃ x, ¬Sat p (Fin.snoc xs x)) ↔ _
    simp only [not_exists, Classical.not_not, hp, Sat]

end Cslib.Logic.PresburgerQEWanted
