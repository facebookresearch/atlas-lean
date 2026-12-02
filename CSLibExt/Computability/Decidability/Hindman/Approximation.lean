/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- The coloring theorem uses this private implementation through `import all`.
set_option linter.privateModule false

/-!
# Effective approximations for Liao's Hindman coloring

Private proof machinery for arXiv:2206.06859v6, Sections 2-3: binary endpoints,
request coloring, program approximations, and least-unused priority assignment.
This proof machinery is promoted from this repository's FormalizedPapers module
`FormalizedPapers.Computability.Liao2023.Hindman.Approximation`.
-/

namespace Cslib.Decidability

open Filter

private def Pi03 (A : Set ℕ) : Prop :=
  ∃ P : ℕ × ℕ × ℕ × ℕ → Bool, Computable P ∧
    ∀ x, x ∈ A ↔ ∀ y, ∃ u, ∀ v, P (x, y, u, v) = true

namespace HindmanColoring

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.fst Primrec.snd
attribute [local fun_prop] Primrec.comp Primrec.pair Primrec.succ

private theorem pr_pow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) := by
  apply Primrec₂.unpaired'.mp
  exact Nat.Primrec.pow

private theorem pr_add : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add
private theorem pr_sub : Primrec (fun p : ℕ × ℕ => p.1 - p.2) := Primrec.nat_sub
private theorem pr_mod : Primrec (fun p : ℕ × ℕ => p.1 % p.2) := Primrec.nat_mod
private theorem pr_max : Primrec (fun p : ℕ × ℕ => max p.1 p.2) := Primrec.nat_max

attribute [local fun_prop] pr_pow pr_add pr_sub pr_mod pr_max

@[local fun_prop] private theorem pr_lt : Primrec (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  Primrec.nat_lt.decide

@[local fun_prop] private theorem pr_le : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
  Primrec.nat_le.decide

@[local fun_prop] private theorem pr_eq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (fun p : α × α => decide (p.1 = p.2)) := Primrec.eq.decide

@[local fun_prop] private theorem pr_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Primrec (fun a => decide (p a))) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if p a then f a else g a) :=
  Primrec.ite hp.primrecPred hf hg

private def hi (x : ℕ) : ℕ := Nat.log 2 x

private def lo (x : ℕ) : ℕ :=
  if x = 0 then 0 else Nat.findGreatest (fun k => x % 2 ^ k = 0) x

private theorem pow_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by omega)

private theorem hi_lower {x : ℕ} (hx : 0 < x) : 2 ^ hi x ≤ x :=
  Nat.pow_log_le_self 2 (by omega)

private theorem hi_upper (x : ℕ) : x < 2 ^ (hi x + 1) :=
  Nat.lt_pow_succ_log_self (by omega) x

private theorem hi_eq {x n : ℕ} (hl : 2 ^ n ≤ x) (hu : x < 2 ^ (n + 1)) : hi x = n :=
  Nat.log_eq_of_pow_le_of_lt_pow hl hu

@[local fun_prop] private theorem pr_hi : Primrec hi := by
  have h : Primrec (fun x : ℕ => Nat.findGreatest (fun k => 2 ^ k ≤ x) x) :=
    Primrec.nat_findGreatest Primrec.id
      (Primrec.nat_le.comp (pr_pow.comp ((Primrec.const 2).pair Primrec.snd)) Primrec.fst)
  refine h.of_eq fun x => ?_
  by_cases hx : x = 0
  · simp [hx, hi]
  · apply le_antisymm
    · exact Nat.le_log_of_pow_le (by omega)
        (Nat.findGreatest_spec (P := fun k => 2 ^ k ≤ x) (m := 0)
          (Nat.zero_le _) (by simp only [pow_zero]; omega))
    · exact Nat.le_findGreatest (Nat.log_le_self _ _) (hi_lower (by omega))

@[local fun_prop] private theorem pr_lo : Primrec lo := by
  unfold lo
  apply pr_ite
  · exact pr_eq.comp (Primrec.id.pair (Primrec.const 0))
  · fun_prop
  · apply Primrec.nat_findGreatest Primrec.id
    exact Primrec.eq.comp (pr_mod.comp
      (Primrec.fst.pair (pr_pow.comp ((Primrec.const 2).pair Primrec.snd))))
      (Primrec.const 0)

private theorem lo_dvd (x : ℕ) : 2 ^ lo x ∣ x := by
  by_cases hx : x = 0
  · simp [hx, lo]
  · unfold lo
    rw [ite_eq_right hx, Nat.dvd_iff_mod_eq_zero]
    exact Nat.findGreatest_spec (P := fun k => x % 2 ^ k = 0) (m := 0)
      (Nat.zero_le _) (by simp only [pow_zero, Nat.mod_one])

private theorem lo_le_hi {x : ℕ} (hx : 0 < x) : lo x ≤ hi x :=
  Nat.le_log_of_pow_le (by omega) (Nat.le_of_dvd hx (lo_dvd x))

private theorem pow_dvd_le {x k : ℕ} (hx : 0 < x) (h : 2 ^ k ∣ x) : k ≤ lo x := by
  have hk : k ≤ x := (Nat.le_log_of_pow_le (by omega) (Nat.le_of_dvd hx h)).trans
    (Nat.log_le_self _ _)
  simp only [lo, ite_eq_right (by omega : x ≠ 0)]
  exact Nat.le_findGreatest hk (Nat.dvd_iff_mod_eq_zero.mp h)

private theorem lo_not_dvd {x : ℕ} (hx : 0 < x) : ¬2 ^ (lo x + 1) ∣ x := by
  intro h
  have := pow_dvd_le hx h
  omega

private theorem lo_eq {x k : ℕ} (hx : 0 < x) (h : 2 ^ k ∣ x)
    (hn : ¬2 ^ (k + 1) ∣ x) : lo x = k := by
  have hkl := pow_dvd_le hx h
  apply le_antisymm _ hkl
  by_contra hle
  exact hn ((Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ lo x)).trans (lo_dvd x))

private theorem lo_dvd_of_le {x k : ℕ} (h : k ≤ lo x) : 2 ^ k ∣ x :=
  (Nat.pow_dvd_pow 2 h).trans (lo_dvd x)

private theorem apart_add_lo {x y : ℕ} (hx : 0 < x) (h : hi x < lo y) :
    lo (x + y) = lo x := by
  have hd : 2 ^ (lo x + 1) ∣ y := lo_dvd_of_le (by have := lo_le_hi hx; omega)
  apply lo_eq (by omega) ((lo_dvd x).add (lo_dvd_of_le (by have := lo_le_hi hx; omega)))
  intro hsum
  exact lo_not_dvd hx ((Nat.dvd_add_iff_left hd).mpr hsum)

private theorem add_lt_boundary {d z b q : ℕ} (hd : 0 < d) (hz : d ∣ z) (hb : d ∣ b)
    (hzb : z < b) (hq : q < d) : z + q < b := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨v, rfl⟩ := hb
  have huv : u < v := (Nat.mul_lt_mul_left hd).mp hzb
  have := Nat.mul_le_mul_left d (show u + 1 ≤ v by omega)
  nlinarith

private theorem apart_add_hi {x y : ℕ} (hy : 0 < y) (h : hi x < lo y) :
    hi (x + y) = hi y := by
  have hl := lo_le_hi hy
  have hx := hi_upper x
  have hxy : x < 2 ^ lo y := hx.trans_le (Nat.pow_le_pow_right (by omega) h)
  apply hi_eq
  · exact (hi_lower hy).trans (by omega)
  · have hb : 2 ^ lo y ∣ 2 ^ (hi y + 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa [add_comm] using add_lt_boundary (pow_pos _) (lo_dvd y) hb (hi_upper y) hxy

private def blockColor (Q : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, w, z =>
    if z < 2 ^ n then blockColor Q r n w z else
      (blockColor Q r n (w + 2 ^ n) (z - 2 ^ n) + r -
        blockColor Q r n (w + 2 ^ n) (Q n w - 2 ^ n) + 1) % r

private theorem blockColor_lt (Q : ℕ → ℕ → ℕ) {r : ℕ} (hr : 0 < r) (n w z : ℕ) :
    blockColor Q r n w z < r := by
  induction n generalizing w z with
  | zero => exact hr
  | succ n ih =>
    simp only [blockColor]
    split
    · exact ih _ _
    · exact Nat.mod_lt _ hr

private theorem blockColor_zero (Q : ℕ → ℕ → ℕ) (r n w : ℕ) :
    blockColor Q r n w 0 = 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simpa [blockColor, pow_pos] using ih w

private theorem cast_modulus (r a : ℕ) : ((a % r : ℕ) : ZMod r) = (a : ZMod r) :=
  ZMod.natCast_mod a r

private theorem blockColor_right (Q : ℕ → ℕ → ℕ) {r : ℕ} (hr : 0 < r)
    (n w z : ℕ) (hz : 2 ^ n ≤ z) :
    (blockColor Q r (n + 1) w z : ZMod r) =
      (blockColor Q r n (w + 2 ^ n) (z - 2 ^ n) : ZMod r) -
      (blockColor Q r n (w + 2 ^ n) (Q n w - 2 ^ n) : ZMod r) + 1 := by
  rw [blockColor, ite_eq_right (by omega), cast_modulus, Nat.cast_add,
    Nat.cast_sub (by have := blockColor_lt Q hr n (w + 2 ^ n) (Q n w - 2 ^ n); omega)]
  simp

private theorem blockColor_edge (Q : ℕ → ℕ → ℕ)
    (hQ : ∀ k w, 2 ^ k ≤ Q k w ∧ Q k w < 2 ^ (k + 1))
    {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∀ w z k, 2 ^ n ∣ w → z < 2 ^ n → k < n → 2 ^ (k + 1) ∣ w + z →
      (blockColor Q r n w (z + Q k (w + z)) : ZMod r) =
        (blockColor Q r n w z : ZMod r) + 1 := by
  induction n with
  | zero => intro w z k hw hz hk; omega
  | succ n ih =>
    intro w z k hw hz hk hd
    have hw' : 2 ^ n ∣ w := (Nat.pow_dvd_pow 2 (by omega)).trans hw
    have hkw : 2 ^ (k + 1) ∣ w := (Nat.pow_dvd_pow 2 hk).trans hw
    have hdz : 2 ^ (k + 1) ∣ z := (Nat.dvd_add_iff_right hkw).mpr hd
    obtain ⟨hql, hqu⟩ := hQ k (w + z)
    by_cases hkn : k = n
    · subst k
      have hz0 : z = 0 := Nat.eq_zero_of_dvd_of_lt hdz hz
      subst z
      simp only [Nat.add_zero, Nat.zero_add] at *
      rw [blockColor_zero, blockColor_right Q hr n w _ hql]
      simp
    · have hkn : k < n := by omega
      by_cases hzn : z < 2 ^ n
      · have hzq : z + Q k (w + z) < 2 ^ n :=
          add_lt_boundary (pow_pos _) hdz (Nat.pow_dvd_pow 2 hkn) hzn hqu
        simp only [blockColor, ite_eq_left hzn, ite_eq_left hzq]
        exact ih w z k hw' hzn hkn hd
      · have hzn : 2 ^ n ≤ z := by omega
        have heq : w + 2 ^ n + (z - 2 ^ n) = w + z := by omega
        have hstep := ih (w + 2 ^ n) (z - 2 ^ n) k
          (hw'.add (dvd_refl _)) (by rw [pow_succ] at hz; omega) hkn (by simpa [heq] using hd)
        rw [heq] at hstep
        rw [blockColor_right Q hr n w _ (by omega), blockColor_right Q hr n w z hzn]
        have heq' : z + Q k (w + z) - 2 ^ n = z - 2 ^ n + Q k (w + z) := by omega
        rw [heq', hstep]
        ring

private def requestColor (Q : ℕ → ℕ → ℕ) (r v : ℕ) : ℕ :=
  blockColor Q r (hi v + 1) 0 v

private theorem blockColor_stable (Q : ℕ → ℕ → ℕ) (r n d v : ℕ) (hv : v < 2 ^ n) :
    blockColor Q r (n + d) 0 v = blockColor Q r n 0 v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hv' : v < 2 ^ (n + d) := hv.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    simpa [Nat.add_assoc, blockColor, hv'] using ih

private theorem requestColor_eval (Q : ℕ → ℕ → ℕ) (r n v : ℕ) (hv : v < 2 ^ n) :
    requestColor Q r v = blockColor Q r n 0 v := by
  by_cases hv0 : v = 0
  · simp [hv0, requestColor, blockColor_zero]
  · have hlog : hi v + 1 ≤ n := by
      have := Nat.log_lt_of_lt_pow hv0 hv
      exact this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlog
    exact (blockColor_stable Q r _ d v (hi_upper v)).symm

private theorem requestColor_lt (Q : ℕ → ℕ → ℕ) {r : ℕ} (hr : 0 < r) (v : ℕ) :
    requestColor Q r v < r := blockColor_lt Q hr _ _ _

private theorem requestColor_edge (Q : ℕ → ℕ → ℕ)
    (hQ : ∀ k w, 2 ^ k ≤ Q k w ∧ Q k w < 2 ^ (k + 1))
    {r : ℕ} (hr : 0 < r) (k w : ℕ) (hd : 2 ^ (k + 1) ∣ w) :
    (requestColor Q r (w + Q k w) : ZMod r) = (requestColor Q r w : ZMod r) + 1 := by
  let n := w + Q k w + k + 1
  have hlarge : w + Q k w < 2 ^ n :=
    (show w + Q k w ≤ n by dsimp [n]; omega).trans_lt (Nat.lt_pow_self (by omega))
  rw [requestColor_eval Q r n _ hlarge,
    requestColor_eval Q r n w (by omega)]
  simpa using blockColor_edge Q hQ hr n 0 w k (dvd_zero _)
    (by omega) (by dsimp [n]; omega) (by simpa using hd)

@[local fun_prop] private theorem pr_cons {α : Type*} [Primcodable α] :
    Primrec (fun p : α × List α => p.1 :: p.2) := Primrec.list_cons

@[local fun_prop] private theorem pr_length {α : Type*} [Primcodable α] :
    Primrec (List.length : List α → ℕ) := Primrec.list_length

@[local fun_prop] private theorem pr_getD {α : Type*} [Primcodable α] (d : α) :
    Primrec (fun p : List α × ℕ => p.1.getD p.2 d) := Primrec.list_getD d

@[local fun_prop] private theorem pr_some {α : Type*} [Primcodable α] :
    Primrec (Option.some : α → Option α) := Primrec.option_some

private theorem pr_eq_map {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) := pr_eq.comp (hf.pair hg)

private theorem pr_requestColor {α : Type*} [Primcodable α]
    (Q : α → ℕ → ℕ → ℕ) (r : α → ℕ)
    (hQ : Primrec (fun p : α × ℕ × ℕ => Q p.1 p.2.1 p.2.2)) (hr : Primrec r) :
    Primrec (fun p : α × ℕ => requestColor (Q p.1) (r p.1) p.2) := by
  let deps (a : α) (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
    if t.1 = 0 then [] else
    [(t.1 - 1, t.2.1, t.2.2),
      (t.1 - 1, t.2.1 + 2 ^ (t.1 - 1), t.2.2 - 2 ^ (t.1 - 1)),
      (t.1 - 1, t.2.1 + 2 ^ (t.1 - 1), Q a (t.1 - 1) t.2.1 - 2 ^ (t.1 - 1))]
  let step (a : α) (t : (ℕ × ℕ × ℕ) × List ℕ) : Option ℕ :=
    some (if t.1.1 = 0 then 0 else if t.1.2.2 < 2 ^ (t.1.1 - 1) then t.2.getD 0 0
      else (t.2.getD 1 0 + r a - t.2.getD 2 0 + 1) % r a)
  have hdeps : Primrec₂ deps := by
    dsimp [Primrec₂, deps]
    apply pr_ite (pr_eq_map (by fun_prop) (by fun_prop))
    · fun_prop
    · fun_prop
  have hstep : Primrec₂ step := by
    dsimp [Primrec₂, step]
    apply Primrec.option_some.comp
    apply pr_ite (pr_eq_map (by fun_prop) (by fun_prop))
    · fun_prop
    · apply pr_ite
      · exact pr_lt.comp (Primrec.pair (by fun_prop) (by fun_prop))
      · fun_prop
      · fun_prop
  have hbc : Primrec₂ (fun a (t : ℕ × ℕ × ℕ) =>
      blockColor (Q a) (r a) t.1 t.2.1 t.2.2) := by
    apply Primrec.nat_omega_rec (fun a (t : ℕ × ℕ × ℕ) =>
      blockColor (Q a) (r a) t.1 t.2.1 t.2.2)
      (m := fun (_ : α) (t : ℕ × ℕ × ℕ) => t.1) (l := deps) (g := step)
      (Primrec.fst.comp Primrec.snd) hdeps hstep
    · intro a t t' ht'
      rcases t with ⟨n, w, z⟩
      cases n with
      | zero => simp [deps] at ht'
      | succ n =>
        simp only [deps, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one,
          List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl | rfl <;> exact Nat.lt_succ_self _
    · intro a t
      rcases t with ⟨n, w, z⟩
      cases n with
      | zero => simp [deps, step, blockColor]
      | succ n =>
        simp [deps, step, blockColor, List.getD]
  exact hbc.comp Primrec.fst (Primrec.pair (by fun_prop)
    ((Primrec.const 0).pair Primrec.snd))

private def boundedMin (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if p 0 then 0 else boundedMin (fun k => p (k + 1)) n + 1

private theorem boundedMin_eq (p : ℕ → Bool) {n k : ℕ} (hk : k ≤ n)
    (hp : ∀ j < k, p j = false) (hpk : k < n → p k = true) : boundedMin p n = k := by
  induction n generalizing p k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simp [boundedMin, hpk (by omega)]
    | succ k =>
      have hp0 := hp 0 (by omega)
      simp only [boundedMin, hp0, Bool.false_eq_true]
      exact congrArg Nat.succ (ih _ (by omega) (fun j hj => hp (j + 1) (by omega))
        (fun hj => hpk (by omega)))

private theorem boundedMin_spec (p : ℕ → Bool) {n : ℕ} (h : boundedMin p n < n) :
    p (boundedMin p n) = true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hp : p 0 = true
    · simp [boundedMin, hp]
    · simp only [boundedMin, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih (fun j => p (j + 1)) (by omega)

private theorem boundedMin_min (p : ℕ → Bool) {n k : ℕ} (hk : k < boundedMin p n) : p k = false := by
  induction n generalizing p k with
  | zero => simp [boundedMin] at hk
  | succ n ih =>
    simp only [boundedMin] at hk
    split at hk <;> rename_i hp
    · omega
    · cases k with
      | zero => simpa using hp
      | succ k => exact ih (fun j => p (j + 1)) (by omega)

private theorem boundedMin_congr {p q : ℕ → Bool} (n : ℕ) (h : ∀ j < n, p j = q j) :
    boundedMin p n = boundedMin q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [boundedMin, boundedMin, h 0 (by omega)]
    split
    · rfl
    · exact congrArg Nat.succ (ih (fun j hj => h (j + 1) (by omega)))

private theorem pr_boundedMin {α : Type*} [Primcodable α] (p : α → ℕ → Bool)
    (hp : Primrec (fun t : α × ℕ => p t.1 t.2)) (f : α → ℕ) (hf : Primrec f) :
    Primrec (fun a => boundedMin (p a) (f a)) := by
  have h : Primrec (fun a => (List.range (f a)).findIdx (p a)) :=
    Primrec.list_findIdx (Primrec.list_range.comp hf) hp
  refine h.of_eq fun a => ?_
  apply Eq.symm
  apply boundedMin_eq
  · simpa using List.findIdx_le_length (p := p a) (xs := List.range (f a))
  · intro j hj
    have hj' : j < (List.range (f a)).length := hj.trans_le (List.findIdx_le_length ..)
    simpa using List.not_of_lt_findIdx (xs := List.range (f a)) hj
  · intro hj
    have hh := List.findIdx_getElem (xs := List.range (f a)) (p := p a) (w := by simpa using hj)
    simpa using hh

private theorem eventually_finite {α : Type*} {l : Filter α} (n : ℕ) (p : ℕ → α → Prop)
    (h : ∀ j < n, ∀ᶠ a in l, p j a) : ∀ᶠ a in l, ∀ j < n, p j a := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (by intro a j hj; omega)
  | succ n ih =>
    filter_upwards [ih (fun j hj => h j (by omega)), h n (by omega)] with a ha hb
    intro j hj
    rcases Nat.lt_or_eq_of_le (by omega : j ≤ n) with hj | rfl
    · exact ha j hj
    · exact hb

private def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (prefixMax f n) (f n)

private theorem prefixMax_le (f : ℕ → ℕ) (n b : ℕ) (h : ∀ j < n, f j ≤ b) :
    prefixMax f n ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact max_le (ih (fun j hj => h j (by omega))) (h n (by omega))

private theorem le_prefixMax (f : ℕ → ℕ) {n j : ℕ} (h : j < n) : f j ≤ prefixMax f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (by omega : j ≤ n) with hj | rfl
    · exact (ih hj).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem pr_prefixMax {α : Type*} [Primcodable α] (f : α → ℕ → ℕ)
    (hf : Primrec (fun t : α × ℕ => f t.1 t.2)) : Primrec₂ (fun a n => prefixMax (f a) n) := by
  have h : Primrec₂ (fun (a : α) (n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun k b => max b (f a k)) n) :=
    Primrec.nat_rec (g := fun a t => max t.2 (f a t.1)) (Primrec.const 0)
      (by change Primrec (fun t : α × ℕ × ℕ => max t.2.2 (f t.1 t.2.1)); fun_prop)
  exact h.of_eq (by intro a n; induction n <;> simp [prefixMax, *])

private def program (i : ℕ) : Nat.Partrec.Code := Denumerable.ofNat Nat.Partrec.Code i

private def represented (i : ℕ) : Set ℕ :=
  {x | ∀ y : ℕ, ∃ u : ℕ, ∀ v : ℕ, 0 ∉ (program i).eval (Encodable.encode (x, y, u, v))}

private def witnessTest (i x y u s : ℕ) : Bool :=
  decide (∀ v < s, Nat.Partrec.Code.evaln s (program i) (Encodable.encode (x, y, u, v)) ≠ some 0)

private def witnessScore (i x y s : ℕ) : ℕ := boundedMin (fun u => witnessTest i x y u s) (s + 1)

private def score (i x y s : ℕ) : ℕ := prefixMax (fun t => witnessScore i x t s) (y + 1)

@[local fun_prop] private theorem pr_program : Primrec program := Primrec.ofNat _

@[local fun_prop] private theorem pr_encode {α : Type*} [Primcodable α] :
    Primrec (Encodable.encode : α → ℕ) := Primrec.encode

@[local fun_prop] private theorem pr_evaln : Primrec (fun t : (ℕ × Nat.Partrec.Code) × ℕ =>
    Nat.Partrec.Code.evaln t.1.1 t.1.2 t.2) := Nat.Partrec.Code.primrec_evaln

private theorem pr_forall_lt {α : Type*} [Primcodable α] (p : α → ℕ → Prop) [DecidableRel p]
    (hp : Primrec (fun t : α × ℕ => decide (p t.1 t.2))) (b : α → ℕ) (hb : Primrec b) :
    Primrec (fun a => decide (∀ j < b a, p a j)) := by
  have h := hp.primrecPred.primrecRel.swap.forall_mem_list
  have h' := h.comp (Primrec.list_range.comp hb) Primrec.id
  simpa using h'.decide

@[local fun_prop] private theorem pr_witnessTest : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
    witnessTest t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold witnessTest
  apply pr_forall_lt
  · let T := ℕ × ℕ × ℕ × ℕ × ℕ
    have hi : Primrec (fun t : T × ℕ => t.1.1) := Primrec.fst.comp Primrec.fst
    have hx : Primrec (fun t : T × ℕ => t.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hy : Primrec (fun t : T × ℕ => t.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hu : Primrec (fun t : T × ℕ => t.1.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hs : Primrec (fun t : T × ℕ => t.1.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have he := pr_evaln.comp
      ((hs.pair (pr_program.comp hi)).pair (pr_encode.comp (hx.pair (hy.pair (hu.pair Primrec.snd)))))
    exact (Primrec.eq.comp he (Primrec.const (some 0))).not.decide
  · fun_prop

@[local fun_prop] private theorem pr_witnessScore : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    witnessScore t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold witnessScore
  apply pr_boundedMin
  · fun_prop
  · fun_prop

@[local fun_prop] private theorem pr_score : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    score t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have h : Primrec₂ (fun (a : ℕ × ℕ × ℕ) y =>
      prefixMax (fun t => witnessScore a.1 a.2.1 t a.2.2) y) :=
    pr_prefixMax _ (by fun_prop)
  exact h.comp (Primrec.pair Primrec.fst (Primrec.pair (by fun_prop) (by fun_prop))) (by fun_prop)

private theorem witnessTest_good {i x y u : ℕ}
    (h : ∀ v : ℕ, 0 ∉ (program i).eval (Encodable.encode (x, y, u, v))) (s : ℕ) :
    witnessTest i x y u s = true := by
  simp only [witnessTest, decide_eq_true_eq]
  intro v hv he
  exact h v (Nat.Partrec.Code.evaln_sound he)

private theorem witnessScore_bound {i x y u : ℕ}
    (h : ∀ v : ℕ, 0 ∉ (program i).eval (Encodable.encode (x, y, u, v))) (s : ℕ) :
    witnessScore i x y s ≤ u := by
  by_contra hlt
  change ¬boundedMin (fun u => witnessTest i x y u s) (s + 1) ≤ u at hlt
  have hm := boundedMin_min (fun u => witnessTest i x y u s) (n := s + 1) (by omega : u < _)
  rw [witnessTest_good h s] at hm
  contradiction

private theorem witnessTest_bad {i x y u : ℕ}
    (h : ¬∀ v : ℕ, 0 ∉ (program i).eval (Encodable.encode (x, y, u, v))) :
    ∀ᶠ s in atTop, witnessTest i x y u s = false := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp h
  have hv' : 0 ∈ (program i).eval (Encodable.encode (x, y, u, v)) := not_not.mp hv
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv'
  filter_upwards [eventually_ge_atTop (max (v + 1) k)] with s hs
  simp only [witnessTest, decide_eq_false_iff_not]
  intro hh
  exact hh v (by omega) (Nat.Partrec.Code.evaln_mono (by omega : k ≤ s) hk)

private theorem witnessScore_unbounded {i x y : ℕ}
    (h : ¬∃ u : ℕ, ∀ v : ℕ, 0 ∉ (program i).eval (Encodable.encode (x, y, u, v))) (b : ℕ) :
    ∀ᶠ s in atTop, b < witnessScore i x y s := by
  have hs := eventually_finite (b + 1) (fun u s => witnessTest i x y u s = false)
    (fun u _ => witnessTest_bad (fun hu => h ⟨u, hu⟩))
  filter_upwards [hs, eventually_ge_atTop (b + 1)] with s hs hb
  by_contra hh
  change ¬b < boundedMin (fun u => witnessTest i x y u s) (s + 1) at hh
  have hlt : boundedMin (fun u => witnessTest i x y u s) (s + 1) < s + 1 := by omega
  have hm := boundedMin_spec (fun u => witnessTest i x y u s) hlt
  rw [hs _ (by omega)] at hm
  contradiction

private theorem score_bounded {i x : ℕ} (h : x ∈ represented i) (y : ℕ) :
    ∃ b, ∀ s, score i x y s ≤ b := by
  classical
  choose u hu using h
  refine ⟨prefixMax u (y + 1), fun s => prefixMax_le _ _ _ (fun j hj => ?_)⟩
  exact (witnessScore_bound (hu j) s).trans (le_prefixMax u hj)

private theorem score_unbounded {i x : ℕ} (h : x ∉ represented i) :
    ∀ᶠ y in atTop, ∀ b, ∀ᶠ s in atTop, b < score i x y s := by
  classical
  obtain ⟨y, hy⟩ := not_forall.mp h
  filter_upwards [eventually_ge_atTop y] with z hz
  intro b
  filter_upwards [witnessScore_unbounded hy b] with s hs
  exact hs.trans_le (le_prefixMax (fun j => witnessScore i x j s) (show y < z + 1 by omega))

private theorem represented_complete {A : Set ℕ} (hA : Pi03 A) : ∃ i, represented i = A := by
  classical
  obtain ⟨P, hP, hA⟩ := hA
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hP
  refine ⟨Encodable.encode c, ?_⟩
  ext x
  simp only [represented, Set.mem_ofPred_eq]
  rw [hA x]
  apply forall_congr'
  intro y
  apply exists_congr
  intro u
  apply forall_congr'
  intro v
  have he : (program (Encodable.encode c)).eval (Encodable.encode (x, y, u, v)) =
      Part.some (Encodable.encode (P (x, y, u, v))) := by
    simpa [program, Computable, Partrec] using congrFun hc (Encodable.encode (x, y, u, v))
  rw [he]
  have hf : Encodable.encode false = 0 := rfl
  have ht : Encodable.encode true = 1 := rfl
  cases P (x, y, u, v) <;> simp only [hf, ht, Part.mem_some_iff, Bool.false_eq_true,
    not_true_eq_false, not_false_eq_true, Nat.zero_ne_one, iff_self]

private def argMin (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f (argMin f n) ≤ f (n + 1) then argMin f n else n + 1

private theorem argMin_le (f : ℕ → ℕ) (n : ℕ) : argMin f n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [argMin]; split <;> omega

private theorem argMin_spec (f : ℕ → ℕ) (n j : ℕ) (hj : j ≤ n) : f (argMin f n) ≤ f j := by
  induction n with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0, argMin]
  | succ n ih =>
    simp only [argMin]
    split <;> rename_i h
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact ih (by omega)
      · exact h
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact (le_of_lt (Nat.lt_of_not_ge h)).trans (ih (by omega))
      · exact le_rfl

private theorem pr_argMin {α : Type*} [Primcodable α] (f : α → ℕ → ℕ)
    (hf : Primrec (fun t : α × ℕ => f t.1 t.2)) : Primrec₂ (fun a n => argMin (f a) n) := by
  have h : Primrec₂ (fun (a : α) n => Nat.rec (motive := fun _ => ℕ) 0
      (fun k b => if f a b ≤ f a (k + 1) then b else k + 1) n) :=
    Primrec.nat_rec (g := fun a t => if f a t.2 ≤ f a (t.1 + 1) then t.2 else t.1 + 1)
      (Primrec.const 0) (by
        change Primrec (fun t : α × ℕ × ℕ =>
          if f t.1 t.2.2 ≤ f t.1 (t.2.1 + 1) then t.2.2 else t.2.1 + 1)
        apply pr_ite
        · exact pr_le.comp (Primrec.pair (by fun_prop) (by fun_prop))
        · fun_prop
        · fun_prop)
  exact h.of_eq (by intro a n; induction n <;> simp [argMin, *])

private def block (n x : ℕ) : Prop := 2 ^ n ≤ x ∧ x < 2 ^ (n + 1)

private def guess (i n y s : ℕ) : ℕ :=
  2 ^ n + argMin (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1)

private def blockScore (i n y s : ℕ) : ℕ := score i (guess i n y s) y s

private def occupied (i n : ℕ) : Prop := ∃ x, block n x ∧ x ∈ represented i

@[local fun_prop] private theorem pr_guess : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    guess t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have h := pr_argMin (fun (t : ℕ × ℕ × ℕ × ℕ) d =>
    score t.1 (2 ^ t.2.1 + d) t.2.2.1 t.2.2.2) (by fun_prop)
  exact pr_add.comp (Primrec.pair (by fun_prop) (h.comp Primrec.id (by fun_prop)))

@[local fun_prop] private theorem pr_blockScore : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    blockScore t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold blockScore
  fun_prop

private theorem guess_block (i n y s : ℕ) : block n (guess i n y s) := by
  have h := argMin_le (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1)
  have hp := pow_pos n
  simp only [block, guess, pow_succ]
  constructor <;> omega

private theorem blockScore_le {i n y s x : ℕ} (hx : block n x) :
    blockScore i n y s ≤ score i x y s := by
  have hp := pow_pos n
  have hb : x - 2 ^ n ≤ 2 ^ n - 1 := by
    rcases hx with ⟨hl, hu⟩
    rw [pow_succ] at hu
    omega
  have hh := argMin_spec (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1) (x - 2 ^ n) hb
  simpa only [blockScore, guess, Nat.add_sub_of_le hx.1] using hh

private theorem blockScore_bounded {i n : ℕ} (h : occupied i n) (y : ℕ) :
    ∃ b, ∀ s, blockScore i n y s ≤ b := by
  obtain ⟨x, hx, ha⟩ := h
  obtain ⟨b, hb⟩ := score_bounded ha y
  exact ⟨b, fun s => (blockScore_le hx).trans (hb s)⟩

private theorem blockScore_unbounded {i n : ℕ} (h : ¬occupied i n) :
    ∀ᶠ y in atTop, ∀ b, ∀ᶠ s in atTop, b < blockScore i n y s := by
  have hh : ∀ d < 2 ^ n, ∀ᶠ y in atTop, ∀ b, ∀ᶠ s in atTop,
      b < score i (2 ^ n + d) y s := by
    intro d hd
    apply score_unbounded
    intro hx
    exact h ⟨2 ^ n + d, ⟨by omega, by rw [pow_succ]; omega⟩, hx⟩
  filter_upwards [eventually_finite (2 ^ n) _ hh] with y hy
  intro b
  filter_upwards [eventually_finite (2 ^ n) (fun d s => b < score i (2 ^ n + d) y s)
    (fun d hd => hy d hd b)] with s hs
  exact hs _ (by
    have := argMin_le (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1)
    have := pow_pos n
    omega)

private theorem guess_converges {i n x : ℕ} (hx : block n x) (ha : x ∈ represented i)
    (hu : ∀ z, block n z → z ∈ represented i → z = x) :
    ∀ᶠ y in atTop, ∀ᶠ s in atTop, guess i n y s = x := by
  have hh : ∀ d < 2 ^ n, ∀ᶠ y in atTop,
      2 ^ n + d ≠ x → ∀ b, ∀ᶠ s in atTop, b < score i (2 ^ n + d) y s := by
    intro d hd
    by_cases hdx : 2 ^ n + d = x
    · exact Filter.Eventually.of_forall (by intro y h; contradiction)
    · have ha' : 2 ^ n + d ∉ represented i := fun h =>
        hdx (hu _ ⟨by omega, by rw [pow_succ]; omega⟩ h)
      exact (score_unbounded ha').mono (fun y hy _ => hy)
  filter_upwards [eventually_finite (2 ^ n) _ hh] with y hy
  obtain ⟨b, hb⟩ := score_bounded ha y
  have hs : ∀ d < 2 ^ n, ∀ᶠ s in atTop,
      2 ^ n + d ≠ x → b < score i (2 ^ n + d) y s := by
    intro d hd
    by_cases hdx : 2 ^ n + d = x
    · exact Filter.Eventually.of_forall (by intro s h; contradiction)
    · exact (hy d hd hdx b).mono (fun s hs _ => hs)
  filter_upwards [eventually_finite (2 ^ n) _ hs] with s hs
  by_contra hguess
  have hmin : score i (guess i n y s) y s ≤ b := (blockScore_le hx).trans (hb s)
  have hgt := hs (argMin (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1))
    (by have := argMin_le (fun d => score i (2 ^ n + d) y s) (2 ^ n - 1)
        have := pow_pos n
        omega) hguess
  exact (Nat.not_lt_of_ge hmin) hgt

private def select (p : ℕ → Bool) (n : ℕ) : Option ℕ :=
  let k := boundedMin p n
  if k < n then some k else none

private theorem select_some {p : ℕ → Bool} {n i : ℕ} (h : select p n = some i) :
    i < n ∧ p i = true ∧ ∀ j < i, p j = false := by
  dsimp only [select] at h
  split at h <;> rename_i hk
  · cases Option.some.inj h
    exact ⟨hk, boundedMin_spec p hk, fun j hj => boundedMin_min p hj⟩
  · contradiction

private theorem select_le {p : ℕ → Bool} {n i : ℕ} (hi : i < n) (hp : p i = true) :
    ∃ j, select p n = some j ∧ j ≤ i := by
  have hmin : boundedMin p n ≤ i := by
    by_contra h
    have := boundedMin_min p (Nat.lt_of_not_ge h)
    rw [hp] at this
    contradiction
  exact ⟨boundedMin p n, by simp [select, show boundedMin p n < n by omega], hmin⟩

private theorem select_congr {p q : ℕ → Bool} (n : ℕ) (h : ∀ i < n, p i = q i) :
    select p n = select q n := by simp only [select, boundedMin_congr n h]

private theorem pr_select {α : Type*} [Primcodable α] (p : α → ℕ → Bool)
    (hp : Primrec (fun t : α × ℕ => p t.1 t.2)) (b : α → ℕ) (hb : Primrec b) :
    Primrec (fun a => select (p a) (b a)) := by
  have hm := pr_boundedMin p hp b hb
  unfold select
  apply pr_ite (pr_lt.comp (hm.pair hb)) (pr_some.comp hm) (Primrec.const none)

private def allocate (E : ℕ → ℕ → Bool) (n : ℕ) : Option ℕ :=
  select (fun i => E n i && decide (∀ m : Fin n, allocate E m.val ≠ some i)) n
termination_by n

private theorem allocate_eq (E : ℕ → ℕ → Bool) (n : ℕ) :
    allocate E n = select (fun i => E n i && decide (∀ m < n, allocate E m ≠ some i)) n := by
  rw [allocate]
  simp only [Fin.forall_iff]

private theorem allocate_some {E : ℕ → ℕ → Bool} {n i : ℕ} (h : allocate E n = some i) :
    i < n ∧ E n i = true ∧ ∀ m < n, allocate E m ≠ some i := by
  rw [allocate_eq] at h
  obtain ⟨hi, hp, hm⟩ := select_some h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using And.intro hi hp

private theorem allocate_injective {E : ℕ → ℕ → Bool} {n m i : ℕ}
    (hn : allocate E n = some i) (hm : allocate E m = some i) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (allocate_some hm |>.2.2 n h hn)
  · exact h
  · exact False.elim (allocate_some hn |>.2.2 m h hm)

private theorem allocate_priority {E : ℕ → ℕ → Bool} {n i : ℕ}
    (hi : i < n) (he : E n i = true) (hprev : ∀ m < n, allocate E m ≠ some i) :
    ∃ j, allocate E n = some j ∧ j ≤ i := by
  rw [allocate_eq]
  exact select_le hi (by simp only [he, Bool.true_and, decide_eq_true_eq]; exact hprev)

private theorem allocate_exists (E : ℕ → ℕ → Bool) (i : ℕ)
    (hE : ∀ b, ∃ n, b ≤ n ∧ i < n ∧ E n i = true) :
    ∃ n, allocate E n = some i := by
  classical
  have hB : ∀ j, ∃ b, ∀ t < j, ∀ n, allocate E n = some t → n < b := by
    intro j
    induction j with
    | zero => exact ⟨0, by intro t ht; omega⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      by_cases hj : ∃ n, allocate E n = some j
      · obtain ⟨n, hn⟩ := hj
        refine ⟨max b (n + 1), ?_⟩
        intro t ht m hm
        rcases Nat.lt_or_eq_of_le (by omega : t ≤ j) with ht | rfl
        · exact (hb t ht m hm).trans_le (le_max_left _ _)
        · have := allocate_injective hn hm
          omega
      · refine ⟨b, ?_⟩
        intro t ht n hn
        rcases Nat.lt_or_eq_of_le (by omega : t ≤ j) with ht | rfl
        · exact hb t ht n hn
        · exact False.elim (hj ⟨n, hn⟩)
  obtain ⟨b, hb⟩ := hB i
  by_contra hi
  obtain ⟨n, hbn, hin, hen⟩ := hE b
  obtain ⟨j, hj, hji⟩ := allocate_priority hin hen (by intro m hm hh; exact hi ⟨m, hh⟩)
  have hji' : j < i := lt_of_le_of_ne hji (by intro he; subst j; exact hi ⟨n, hj⟩)
  have := hb j hji' n hj
  omega

private theorem allocate_congr_step {E D : ℕ → ℕ → Bool} (n : ℕ)
    (hE : ∀ i < n, E n i = D n i)
    (hA : ∀ m < n, allocate E m = allocate D m) : allocate E n = allocate D n := by
  rw [allocate_eq, allocate_eq]
  apply select_congr
  intro i hi
  rw [hE i hi]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact forall_congr' (fun m => imp_congr_right (fun hm => by rw [hA m hm]))

private theorem allocate_converges {α : Type*} (l : Filter α)
    (E : α → ℕ → ℕ → Bool) (D : ℕ → ℕ → Bool)
    (h : ∀ n i, ∀ᶠ a in l, E a n i = D n i) (n : ℕ) :
    ∀ᶠ a in l, allocate (E a) n = allocate D n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    filter_upwards [eventually_finite n _ (fun i _ => h n i), eventually_finite n _ ih] with a ha hb
    exact allocate_congr_step n ha hb

private theorem pr_allocate {α : Type*} [Primcodable α] (E : α → ℕ → ℕ → Bool)
    (hE : Primrec (fun t : α × ℕ × ℕ => E t.1 t.2.1 t.2.2)) :
    Primrec₂ (fun a n => allocate (E a) n) := by
  let g (a : α) (l : List (Option ℕ)) : Option (Option ℕ) :=
    some (select (fun i => E a l.length i && decide (∀ m < l.length, l.getD m none ≠ some i)) l.length)
  have hg : Primrec₂ g := by
    dsimp [Primrec₂, g]
    apply pr_some.comp
    apply pr_select
    · apply Primrec.and.comp
      · fun_prop
      · apply pr_forall_lt
        · exact (Primrec.eq.comp (by fun_prop) (by fun_prop)).not.decide
        · fun_prop
    · fun_prop
  apply Primrec.nat_strong_rec _ hg
  intro a n
  simp only [g, List.length_map, List.length_range, Option.some.injEq]
  rw [allocate_eq]
  apply select_congr
  intro i hi
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  apply forall_congr'
  intro m
  apply imp_congr_right
  intro hm
  simp [List.getD, hm]

end HindmanColoring

end Cslib.Decidability
