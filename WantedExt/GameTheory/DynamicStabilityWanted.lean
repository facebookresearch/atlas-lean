/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.GameTheory.DynamicStabilityWanted

structure DynEcon (A B : Type*) (T : ℕ) where
  Aarr : Fin T → Finset A
  Barr : Fin T → Finset B

def DynEcon.cumA {A B : Type*} [DecidableEq A] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset A :=
  Finset.univ.biUnion (fun i : Fin T => if i.val < t then E.Aarr i else ∅)

def DynEcon.cumB {A B : Type*} [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset B :=
  Finset.univ.biUnion (fun i : Fin T => if i.val < t then E.Barr i else ∅)

def DynEcon.arrived {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset (A ⊕ B) :=
  (E.cumA t).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (E.cumB t).map ⟨Sum.inr, Sum.inr_injective⟩

def IsPeriodMatching {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) (f : A ⊕ B → A ⊕ B) : Prop :=
  (∀ a : A, a ∈ E.cumA t →
    f (Sum.inl a) = Sum.inl a ∨
    ∃ b : B, b ∈ E.cumB t ∧ f (Sum.inl a) = Sum.inr b) ∧
  (∀ b : B, b ∈ E.cumB t →
    f (Sum.inr b) = Sum.inr b ∨
    ∃ a : A, a ∈ E.cumA t ∧ f (Sum.inr b) = Sum.inl a) ∧
  (∀ k, k ∈ E.arrived t → f (f k) = k) ∧
  (∀ k, k ∉ E.arrived t → f k = k)

structure DynMatching {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) where
  toFun : Fin T → (A ⊕ B → A ⊕ B)
  period_ok : ∀ i : Fin T, IsPeriodMatching E (i.val + 1) (toFun i)
  irreversible : ∀ (i j : Fin T) (k : A ⊕ B),
    i.val ≤ j.val → toFun i k ≠ k → toFun j k = toFun i k

def availA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset A :=
  let i_arr : Fin T := ⟨t - 1, by omega⟩
  if _ : t = 1 then E.Aarr i_arr
  else
    let i_prev : Fin T := ⟨t - 2, by omega⟩
    ((E.cumA (t - 1)).filter
      (fun a => m.toFun i_prev (Sum.inl a) = Sum.inl a)) ∪ E.Aarr i_arr

def availB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset B :=
  let i_arr : Fin T := ⟨t - 1, by omega⟩
  if _ : t = 1 then E.Barr i_arr
  else
    let i_prev : Fin T := ⟨t - 2, by omega⟩
    ((E.cumB (t - 1)).filter
      (fun b => m.toFun i_prev (Sum.inr b) = Sum.inr b)) ∪ E.Barr i_arr

def contEcon {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    DynEcon A B (T - t) where
  Aarr := fun j : Fin (T - t) =>
    if _ : j.val = 0 then
      if hcont : t < T then
        availA E m (t + 1) (by omega) (by omega)
      else ∅
    else E.Aarr ⟨t + j.val, by omega⟩
  Barr := fun j : Fin (T - t) =>
    if _ : j.val = 0 then
      if hcont : t < T then
        availB E m (t + 1) (by omega) (by omega)
      else ∅
    else E.Barr ⟨t + j.val, by omega⟩

def IsPairwiseDisjoint {A B : Type*} {T : ℕ} (E : DynEcon A B T) : Prop :=
  (∀ i j : Fin T, i ≠ j → Disjoint (E.Aarr i) (E.Aarr j)) ∧
  (∀ i j : Fin T, i ≠ j → Disjoint (E.Barr i) (E.Barr j))

def isMatchedAtA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (a : A) (s : ℕ) : Bool :=
  if hs : s ≤ T ∧ 1 ≤ s then
    decide (m.toFun ⟨s - 1, by omega⟩ (Sum.inl a) ≠ Sum.inl a)
  else false

def isMatchedAtB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (b : B) (s : ℕ) : Bool :=
  if hs : s ≤ T ∧ 1 ≤ s then
    decide (m.toFun ⟨s - 1, by omega⟩ (Sum.inr b) ≠ Sum.inr b)
  else false

def matchTimeA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (a : A) : ℕ :=
  let S : Finset ℕ := (Finset.Icc t T).filter (fun s => isMatchedAtA E m a s)
  if h : S.Nonempty then S.min' h else T

def matchTimeB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (b : B) : ℕ :=
  let S : Finset ℕ := (Finset.Icc t T).filter (fun s => isMatchedAtB E m b s)
  if h : S.Nonempty then S.min' h else T

def payoffU {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (δA : A → ℝ) (u : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (a : A) : ℝ :=
  let tm := matchTimeA E m t a
  let last : Fin T := ⟨T - 1, by omega⟩
  let util : ℝ :=
    match m.toFun last (Sum.inl a) with
    | Sum.inl _ => 0
    | Sum.inr b => u a b
  (δA a) ^ (tm - t) * util

def payoffV {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (δB : B → ℝ) (v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (b : B) : ℝ :=
  let tm := matchTimeB E m t b
  let last : Fin T := ⟨T - 1, by omega⟩
  let util : ℝ :=
    match m.toFun last (Sum.inr b) with
    | Sum.inr _ => 0
    | Sum.inl a => v a b
  (δB b) ^ (tm - t) * util

def IsOnePeriodStable {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : DynEcon A B 1) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) : Prop :=
  (∀ a ∈ E.cumA 1, 0 ≤ payoffU E m δA u 1 (by omega) (by omega) a) ∧
  (∀ b ∈ E.cumB 1, 0 ≤ payoffV E m δB v 1 (by omega) (by omega) b) ∧
  ¬ ∃ a ∈ E.Aarr ⟨0, by omega⟩, ∃ b ∈ E.Barr ⟨0, by omega⟩,
    u a b > payoffU E m δA u 1 (by omega) (by omega) a ∧
    v a b > payoffV E m δB v 1 (by omega) (by omega) b

def matchedA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset A :=
  (availA E m t ht1 htT).filter
    (fun a => m.toFun ⟨t - 1, by omega⟩ (Sum.inl a) ≠ Sum.inl a)

def matchedB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset B :=
  (availB E m t ht1 htT).filter
    (fun b => m.toFun ⟨t - 1, by omega⟩ (Sum.inr b) ≠ Sum.inr b)

def IsStableAmongMatched {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  (∀ a ∈ matchedA E m t ht1 htT, 0 ≤ payoffU E m δA u t ht1 htT a) ∧
  (∀ b ∈ matchedB E m t ht1 htT, 0 ≤ payoffV E m δB v t ht1 htT b) ∧
  ¬ ∃ a ∈ matchedA E m t ht1 htT, ∃ b ∈ matchedB E m t ht1 htT,
    u a b > payoffU E m δA u t ht1 htT a ∧
    v a b > payoffV E m δB v t ht1 htT b

abbrev DynFamily (A B : Type*) [DecidableEq A] [DecidableEq B] :=
  ∀ (T : ℕ) (E : DynEcon A B T), Set (DynMatching E)

def IsConjecture {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : A ⊕ B) (mTil : DynMatching E) :
    Prop :=
  (∀ i : Fin T, i.val + 1 < t → mTil.toFun i = m.toFun i) ∧
  (mTil.toFun ⟨t - 1, by omega⟩ k = k) ∧
  (t = T ∨ ∃ mCont : DynMatching (contEcon E mTil t ht1 htT),
    mCont ∈ D (T - t) (contEcon E mTil t ht1 htT) ∧
    ∀ (j : Fin (T - t)) (k2 : A ⊕ B),
      (k2 ∉ E.arrived t ∨ mTil.toFun ⟨t - 1, by omega⟩ k2 = k2) →
      mTil.toFun ⟨t + j.val, by omega⟩ k2 = mCont.toFun j k2) ∧
  IsStableAmongMatched E mTil δA δB u v t ht1 htT

def Conjectures {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : A ⊕ B) : Set (DynMatching E) :=
  { mTil | IsConjecture D E m δA δB u v t ht1 htT k mTil }

def DynCondD1 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ∀ a ∈ availA E m t ht1 htT,
    ∃ mTil ∈ Conjectures D E m δA δB u v t ht1 htT (Sum.inl a),
      payoffU E m δA u t ht1 htT a ≥ payoffU E mTil δA u t ht1 htT a

def DynCondD2 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ∀ b ∈ availB E m t ht1 htT,
    ∃ mTil ∈ Conjectures D E m δA δB u v t ht1 htT (Sum.inr b),
      payoffV E m δB v t ht1 htT b ≥ payoffV E mTil δB v t ht1 htT b

def DynCondD3 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ¬ ∃ a ∈ availA E m t ht1 htT, ∃ b ∈ availB E m t ht1 htT,
    u a b > payoffU E m δA u t ht1 htT a ∧
    v a b > payoffV E m δB v t ht1 htT b

/-- **Dynamic stability for matching markets.** Fix finite agent types on two sides with
discount factors in `[0, 1]` and utilities for matched partners (unmatched gives `0`).
An economy lists per-period arrivals `A_t`, `B_t`. A period-`t` matching is a map on the
agents arrived by `t` sending each `a` to itself or to an arrived `b` and each `b` to
itself or to an arrived `a`, involutive on arrived agents and the identity elsewhere; a
matching gives such a map for every period and is irreversible once matched. The
available agents at period `t` are the agents arrived by period `t - 1` who are single
under `m_{t-1}`, together with the new arrivals `A_t` (and likewise `B_t` on the other
side). For `a` available at period `t`, the payoff is
`U_t(a, m) = δ_a ^ (t_m(a) - t) * u(a, m_T(a))`, where `t_m(a)` is the first date
`s ≥ t` with `m_s(a) ≠ a`, or `T` if there is none, and `V_t(b, m)` is defined
symmetrically. The continuation economy after period `t` lists arrivals
`(A(m^t), A_{t+2}, …, A_T)` and `(B(m^t), B_{t+2}, …, B_T)`, where `A(m^t)` are the
agents available at `t + 1`. A period-`t` matching is stable among those who match at `t`
if the available agents that `m_t` matches are individually rational with no blocking
pair among them. The family `D` is characterized on pairwise-disjoint economies of
horizon at least `1` (entries at horizon `0` and on economies without pairwise disjoint
arrivals are unconstrained): at horizon `1`, `m ∈ D 1 E` iff `m` is stable (individually
rational with no blocking pair in `A₁ × B₁`); at horizon `T ≥ 2`, `m ∈ D T E` iff at
every period `t`, (D1) every available `a` has some conjecture `mTil ∈ M^D(a, m^{t-1})`
with `U_t(a, m) ≥ U_t(a, mTil)`, (D2) every available `b` has some conjecture
`mTil ∈ M^D(b, m^{t-1})` with `V_t(b, m) ≥ V_t(b, mTil)`, and (D3) no pair `(a, b)` in
`availA × availB` has `u a b > U_t(a, m)` and `v a b > V_t(b, m)`. A conjecture for `k`
agrees with `m` before period `t`, leaves `k` single at `t`, coincides after `t` for
agents unmatched by the end of `t` with some element of `D (T - t)` of the continuation
economy (vacuous when `t = T`), and is stable among those who match at `t`. In (D3) pairs
range over the product of the available sets on the two sides.

Source: Laura Doval, "Dynamically stable matching", Theoretical Economics 17 (2022),
687--724, Definitions 1--6 and equation (1) (Sections 2--3).
https://doi.org/10.3982/TE4187 -/
def_wanted dynamicStability {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (hδA : ∀ a, 0 ≤ δA a ∧ δA a ≤ 1)
    (hδB : ∀ b, 0 ≤ δB b ∧ δB b ≤ 1) :
    { D : DynFamily A B //
      (∀ (E : DynEcon A B 1), IsPairwiseDisjoint E →
        ∀ m : DynMatching E, m ∈ D 1 E ↔ IsOnePeriodStable E m δA δB u v) ∧
      (∀ (T : ℕ) (_hT : 2 ≤ T) (E : DynEcon A B T),
        IsPairwiseDisjoint E →
        ∀ m : DynMatching E,
          m ∈ D T E ↔
            ∀ (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T),
              DynCondD1 D E m δA δB u v t ht1 htT ∧
              DynCondD2 D E m δA δB u v t ht1 htT ∧
              DynCondD3 E m δA δB u v t ht1 htT) }

end MathlibExt.GameTheory.DynamicStabilityWanted
