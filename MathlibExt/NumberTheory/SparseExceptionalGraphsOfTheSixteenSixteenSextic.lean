/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Sparse exceptional curves on a weighted sextic
-/

namespace SparseExceptional
open Polynomial
private abbrev G (K : Type*) :=
  K × K × K × K × K × K × K

private def relations {K : Type*} [Field K] (g : G K) : Prop :=
  let (a, b, c, r, s, t, u) := g
  a ^ 3 + 16 = r ^ 2 ∧
    3 * a ^ 2 * b = 2 * r * s ∧
      3 * a ^ 2 * c + 3 * a * b ^ 2 = 2 * r * t + s ^ 2 ∧
        6 * a * b * c + b ^ 3 = 2 * r * u + 2 * s * t ∧
          3 * a * c ^ 2 + 3 * b ^ 2 * c = 2 * s * u + t ^ 2 ∧
            3 * b * c ^ 2 = 2 * t * u ∧ c ^ 3 + 16 = u ^ 2

private def swap {K : Type*} (g : G K) : G K :=
  let (a, b, c, r, s, t, u) := g
  (c, b, a, u, t, s, r)

private def sparse {K : Type*} [Field K] (g : G K) : Prop :=
  let (a, b, c, _, _, _, _) := g
  b = 0 ∨ a = 0 ∧ c = 0

private lemma rev {K : Type*} [Field K] (g : G K) : relations (swap g) ↔ relations g := by
  obtain ⟨a, b, c, r, s, t, u⟩ := g; unfold relations swap
  constructor <;> rintro ⟨v1, v2, v3, v4, v5, v6, v7⟩ <;>
      refine ⟨v7, ?_, ?_, ?_, ?_, ?_, v1⟩ <;>
    first
    | linear_combination v6
    | linear_combination v5
    | linear_combination v4
    | linear_combination v3
    | linear_combination v2

private abbrev Root {K : Type*} [Field K] (m : ℕ) (d : K) :=
  { x : K // x ^ m = d }

private abbrev Pure (K : Type*) [Field K] :=
  Root 3 (-16 : K) × Root 2 (16 : K)

private abbrev Both (K : Type*) [Field K] :=
  Root 3 (-64 : K) × Root 3 (-16 : K) × Root 2 (-48 : K)

private abbrev Mixed (K : Type*) [Field K] :=
  Σ v : Root 2 (16 : K) × Root 2 (16 : K), Root 3 (2 * v.1.val * v.2.val)

private abbrev Labels (K : Type*) [Field K] :=
  Pure K ⊕ Pure K ⊕ Both K ⊕ Both K ⊕ Mixed K

private def pureG {K : Type*} [Field K] (p : Pure K) : G K :=
  (0, 0, p.1.val, p.2.val, 0, 0, 0)

private def bothG {K : Type*} [Field K] (p : Both K) : G K :=
  let (a, c, r) := p
  (a.val, 0, c.val, r.val, 0, 3 * a.val ^ 2 * c.val / (2 * r.val), 0)

private def mixG {K : Type*} [Field K] (p : Mixed K) : G K :=
  (0, p.2.val, 0, p.1.1.val, 0, 0, p.1.2.val)

private def graph {K : Type*} [Field K] : Labels K → G K
  | .inl a => pureG a
  | .inr (.inl a) => swap (pureG a)
  | .inr (.inr (.inl a)) => bothG a
  | .inr (.inr (.inr (.inl a))) => swap (bothG a)
  | .inr (.inr (.inr (.inr a))) => mixG a

private abbrev nonsing (K : Type*) [Field K] : Prop :=
  (2 : K) ≠ 0 ∧ (3 : K) ≠ 0

private lemma consts {K : Type*} [Field K] (h : nonsing K) :
    (16 : K) ≠ 0 ∧ (48 : K) ≠ 0 ∧ (64 : K) ≠ 0 := by
  obtain ⟨a, b⟩ := h; have s : (16 : K) = 2 ^ 4 := by norm_num
  have t : (48 : K) = 3 * 2 ^ 4 := by norm_num
  have u : (64 : K) = 2 ^ 6 := by norm_num
  rw [s, t, u]; exact ⟨pow_ne_zero _ a, mul_ne_zero b (pow_ne_zero _ a), pow_ne_zero _ a⟩

private lemma non {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0) {d : K} (h : d ≠ 0)
    (r : Root n d) : r.val ≠ 0 := by
  intro z; have e := r.property
  rw [z, zero_pow hn] at e; exact h e.symm

private lemma rr {K : Type*} [Field K] (h : nonsing K) (g : Labels K) :
    relations (graph g) ∧ sparse (graph g) := by
  have ps (a : Pure K) : relations (pureG a) := by
    obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := a
    simp [pureG, relations, hc, hr]
  have bs (p : Both K) : relations (bothG p) := by
    obtain ⟨a, c, r⟩ := p
    have nz : 2 * r.val ≠ 0 :=
      mul_ne_zero h.1 (non (by decide) (neg_ne_zero.mpr (consts h).2.1) r)
    have den :
      2 * r.val * (3 * a.val ^ 2 * c.val / (2 * r.val)) = 3 * a.val ^ 2 * c.val := by
      rw [mul_comm (2 * r.val), div_mul_cancel₀ _ nz]
    have sq : (3 * a.val ^ 2 * c.val / (2 * r.val)) ^ 2 = 3 * a.val * c.val ^ 2 := by
      rw [div_pow]; apply (div_eq_iff (pow_ne_zero 2 nz)).mpr
      linear_combination
        (9 * a.val * c.val ^ 2) * a.property - (12 * a.val * c.val ^ 2) * r.property
    simp [bothG, relations, a.property, c.property, r.property, den, sq]; ring
  have ms (p : Mixed K) : relations (mixG p) := by
    obtain ⟨⟨⟨r, hr⟩, ⟨u, hu⟩⟩, ⟨b, hb⟩⟩ := p; simp [mixG, relations, hr, hu, hb]
  rcases g with p | p | p | p | p
  · exact ⟨ps _, Or.inl rfl⟩
  · exact ⟨(rev _).mpr (ps _), Or.inl rfl⟩
  · exact ⟨bs _, Or.inl rfl⟩
  · exact ⟨(rev _).mpr (bs _), Or.inl rfl⟩
  · exact ⟨ms _, Or.inr ⟨rfl, rfl⟩⟩

private lemma side {K : Type*} [Field K] (h : nonsing K) (a c r s t u : K)
    (e : relations (a, 0, c, r, s, t, u)) (rn : r ≠ 0) :
    (∃ p : Pure K, pureG p = (a, 0, c, r, s, t, u)) ∨
      ∃ p : Both K, bothG p = (a, 0, c, r, s, t, u) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e; dsimp at *
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero,
    zero_mul, add_zero] at e2 e3 e4 e5 e6
  have sz : s = 0 := by apply (mul_eq_zero.mp e2.symm).resolve_left (mul_ne_zero h.1 rn)
  subst s; rw [mul_zero, zero_mul, add_zero] at e4
  have uz : u = 0 := (mul_eq_zero.mp e4.symm).resolve_left (mul_ne_zero h.1 rn); subst u
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at e3 e5 e7
  have hc : c ^ 3 = -16 := by linear_combination e7
  by_cases az : a = 0
  · subst a; simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at e1
    have tz : t = 0 := by
      have z : t ^ 2 = 0 := by linear_combination -e5
      simpa using z
    subst t; exact Or.inl ⟨(⟨c, hc⟩, ⟨r, e1.symm⟩), rfl⟩
  · have cn : c ≠ 0 := fun z =>
      non (by decide : 3 ≠ 0) (neg_ne_zero.mpr (consts h).1) (⟨c, hc⟩ : Root 3 (-16 : K))
        z
    have aa : 3 * a * c ^ 2 * (a ^ 3 + 64) = 0 := by
      linear_combination
        -(3 * a ^ 2 * c + 2 * r * t) * e3 + (4 * r ^ 2) * e5 + (12 * a * c ^ 2) * e1
    have ha : a ^ 3 = -64 :=
      eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp aa).resolve_left
          (mul_ne_zero (mul_ne_zero h.2 az) (pow_ne_zero _ cn)))
    have hr : r ^ 2 = -48 := by linear_combination -e1 + ha
    right; refine ⟨(⟨a, ha⟩, ⟨c, hc⟩, ⟨r, hr⟩), ?_⟩; dsimp [bothG]
    have z : 3 * a ^ 2 * c / (2 * r) = t :=
      (div_eq_iff (mul_ne_zero h.1 rn)).mpr (by linear_combination e3)
    rw [z]

private lemma complete {K : Type*} [Field K] (h : nonsing K) (g : G K) (e : relations g)
    (sp : sparse g) : ∃ p : Labels K, graph p = g := by
  obtain ⟨a, b, c, r, s, t, u⟩ := g; rcases sp with bz | ⟨az, cz⟩
  · subst b; by_cases rn : r = 0
    · have un : u ≠ 0 := by
        intro uz; obtain ⟨v1, _, v3, v4, v5, _, v7⟩ := e
        simp only [rn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          zero_mul, zero_add, uz, zero_eq_mul, mul_eq_zero] at v1 v3 v4 v5 v7
        have an : a ≠ 0 := by rintro rfl; simp [(consts h).1] at v1
        have cn : c ≠ 0 := by rintro rfl; simp [(consts h).1] at v7
        have ns : s ≠ 0 := by
          intro z; rw [z, zero_pow (by decide : 2 ≠ 0)] at v3
          exact mul_ne_zero (mul_ne_zero h.2 (pow_ne_zero _ an)) cn v3
        have nt : t ≠ 0 := by
          intro z; rw [z, zero_pow (by decide : 2 ≠ 0)] at v5
          exact mul_ne_zero (mul_ne_zero h.2 an) (pow_ne_zero _ cn) v5
        exact (v4.resolve_right nt).elim h.1 ns
      have rv : relations (c, 0, a, u, t, s, r) := (rev _).mpr e
      rcases side h c a u t s r rv un with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨.inr (.inl p), congrArg swap hp⟩
      · exact ⟨.inr (.inr (.inr (.inl p))), congrArg swap hp⟩
    · rcases side h a c r s t u e rn with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨.inl p, hp⟩
      · exact ⟨.inr (.inr (.inl p)), hp⟩
  · subst a; subst c; obtain ⟨v1, v2, _, v4, _, v6, v7⟩ := e
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, zero_add] at v1 v2 v4 v6 v7
    have rn : r ≠ 0 := by rintro rfl; simp [(consts h).1] at v1
    have un : u ≠ 0 := by rintro rfl; simp [(consts h).1] at v7
    obtain rfl : s = 0 := (mul_eq_zero.mp v2.symm).resolve_left (mul_ne_zero h.1 rn)
    have tz : t = 0 := by by_contra! n; exact mul_ne_zero (mul_ne_zero h.1 n) un v6.symm
    subst t
    refine ⟨.inr (.inr (.inr (.inr ⟨(⟨r, v1.symm⟩, ⟨u, v7.symm⟩), ⟨b, ?_⟩⟩))), rfl⟩
    simpa using v4

private lemma graphInjective {K : Type*} [Field K] (h : nonsing K) :
    Function.Injective (graph (K := K)) := by
  have a (p : Root 3 (-16 : K)) : p.val ≠ 0 :=
    non (by decide) (neg_ne_zero.mpr (consts h).1) p
  have b (p : Root 3 (-64 : K)) : p.val ≠ 0 :=
    non (by decide) (neg_ne_zero.mpr (consts h).2.2) p
  have r (p : Root 2 (16 : K)) : p.val ≠ 0 := non (by decide) (consts h).1 p
  have u (p : Root 2 (-48 : K)) : p.val ≠ 0 :=
    non (by decide) (neg_ne_zero.mpr (consts h).2.1) p
  have m (p : Mixed K) : p.2.val ≠ 0 :=
    non (by decide) (mul_ne_zero (mul_ne_zero h.1 (r _)) (r _)) p.2
  rintro (p | p | p | p | p) (q | q | q | q | q) z
  · have eq (i : G K → K) : i (graph _) = i (graph _) := congrArg i z
    have h2 : p.1.val = q.1.val := eq (fun v => v.2.2.1)
    have h3 : p.2.val = q.2.val := eq (fun v => v.2.2.2.1)
    obtain rfl : p = q := Prod.ext (Subtype.ext h2) (Subtype.ext h3); rfl
  · exfalso; apply a q.1; exact congrArg (fun v : G K => v.1) z.symm
  · exfalso; apply b q.1; exact congrArg (fun v : G K => v.1) z.symm
  · exfalso; apply a q.2.1; exact congrArg (fun v : G K => v.1) z.symm
  · exfalso; apply m q; exact congrArg (fun v : G K => v.2.1) z.symm
  · exfalso; apply a p.1; exact congrArg (fun v : G K => v.1) z
  · have eq (i : G K → K) : i (graph _) = i (graph _) := congrArg i z
    have h0 : p.1.val = q.1.val := eq (fun v => v.1)
    have h4 : p.2.val = q.2.val := eq (fun v => v.2.2.2.2.2.2)
    obtain rfl : p = q := Prod.ext (Subtype.ext h0) (Subtype.ext h4); rfl
  · exfalso; apply a q.2.1; exact congrArg (fun v : G K => v.2.2.1) z.symm
  · exfalso; apply b q.1; exact congrArg (fun v : G K => v.2.2.1) z.symm
  · exfalso; apply a p.1; exact congrArg (fun v : G K => v.1) z
  · exfalso; apply b p.1; exact congrArg (fun v : G K => v.1) z
  · exfalso; apply a p.2.1; exact congrArg (fun v : G K => v.2.2.1) z
  · have eq (i : G K → K) : i (graph _) = i (graph _) := congrArg i z
    have h0 : p.1.val = q.1.val := eq (fun v => v.1)
    have h2 : p.2.1.val = q.2.1.val := eq (fun v => v.2.2.1)
    have h3 : p.2.2.val = q.2.2.val := eq (fun v => v.2.2.2.1)
    obtain rfl : p = q :=
      Prod.ext (Subtype.ext h0) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
    rfl
  · exfalso; apply u p.2.2; exact congrArg (fun v : G K => v.2.2.2.1) z
  · exfalso; apply b p.1; exact congrArg (fun v : G K => v.1) z
  · exfalso; apply a p.2.1; exact congrArg (fun v : G K => v.1) z
  · exfalso; apply b p.1; exact congrArg (fun v : G K => v.2.2.1) z
  · exfalso; apply u q.2.2; exact congrArg (fun v : G K => v.2.2.2.1) z.symm
  · have eq (i : G K → K) : i (graph _) = i (graph _) := congrArg i z
    have h0 : p.2.1.val = q.2.1.val := eq (fun v => v.1)
    have h2 : p.1.val = q.1.val := eq (fun v => v.2.2.1)
    have h4 : p.2.2.val = q.2.2.val := eq (fun v => v.2.2.2.2.2.2)
    obtain rfl : p = q :=
      Prod.ext (Subtype.ext h2) (Prod.ext (Subtype.ext h0) (Subtype.ext h4))
    rfl
  · exfalso; apply a p.2.1; exact congrArg (fun v : G K => v.1) z
  · exfalso; apply m p; exact congrArg (fun v : G K => v.2.1) z
  · exfalso; apply a q.1; exact congrArg (fun v : G K => v.1) z.symm
  · exfalso; apply b q.1; exact congrArg (fun v : G K => v.1) z.symm
  · exfalso; apply a q.2.1; exact congrArg (fun v : G K => v.1) z.symm
  · have eq (i : G K → K) : i (graph _) = i (graph _) := congrArg i z
    have h1 : p.snd.val = q.snd.val := eq (fun v => v.2.1)
    have h3 : p.fst.1.val = q.fst.1.val := eq (fun v => v.2.2.2.1)
    have h4 : p.fst.2.val = q.fst.2.val := eq (fun v => v.2.2.2.2.2.2)
    have e : p.fst = q.fst := Prod.ext (Subtype.ext h3) (Subtype.ext h4)
    have f : p = q :=
      Sigma.ext e ((Subtype.heq_iff_coe_eq (fun x => by rw [h3, h4])).mpr h1)
    rw [f]

private abbrev U (K : Type*) [Field K] :=
  Root 3 (1 : K)

private abbrev T (K : Type*) [Field K] :=
  Root 3 (2 : K)

private def scaled {K : Type*} [Field K] {n : ℕ} {c d : K} (s : K) (hs : s ≠ 0)
    (e : s ^ n * c = d) : Root n c ≃ Root n d
    where
  toFun u := ⟨s * u.val, by rw [mul_pow, u.property, e]⟩
  invFun
    u :=
    ⟨u.val / s, by
      rw [div_pow, u.property]; apply (div_eq_iff (pow_ne_zero _ hs)).mpr
      rw [← e, mul_comm]⟩
  left_inv u := Subtype.ext (mul_div_cancel_left₀ _ hs)
  right_inv u := Subtype.ext (mul_div_cancel₀ _ hs)

private def signs {K : Type*} [Field K] [DecidableEq K] (h : nonsing K) :
    Bool ≃ Root 2 (16 : K)
    where
  toFun b := ⟨if b then 4 else -4, by cases b <;> norm_num⟩
  invFun p := decide (p.val = 4)
  left_inv
    b := by
    have v : (-4 : K) ≠ 4 := by intro e; apply (pow_ne_zero 3 h.1); linear_combination -e
    cases b <;> simp [v]
  right_inv
    p := by
    apply Subtype.ext; dsimp; by_cases e : p.val = 4
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
      have z : (p.val - 4) * (p.val + 4) = 0 := by linear_combination p.property
      exact
        (eq_neg_of_add_eq_zero_left
            ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr e))).symm

private lemma eight {K : Type*} [Field K] (h : nonsing K) : (8 : K) ≠ 0 := by
  rw [show (8 : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h.1

private def twist {K : Type*} [Field K] (h : nonsing K)
    (p : Root 2 (16 : K) × Root 2 (16 : K)) : T K ≃ Root 3 (2 * p.1.val * p.2.val)
    where
  toFun
    x :=
    ⟨p.1.val * p.2.val * x.val ^ 2 / 8, by
      rw [div_pow]; apply (div_eq_iff (pow_ne_zero _ (eight h))).mpr
      rw [mul_pow, mul_pow, show (x.val ^ 2) ^ 3 = (x.val ^ 3) ^ 2 by ring, x.property,
        show p.1.val ^ 3 = p.1.val ^ 2 * p.1.val by ring,
        show p.2.val ^ 3 = p.2.val ^ 2 * p.2.val by
      ring, p.1.property, p.2.property]
      ring⟩
  invFun
    y :=
    ⟨y.val ^ 2 / 8, by
      rw [div_pow]; apply (div_eq_iff (pow_ne_zero _ (eight h))).mpr
      rw [show (y.val ^ 2) ^ 3 = (y.val ^ 3) ^ 2 by ring, y.property, mul_pow, mul_pow,
        p.1.property, p.2.property]
      ring⟩
  left_inv
    u := by
    apply Subtype.ext; dsimp
    rw [div_eq_iff (eight h), div_pow, div_eq_iff (pow_ne_zero _ (eight h)), mul_pow,
      mul_pow, p.1.property, p.2.property,
      show (u.val ^ 2) ^ 2 = u.val ^ 3 * u.val by
    ring, u.property]
    ring
  right_inv
    u := by
    apply Subtype.ext; dsimp
    rw [div_eq_iff (eight h), div_pow, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero _ (eight h)),
      show (u.val ^ 2) ^ 2 = u.val ^ 3 * u.val by
    ring, u.property]
    linear_combination
      (2 * p.2.val ^ 2 * u.val) * p.1.property + (32 * u.val) * p.2.property

private def discrRoot {K : Type*} [Field K] (h : nonsing K) :
    { u : U K // u.val ≠ 1 } ≃ Root 2 (-48 : K)
    where
  toFun
    x :=
    ⟨4 * (2 * x.val.val + 1),
      by
      have v : (x.val.val - 1) * (x.val.val ^ 2 + x.val.val + 1) = 0 := by
        linear_combination x.val.property
      have z := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr x.property)
      linear_combination 64 * z⟩
  invFun
    r := by
    let v : K := (r.val - 4) / 8; have n := eight h
    have z : v ^ 2 + v + 1 = 0 := by dsimp [v]; field_simp; linear_combination r.property
    exact
      ⟨⟨v, by linear_combination (v - 1) * z⟩, by
        intro e; change v = 1 at e; rw [e] at z
        apply h.2; linear_combination z⟩
  left_inv v := by apply Subtype.ext; apply Subtype.ext; dsimp; field_simp [eight h]; ring
  right_inv v := by apply Subtype.ext; dsimp; field_simp [eight h]; ring

private instance instFiniteGraphRoot {K : Type*} [Field K] {n : ℕ} [NeZero n] (c : K) :
    Finite (Root n c) :=
  Finite.of_equiv (↥(Polynomial.nthRootsFinset n c))
    (Equiv.subtypeEquivRight
      (fun _ => Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero (NeZero.ne n)) _))

private lemma oneRootUnity {K : Type*} [Field K] :
    Nat.card (U K) = Nat.card (rootsOfUnity 3 K) := by
  exact
    (Nat.card_congr
        ((rootsOfUnityEquivNthRoots K 3).trans
          (Equiv.subtypeEquivRight
            (fun _ => Polynomial.mem_nthRoots (by decide : 0 < 3))))).symm

private lemma cubeCard {K : Type*} [Field K] (c : K) (h : c ≠ 0)
    (z : ∃ x : K, x ^ 3 = c) : Nat.card (Root 3 c) = Nat.card (U K) := by
  obtain ⟨r, e⟩ := z
  have n : r ≠ 0 := by intro a; rw [a, zero_pow (by decide : 3 ≠ 0)] at e; exact h e.symm
  exact (Nat.card_congr (scaled (c := (1 : K)) r n (by simpa using e))).symm

private lemma cubU {K : Type*} [Field K] [Fintype K] (H : Fintype.card K % 3 = 1) :
    Nat.card (U K) = 3 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let k : ℕ := Nat.card Kˣ / 3; have q := Fintype.one_lt_card (α := K)
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hu
  have eq : Nat.card Kˣ = 3 * k := by
    dsimp [k]
    rw [Nat.card_units, Nat.card_eq_fintype_card]; omega
  have z : 0 < k := by rw [Nat.card_units, Nat.card_eq_fintype_card] at eq; omega
  have pr : IsPrimitiveRoot (u ^ k) 3 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_pow, hu, ← Nat.card_eq_fintype_card, ← Nat.card_units, eq,
      Nat.gcd_mul_left_left, Nat.mul_div_cancel _ z]
  rw [oneRootUnity, pr.card_rootsOfUnity']

private lemma cubeSurj {K : Type*} [Field K] [Fintype K] (h : Fintype.card K % 3 = 2) :
    Function.Bijective (fun x : K => x ^ 3) := by
  classical
  have c : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr _).symm; omega
  let e : Kˣ ≃ Kˣ := powCoprime c; constructor
  · intro x y h; by_cases z : x = 0
    · subst x
      exact ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using h.symm)).symm
    · have f : y ≠ 0 := by rintro rfl; simp [z] at h
      have eq : Units.mk0 x z = Units.mk0 y f :=
        e.injective (by apply Units.ext; exact h)
      exact congrArg Units.val eq
  · intro y; by_cases z : y = 0
    · subst y; exact ⟨0, by norm_num⟩
    · obtain ⟨u, a⟩ := e.surjective (Units.mk0 y z); exact ⟨u, congrArg Units.val a⟩

private lemma pieces {K : Type*} [Field K] (h : nonsing K) :
    let a := Nat.card (U K)
    let b := Nat.card (T K)
    Nat.card (Pure K) = 2 * b ∧
      Nat.card (Both K) = a * b * (a - 1) ∧ Nat.card (Mixed K) = 4 * b := by
  classical
  intro a b
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero _ h.1
  have sign : Nat.card (Root 2 (16 : K)) = 2 :=
    (Nat.card_congr (signs h).symm).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])
  have ca : Nat.card (Root 3 (-64 : K)) = a :=
    Nat.card_congr
      (scaled (-4 : K) (neg_ne_zero.mpr four)
          (show (-4 : K) ^ 3 * 1 = -64 by norm_num)).symm
  have cc : Nat.card (Root 3 (-16 : K)) = b :=
    Nat.card_congr
      (scaled (-2 : K) (neg_ne_zero.mpr h.1)
          (show (-2 : K) ^ 3 * 2 = -16 by norm_num)).symm
  let instCubeFintype : Fintype (U K) := Fintype.ofFinite _; let o : U K := ⟨1, by simp⟩
  have sing : Nat.card { v : U K // v.val = 1 } = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩,
        ⟨o, rfl⟩⟩
  have dd : Nat.card (Root 2 (-48 : K)) = a - 1 := by
    rw [← Nat.card_congr (discrRoot h), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun v : U K => v.val = 1), ←
      Nat.card_eq_fintype_card (α := { v : U K // v.val = 1 }), sing]
    rw [← Nat.card_eq_fintype_card]
  have a1 : Nat.card (Pure K) = 2 * b := by rw [Nat.card_prod, cc, sign, mul_comm]
  have a2 : Nat.card (Both K) = a * b * (a - 1) := by
    rw [Nat.card_prod, Nat.card_prod, ca, cc, dd, mul_assoc]
  refine ⟨a1, a2, ?_⟩; let instSigns : Fintype (Root 2 (16 : K)) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have W (x : Root 2 (16 : K) × Root 2 (16 : K)) :
    Nat.card (Root 3 (2 * x.1.val * x.2.val)) = b := Nat.card_congr (twist h x).symm
  simp only [W, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_prod, sign, smul_eq_mul]

private lemma size {K : Type*} [Field K] (h : nonsing K) :
    Nat.card { g : G K // relations g ∧ sparse g } =
      2 * Nat.card (Pure K) + 2 * Nat.card (Both K) + Nat.card (Mixed K) := by
  have fin : Finite (Mixed K) := by dsimp [Mixed]; infer_instance
  let f : Labels K → { g : G K // relations g ∧ sparse g } := fun x => ⟨graph x, rr h x⟩
  have eq :=
    Nat.card_eq_of_bijective f
      ⟨fun _ _ e => graphInjective h (congrArg Subtype.val e), fun ⟨g, e, s⟩ => by
        obtain ⟨p, z⟩ := complete h g e s; exact ⟨p, Subtype.ext z⟩⟩
  rw [← eq]; simp only [Labels, Nat.card_sum]; ring

private def Q {K : Type*} [Field K] (g : G K) (x y : K) : K :=
  let (a, b, c, _, _, _, _) := g
  a * x ^ 2 + b * x * y + c * y ^ 2

private def C {K : Type*} [Field K] (g : G K) (x y : K) : K :=
  let (_, _, _, r, s, t, u) := g
  r * x ^ 3 + s * x ^ 2 * y + t * x * y ^ 2 + u * y ^ 3

private lemma curve {K : Type*} [Field K] (g : G K) (h : relations g) (x y : K) :
    (C g x y) ^ 2 = (Q g x y) ^ 3 + 16 * x ^ 6 + 16 * y ^ 6 := by
  obtain ⟨a, b, c, r, s, t, u⟩ := g; obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  dsimp [Q, C]
  linear_combination
    -x ^ 6 * e1 - x ^ 5 * y * e2 - x ^ 4 * y ^ 2 * e3 - x ^ 3 * y ^ 3 * e4 -
          x ^ 2 * y ^ 4 * e5 -
        x * y ^ 5 * e6 -
      y ^ 6 * e7

private lemma ctotal {K : Type*} [Field K] (h : nonsing K) :
    Nat.card { g : G K // relations g ∧ sparse g } =
      8 * Nat.card (T K) + 2 * Nat.card (U K) * Nat.card (T K) * (Nat.card (U K) - 1) :=
  by have p := pieces h; rw [size h, p.1, p.2.1, p.2.2]; ring

private lemma closed {K : Type*} [Field K] [IsAlgClosed K] (h : nonsing K) :
    Nat.card (U K) = 3 ∧ Nat.card (T K) = 3 := by
  obtain ⟨r, er⟩ := IsAlgClosed.exists_pow_nat_eq (-48 : K) (by decide : 0 < 2)
  let v := { u : U K // u.val ≠ 1 }; let z : v := (discrRoot h).symm ⟨r, er⟩
  have pr : IsPrimitiveRoot z.val.val 3 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rcases
      (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one z.val.property) with
      a | a
    · exact False.elim (z.property (orderOf_eq_one_iff.mp a))
    · exact a
  have a : Nat.card (U K) = 3 := (oneRootUnity).trans pr.card_rootsOfUnity
  exact
    ⟨a, (cubeCard 2 h.1 (IsAlgClosed.exists_pow_nat_eq 2 (by decide : 0 < 3))).trans a⟩

private lemma finiteCase {K : Type*} [Field K] [Fintype K] (h : nonsing K) :
    (Fintype.card K % 3 = 2 → Nat.card { g : G K // relations g ∧ sparse g } = 8) ∧
      (Fintype.card K % 3 = 1 →
        (let _ := Classical.propDecidable
        if ∃ x : K, x ^ 3 = 2 then Nat.card { g : G K // relations g ∧ sparse g } = 60
        else Nat.card { g : G K // relations g ∧ sparse g } = 0)) := by
  classical
  constructor
  · intro q; have c := cubeSurj q
    have one (d : K) : Nat.card (Root 3 d) = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      obtain ⟨r, e⟩ := c.surjective d
      exact
        ⟨⟨fun x y => Subtype.ext (c.injective (x.property.trans y.property.symm))⟩,
          ⟨r, e⟩⟩
    rw [ctotal h, one, one]
  · intro q; have a := cubU q; split_ifs with e
    · rw [ctotal h, cubeCard _ h.1 e, a]
    · have empty : IsEmpty (T K) := ⟨fun u => e ⟨u.val, u.property⟩⟩
      rw [ctotal h, Nat.card_of_isEmpty (α := T K)]; simp

private lemma incidence {K : Type*} [Field K] (g f : G K) (x y : K) :
    (Q g x y = Q f x y ∧ C g x y = C f x y) ↔
      let (a, b, c, r, s, t, u) := g
      let (A, B, D, R, S, T, U) := f
      (a - A) * x ^ 2 + (b - B) * x * y + (c - D) * y ^ 2 = 0 ∧
        (r - R) * x ^ 3 + (s - S) * x ^ 2 * y + (t - T) * x * y ^ 2 + (u - U) * y ^ 3 =
          0 := by
  obtain ⟨a, b, c, r, s, t, u⟩ := g; obtain ⟨A, B, D, R, S, T, U⟩ := f; dsimp [Q, C]
  constructor <;> rintro ⟨e, v⟩ <;>
    exact ⟨by linear_combination e, by linear_combination v⟩

/-- **Sparse exceptional graphs on a degree-one sextic.**
On $w^2=z^3+16x^6+16y^6$ in characteristics other than two and three,
write $z=Q=ax^2+bxy+cy^2$ and $w=C=rx^3+sx^2y+txy^2+uy^3$. The
exceptional-curve criterion identifies these graphs with exceptional curves
when $C^2=Q^3+16x^6+16y^6$ as a binary-form identity. Require $b=0$ or
$a=c=0$. Over an algebraic closure there are $60$ such graphs. Twelve have
$(Q,C)=(cy^2,rx^3)$ or its coordinate exchange, with $c^3=-16$, $r^2=16$.
Thirty-six have $(Q,C)=(ax^2+cy^2,rx^3+txy^2)$ or its exchange, with
$a^3=-64$, $c^3=-16$, $r^2=-48$, $2rt=3a^2c$. The remaining twelve have
$(Q,C)=(bxy,rx^3+uy^3)$, with $r^2=u^2=16$, $b^3=2ru$.

Each graph meets the fiber over $[x:y]$ at $[x:y:Q(x,y):C(x,y)]$.
Two meet over the same base point exactly where their quadratic and cubic
differences both vanish. Over $[1:0]$ this means both $a=a'$ and $r=r'$.
Thus each $(0,\pm4)$ there is incident with nine graphs: three axial and
six mixed. Each $(a,0)$ with $a^3=-16$ is on eight: two axial and six
of the exchanged two-term form. Each $(a,r)$ with $a^3=-64$, $r^2=-48$
is on three, one for each $c^3=-16$. These are incidences of exceptional
curves on the surface, not a count of its points. Over $\mathbf F_q$, the
number of rational graphs is $8$ for $q=2\pmod3$; for $q=1\pmod3$ it is
$60$ if two is a cube and zero otherwise.

Source: A. Várilly-Alvarado, [Arithmetic of del Pezzo surfaces](https://math.rice.edu/~av15/Files/LeidenLectures.pdf#page=17),
Theorem 3.10 and its coefficient equations, pp. 16–17. The criterion is
from the notes. The sparse classification and its incidences are derived. -/
public theorem sparse_exceptional_graphs_of_the_sixteen_sixteen_sextic (K : Type*)
    [Field K] (hn : (2 : K) ≠ 0 ∧ (3 : K) ≠ 0) :
    let G := K × K × K × K × K × K × K
    let good (g : G) :=
      let (a, b, c, r, s, t, u) := g
      (b = 0 ∨ a = 0 ∧ c = 0) ∧
        (a ^ 3 + 16 = r ^ 2 ∧
          3 * a ^ 2 * b = 2 * r * s ∧
            3 * a ^ 2 * c + 3 * a * b ^ 2 = 2 * r * t + s ^ 2 ∧
              6 * a * b * c + b ^ 3 = 2 * r * u + 2 * s * t ∧
                3 * a * c ^ 2 + 3 * b ^ 2 * c = 2 * s * u + t ^ 2 ∧
                  3 * b * c ^ 2 = 2 * t * u ∧ c ^ 3 + 16 = u ^ 2)
    let q (g : G) (x y : K) :=
      let (a, b, c, _, _, _, _) := g
      a * x ^ 2 + b * x * y + c * y ^ 2
    let w (g : G) (x y : K) :=
      let (_, _, _, r, s, t, u) := g
      r * x ^ 3 + s * x ^ 2 * y + t * x * y ^ 2 + u * y ^ 3
    let pure (g : G) := ∃ c r : K, c ^ 3 = -16 ∧ r ^ 2 = 16 ∧ g = (0, 0, c, r, 0, 0, 0)
    let both (g : G) :=
      ∃ a c r : K,
        a ^ 3 = -64 ∧
          c ^ 3 = -16 ∧ r ^ 2 = -48 ∧ g = (a, 0, c, r, 0, 3 * a ^ 2 * c / (2 * r), 0)
    let mixed (g : G) :=
      ∃ r u b : K,
        r ^ 2 = 16 ∧ u ^ 2 = 16 ∧ b ^ 3 = 2 * r * u ∧ g = (0, b, 0, r, 0, 0, u)
    let rev (g : G) :=
      let (a, b, c, r, s, t, u) := g
      (c, b, a, u, t, s, r)
    (∀ g : G, good g ↔ pure g ∨ pure (rev g) ∨ both g ∨ both (rev g) ∨ mixed g) ∧
      (∀ g : G,
          good g → ∀ x y : K, (w g x y) ^ 2 = (q g x y) ^ 3 + 16 * x ^ 6 + 16 * y ^ 6) ∧
        (∀ g f : G,
            ∀ x y : K,
              (q g x y = q f x y ∧ w g x y = w f x y) ↔
                let (a, b, c, r, s, t, u) := g
                let (A, B, D, R, S, T, U) := f
                (a - A) * x ^ 2 + (b - B) * x * y + (c - D) * y ^ 2 = 0 ∧
                  (r - R) * x ^ 3 + (s - S) * x ^ 2 * y + (t - T) * x * y ^ 2 +
                      (u - U) * y ^ 3 =
                    0) ∧
          (let N := Nat.card { g : G // good g }
          (∀ [IsAlgClosed K], N = 60) ∧
            (∀ [Fintype K],
              (Fintype.card K % 3 = 2 → N = 8) ∧
                (Fintype.card K % 3 = 1 →
                  ((∃ x : K, x ^ 3 = 2) → N = 60) ∧ ((¬∃ x : K, x ^ 3 = 2) → N = 0)))) := by
  classical
  intro G good q w pure both mixed rev
  have e (g : G) : good g ↔ relations g ∧ sparse g := by
    obtain ⟨a, b, c, r, s, t, u⟩ := g; exact and_comm
  have flipped (g : G) : swap (swap g) = g := by obtain ⟨a, b, c, r, s, t, u⟩ := g; rfl
  refine ⟨?_, fun g h => curve g ((e g).mp h).1, incidence, ?_⟩
  · intro g; rw [e]; constructor
    · rintro ⟨a, b⟩; obtain ⟨p, rfl⟩ := complete hn g a b; rcases p with p | p | p | p | p
      · exact Or.inl ⟨_, _, p.1.property, p.2.property, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, p.1.property, p.2.property, rfl⟩)
      · exact
          Or.inr
            (Or.inr (Or.inl ⟨_, _, _, p.1.property, p.2.1.property, p.2.2.property, rfl⟩))
      · exact
          Or.inr
            (Or.inr
              (Or.inr
                (Or.inl ⟨_, _, _, p.1.property, p.2.1.property, p.2.2.property, rfl⟩)))
      · exact
          Or.inr
            (Or.inr
              (Or.inr
                (Or.inr ⟨_, _, _, p.1.1.property, p.1.2.property, p.2.property, rfl⟩)))
    · rintro
        (⟨c, r, ec, er, v⟩ | ⟨c, r, ec, er, v⟩ | ⟨a, c, r, ea, ec, er, v⟩ |
            ⟨a, c, r, ea, ec, er, v⟩ | ⟨r, u, b, er, eu, eb, v⟩)
      · rw [v]; exact rr hn (.inl (⟨c, ec⟩, ⟨r, er⟩))
      · change swap g = _ at v; rw [← flipped g, v]
        exact rr hn (.inr (.inl (⟨c, ec⟩, ⟨r, er⟩)))
      · rw [v]; exact rr hn (.inr (.inr (.inl (⟨a, ea⟩, ⟨c, ec⟩, ⟨r, er⟩))))
      · change swap g = _ at v; rw [← flipped g, v]
        exact rr hn (.inr (.inr (.inr (.inl (⟨a, ea⟩, ⟨c, ec⟩, ⟨r, er⟩)))))
      · rw [v]; exact rr hn (.inr (.inr (.inr (.inr ⟨(⟨r, er⟩, ⟨u, eu⟩), ⟨b, eb⟩⟩))))
  · intro N
    have ce : N = Nat.card { g : G // relations g ∧ sparse g } :=
      Nat.card_congr (Equiv.subtypeEquivRight e)
    rw [ce]; constructor
    · intro _; obtain ⟨a, b⟩ := closed hn; rw [ctotal hn, a, b]
    · intro _; obtain ⟨a, b⟩ := finiteCase hn
      refine
        ⟨a, fun z => ⟨fun r => by simpa [r] using b z, fun r => by simpa [r] using b z⟩⟩


end SparseExceptional
