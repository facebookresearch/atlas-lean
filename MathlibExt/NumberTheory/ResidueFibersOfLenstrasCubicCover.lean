/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Parity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib

/-! # Arithmetic fibers of an integral cubic -/
namespace MetaMathlibExt
namespace LenstraCubic
noncomputable section
open Finset
private def pol {A : Type*} [CommRing A] (x : A) :=
  x ^ 3 + 2 * x ^ 2 - 15 * x

private def der {A : Type*} [CommRing A] (x : A) :=
  3 * x ^ 2 + 4 * x - 15

private def dif {A : Type*} [CommRing A] (x y : A) :=
  x ^ 2 + x * y + y ^ 2 + 2 * (x + y) - 15

private lemma diff {A : Type*} [CommRing A] (x y : A) : pol x - pol y = (x - y) * dif x y :=
  by dsimp [pol, dif]; ring

private abbrev F (p : ℕ) :=
  ZMod p

private def pre {A : Type*} [Fintype A] [CommRing A] [DecidableEq A] (b : A) : Finset A :=
  univ.filter (fun x ↦ pol x = b)

private def cnt {A : Type*} [Fintype A] [CommRing A] [DecidableEq A] (b : A) : ℕ :=
  (pre b).card

private def freq (p j : ℕ) [NeZero p] : ℕ :=
  (univ.filter (fun b : F p ↦ cnt b = j)).card

private def crit {K : Type*} [Field K] (s : Bool) : K :=
  if s then -3 else 5 / 3

private lemma nzs {p : ℕ} [fp : Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) :
    (2 : F p) ≠ 0 ∧ (3 : F p) ≠ 0 ∧ (7 : F p) ≠ 0 := by
  have N (k : ℕ) (H : Nat.Prime k) (K : p ≠ k) : (k : F p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff];
    exact fun h ↦ K ((Nat.prime_dvd_prime_iff_eq fp.out H).mp h)
  exact ⟨N 2 (by decide) (by omega), N 3 (by decide) (by omega), N 7 (by decide) S⟩

private lemma critLaw {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0)
    (h₇ : (7 : K) ≠ 0) :
    let a := crit (K := K) true;
    let b := crit (K := K) false;
    pol a ≠ pol b ∧
      a ≠ b ∧
        (∀ x : K, der x = 0 ↔ x = a ∨ x = b) ∧ ∀ s : Bool, (3 * crit (K := K) s + 2) ≠ 0 := by
  intro a b;
  have sep : pol a ≠ pol b := by
    dsimp [a, b, crit, pol]; intro eq; field_simp at eq;
    have bad : (2 : K) ^ 2 * 7 ^ 3 = 0 := by linear_combination eq
    exact (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₇)) bad
  refine ⟨sep, fun h ↦ sep (congrArg pol h), ?_, ?_⟩
  · intro x; change der x = 0 ↔ x = (-3 : K) ∨ x = 5 / 3; rw [eq_div_iff h₃];
    have A : der x = (x + 3) * (3 * x - 5) := by unfold der; ring
    rw [A, mul_eq_zero];
    constructor <;> rintro (h | h) <;>
      first
      | left; linear_combination h
      | right; linear_combination h
  · intro s; cases s <;> dsimp [crit]; · field_simp; intro h; apply h₇; linear_combination h
    intro h; apply h₇; linear_combination -h

private lemma sameFiber {K : Type*} [Field K] {a b : K} (N : a ≠ b) (H : pol a = pol b) :
    dif a b = 0 := by
  have Q := diff a b; rw [H, sub_self, eq_comm, mul_eq_zero] at Q;
  exact Q.resolve_left (sub_ne_zero.mpr N)

private lemma three {K : Type*} [Field K] {a b : K} (N : a ≠ b) (H : pol a = pol b) (x : K) :
    pol x = pol a ↔ x = a ∨ x = b ∨ x = -2 - a - b := by
  have S := sameFiber N H;
  have A : pol x - pol a = (x - a) * (x - b) * (x + 2 + a + b) := by
    dsimp [pol, dif] at *;
    linear_combination (x - a) * S
  rw [← sub_eq_zero, A, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]; rw [or_assoc];
  apply or_congr_right; apply or_congr_right; constructor <;> intro h <;> linear_combination h

private lemma atCrit {K : Type*} [Field K] {c : K} (H : der c = 0) (x : K) :
    pol x = pol c ↔ x = c ∨ x = -2 - 2 * c := by
  have A : pol x - pol c = (x - c) ^ 2 * (x + 2 + 2 * c) := by
    dsimp [pol, der] at *;
    linear_combination (x - c) * H
  rw [← sub_eq_zero, A, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; apply or_congr_right;
  constructor <;> intro h <;> linear_combination h

private lemma cardBound {K : Type*} [Field K] [Fintype K] [DecidableEq K] (u : K) :
    cnt u ≤ 3 := by
  classical
  by_contra! T; obtain ⟨a, A, b, B, N⟩ := Finset.one_lt_card.mp (by change 1 < cnt u; omega);
  obtain A : pol a = u := (mem_filter.mp A).2; obtain B : pol b = u := (mem_filter.mp B).2;
  have F : pre u ⊆ {a, b, -2 - a - b} := by
    intro x h;
    simpa [Finset.mem_insert, Finset.mem_singleton] using
      (three N (A.trans B.symm) x).mp ((mem_filter.mp h).2.trans A.symm)
  have Q := card_le_card F; have J := card_insert_le a ({b, -2 - a - b} : Finset K);
  have V := card_insert_le b ({-2 - a - b} : Finset K); simp only [card_singleton] at V;
  dsimp only [cnt] at T; omega

private lemma twoFib {p : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) (u : F p) :
    cnt u = 2 ↔ u = pol (crit true) ∨ u = pol (crit false) := by
  classical
  obtain ⟨N2, N3, N7⟩ := nzs P S; obtain ⟨_, _, derEq, simple⟩ := critLaw N2 N3 N7;
  constructor
  · intro T; obtain ⟨a, b, N, E⟩ := Finset.card_eq_two.mp T;
    have A : pol a = u :=
      ((show a ∈ pre u ↔ _ from mem_filter).mp (E ▸ (mem_insert_self ..))).2;
    have B : pol b = u :=
      ((show b ∈ pre u ↔ _ from mem_filter).mp
          (E ▸ (mem_insert_of_mem (mem_singleton_self _)))).2;
    let c := -2 - a - b;
    have C : pol c = u := ((three N (A.trans B.symm) c).mpr (Or.inr (Or.inr rfl))).trans A;
    have M : c ∈ pre u := mem_filter.mpr ⟨mem_univ _, C⟩;
    rw [E, mem_insert, mem_singleton] at M; have Q := sameFiber N (A.trans B.symm);
    dsimp [dif, c] at *
    rcases M with M | M
    · have Z : der a = 0 := by dsimp [der]; linear_combination Q + (b - a) * M
      rcases (derEq a).mp Z with h | h <;> subst a <;>
        first
        | exact Or.inl A.symm
        | exact Or.inr A.symm
    · have Z : der b = 0 := by dsimp [der]; linear_combination Q + (a - b) * M
      rcases (derEq b).mp Z with h | h <;> subst b <;>
        first
        | exact Or.inl B.symm
        | exact Or.inr B.symm
  · have T (s : Bool) : cnt (pol (crit (K := F p) s)) = 2 := by
      let c := crit (K := F p) s;
      have D : der c = 0 := (derEq c).mpr (by cases s <;> simp [c]);
      have Z : c ≠ -2 - 2 * c := fun h ↦ simple s (by dsimp [c] at h; linear_combination h);
      apply Finset.card_eq_two.mpr; use c, -2 - 2 * c, Z; ext x;
      simp only [pre, mem_filter, mem_univ, true_and, mem_insert, mem_singleton];
      exact atCrit D x
    rintro (rfl | rfl) <;> exact T _

private def conic {K : Type*} [Field K] :=
  { z : K × K // z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = 7 * (z.1 + z.2) }

private def quad {K : Type*} [Field K] (t : K) :=
  1 + t + t ^ 2

private abbrev slopes {K : Type*} [Field K] :=
  { t : K // t ≠ -1 ∧ quad t ≠ 0 }

private def conicEquiv {K : Type*} [Field K] (N : (7 : K) ≠ 0) :
    Bool ⊕ slopes (K := K) ≃ conic (K := K) := by
  classical
  let x (t : K) := 7 * (1 + t) / quad t;
  let f : Bool ⊕ slopes (K := K) → conic (K := K) :=
    Sum.elim (fun b ↦ ⟨(0, if b then 7 else 0), by cases b <;> norm_num⟩)
      (fun t ↦
        ⟨(x t.val, t.val * x t.val), by
          dsimp [x];
          field_simp [t.prop.2]; dsimp [quad]⟩)
  have pos (t : slopes (K := K)) : x t.val ≠ 0 :=
    div_ne_zero (mul_ne_zero N (by intro h; apply t.prop.1; linear_combination h)) t.prop.2
  apply Equiv.ofBijective f; constructor
  · rintro (a | a) (b | b) H
    · have Q := congrArg (fun z : conic (K := K) ↦ z.val.2) H;
      change (if a then (7 : K) else 0) = (if b then 7 else 0) at Q; cases a <;> cases b
      · rfl
      · exact False.elim (N Q.symm)
      · exact False.elim (N Q)
      · rfl
    · exact False.elim (pos b (congrArg (fun z : conic (K := K) ↦ z.val.1) H.symm))
    · exact False.elim (pos a (congrArg (fun z : conic (K := K) ↦ z.val.1) H))
    · have A := congrArg (fun z : conic (K := K) ↦ z.val.1) H;
      have B := congrArg (fun z : conic (K := K) ↦ z.val.2) H; change x a.val = x b.val at A;
      change a.val * x a.val = b.val * x b.val at B; rw [A] at B;
      exact congrArg Sum.inr (Subtype.ext (mul_right_cancel₀ (pos b) B))
  · rintro ⟨⟨u, v⟩, h⟩; change u ^ 2 + u * v + v ^ 2 = 7 * (u + v) at h; by_cases Z : u = 0
    · subst u; have eq : v * (v - 7) = 0 := by linear_combination h
      rcases mul_eq_zero.mp eq with z | z; · subst v; exact ⟨Sum.inl false, rfl⟩
      exact ⟨Sum.inl true, Subtype.ext (Prod.ext rfl (sub_eq_zero.mp z).symm)⟩
    · let t := v / u; have T : t * u = v := div_mul_cancel₀ _ Z;
      have E : u * (quad t) = 7 * (1 + t) := by
        apply mul_left_cancel₀ Z; rw [← T] at h;
        unfold quad; linear_combination h
      have A : t ≠ -1 := by intro a; rw [a] at E; norm_num [quad] at E; exact Z E
      have B : quad t ≠ 0 := by
        intro b; rw [b, mul_zero, eq_comm, mul_eq_zero] at E; apply A;
        linear_combination E.resolve_left N
      have F : x t = u := (div_eq_iff B).mpr E.symm; use Sum.inr ⟨t, A, B⟩; apply Subtype.ext;
      apply Prod.ext; · exact F
      change t * x t = v; rw [F, T]

private def pairs {p : ℕ} [Fact p.Prime] :=
  { ab : F p × F p // dif ab.1 ab.2 = 0 }

private lemma pairNum {p : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) :
    let R := if IsSquare (-3 : F p) then 2 else 0;
    Nat.card (pairs (p := p)) + R = p + 1 := by
  classical
  obtain ⟨N2, N3, N7⟩ := nzs P S; intro R; let K := F p;
  have ck : Fintype.card K = p := ZMod.card p;
  let roots : Finset K := univ.filter (fun t ↦ quad t = 0);
  have rootEq (t : K) : quad t = 0 ↔ (2 * t + 1) ^ 2 = -3 := by
    constructor <;> intro h <;> dsimp [quad] at * <;>
      first
      | linear_combination 4 * h
      | apply mul_left_cancel₀ (mul_ne_zero N2 N2); linear_combination h
  have rc : roots.card = R := by
    dsimp only [R]; split_ifs with H
    · obtain ⟨y, Y⟩ := H; have Y0 : y ≠ 0 := by rintro rfl; apply N3; linear_combination -Y
      apply card_eq_two.mpr; use (y - 1) / 2, (-y - 1) / 2; constructor;
      · intro h; field_simp at h; apply Y0; apply mul_left_cancel₀ N2; linear_combination h
      ext t;
      simp only [roots, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, rootEq, Y,
        ← sq];
      rw [sq_eq_sq_iff_eq_or_eq_neg, eq_div_iff N2, eq_div_iff N2];
      constructor <;> rintro (h | h) <;>
        first
        | left; linear_combination h
        | right; linear_combination h
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro t h; apply H;
      use 2 * t + 1; exact (sq (2 * t + 1)) ▸ ((rootEq t).mp (mem_filter.mp h).2).symm
  have Z : (-1 : K) ∉ roots := by
    intro T; have Z : quad (-1 : K) = 0 := (mem_filter.mp T).2;
    change (1 : K) + -1 + (-1) ^ 2 = 0 at Z; norm_num at Z
  let Zs := insert (-1 : K) roots;
  have ext : Nat.card (slopes (K := K)) = p - Zs.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
    have F : (univ.filter (fun t : K ↦ t ≠ -1 ∧ quad t ≠ 0)) = univ \ Zs := by
      ext;
      simp [Zs, roots]
    rw [F, card_sdiff_of_subset (subset_univ _), card_univ, ck]
  have le : Zs.card ≤ p := by simpa only [ck] using Zs.card_le_univ
  have E : pairs (p := p) ≃ conic (K := K) :=
    ⟨fun z ↦
      ⟨(z.val.1 + 3, z.val.2 + 3), by
        have H := z.prop; dsimp [dif] at H;
        linear_combination H⟩,
      fun z ↦
      ⟨(z.val.1 - 3, z.val.2 - 3), by have H := z.prop; dsimp [dif]; linear_combination H⟩,
      fun _ ↦ Subtype.ext (Prod.ext (by simp) (by simp)), fun _ ↦
      Subtype.ext (Prod.ext (by simp) (by simp))⟩
  rw [Nat.card_congr E, ← Nat.card_congr (conicEquiv N7), Nat.card_sum, ext,
    Nat.card_eq_fintype_card, Fintype.card_bool];
  change (insert _ roots).card ≤ p at le; rw [card_insert_of_notMem Z, rc] at le; dsimp [Zs];
  rw [card_insert_of_notMem Z, rc]; omega

private lemma splitCount {α : Type*} [Fintype α] (weight : α → ℕ) (T : ∀ x, weight x ≤ 3)
    (g : ℕ → ℕ) :
    (∑ x, g (weight x)) =
      ∑ j : Fin 4, (univ.filter (fun x ↦ weight x = j.val)).card * g j.val := by
  classical
  let w (x : α) : Fin 4 := ⟨weight x, by have := T x; omega⟩;
  rw [← Finset.sum_fiberwise (s := univ) (g := w) (f := fun x ↦ g (weight x))];
  apply sum_congr rfl; intro j _;
  have V : univ.filter (fun x ↦ w x = j) = univ.filter (fun x ↦ weight x = j.val) := by
    ext x;
    simp [Fin.ext_iff, w]
  rw [V]; rw [← Nat.nsmul_eq_mul, ← sum_const]; apply sum_congr rfl; intro x X;
  rw [(mem_filter.mp X).2]

private lemma primeLaw {p : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) :
    let r : ℕ := if IsSquare (-3 : F p) then 2 else 0;
    freq p 0 = 2 * freq p 3 + 2 ∧
      freq p 1 + 3 * freq p 3 + 4 = p ∧ freq p 2 = 2 ∧ 6 * freq p 3 + 5 + r = p := by
  classical
  intro r; let K := F p; obtain ⟨N2, N3, N7⟩ := nzs P S;
  obtain ⟨vNe, cNe, derEq, _⟩ := critLaw N2 N3 N7
  have two : freq p 2 = 2 := by
    apply card_eq_two.mpr;
    use pol (crit true), pol (crit false), vNe; ext u; simpa [freq] using twoFib P S u
  have M (g : ℕ → ℕ) :
    (∑ x : K, g (cnt x)) =
      freq p 0 * g 0 + freq p 1 * g 1 + freq p 2 * g 2 + freq p 3 * g 3 :=
    by
    rw [splitCount cnt cardBound g, Fin.sum_univ_four]; dsimp only [freq];
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]; rfl
  have A := M (fun _ ↦ 1);
  simp only [sum_const, card_univ, show Fintype.card K = p from ZMod.card p, nsmul_eq_mul,
    mul_one] at A
  have B := M id;
  have sumc : (∑ x : K, cnt x) = p := by
    change (∑ x : K, (univ.filter (fun y : K ↦ pol y = x)).card) = p;
    rw [sum_card_fiberwise_eq_card_filter]; simp [K, ZMod.card]
  have C := M (fun n ↦ n * (n - 1));
  have base : Nat.card (pairs (p := p)) = (∑ x : K, cnt x * (cnt x - 1)) + 2 := by
    let U (b : K) := ↥(pre b).offDiag; let J := (b : K) × U b;
    have Jc : Nat.card J = ∑ b : K, cnt b * (cnt b - 1) := by
      unfold J; rw [Nat.card_sigma];
      apply sum_congr rfl; intro b _; change Nat.card ↥(pre b).offDiag = _;
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card]; dsimp [cnt];
      rw [Nat.mul_sub, Nat.mul_one]
    let e : J ⊕ Bool ≃ pairs (p := p) := by
      let f : J ⊕ Bool → pairs (p := p) :=
        Sum.elim
          (fun j ↦
            ⟨j.2.val, by
              obtain ⟨A, B, N⟩ := mem_offDiag.mp j.2.prop;
              exact sameFiber N ((mem_filter.mp A).2.trans (mem_filter.mp B).2.symm)⟩)
          (fun s ↦
            ⟨(crit s, crit s), by
              have H := (derEq (crit s)).mpr (by cases s <;> simp);
              dsimp [dif, der] at *; linear_combination H⟩)
      apply Equiv.ofBijective f; constructor
      · rintro (⟨a, x⟩ | u) (⟨b, y⟩ | v) H
        · have E : x.val = y.val := congrArg Subtype.val H;
          have V : pol x.val.1 = a := (mem_filter.mp (mem_offDiag.mp x.prop).1).2;
          have W : pol y.val.1 = b := (mem_filter.mp (mem_offDiag.mp y.prop).1).2;
          have ab : a = b := V.symm.trans ((congrArg (fun z : K × K ↦ pol z.1) E).trans W);
          subst b; rw [show x = y from Subtype.ext E]
        · have E : x.val = (crit v, crit v) := congrArg Subtype.val H;
          exact
            False.elim
              ((mem_offDiag.mp x.prop).2.2
                (congrArg Prod.fst E |>.trans (congrArg Prod.snd E).symm))
        · have E : y.val = (crit u, crit u) := congrArg Subtype.val H.symm;
          exact
            False.elim
              ((mem_offDiag.mp y.prop).2.2
                ((congrArg Prod.fst E).trans (congrArg Prod.snd E).symm))
        · have E : crit (K := K) u = crit v := congrArg (fun z : pairs (p := p) ↦ z.val.1) H;
          cases u <;> cases v <;>
            first
            | rfl
            | exact False.elim (cNe E)
            | exact False.elim (cNe E.symm)
      · rintro ⟨⟨a, b⟩, h⟩; by_cases E : a = b
        · subst b; have D : der a = 0 := by dsimp [der, dif] at *; linear_combination h
          rcases (derEq a).mp D with h | h;
          · exact ⟨Sum.inr true, Subtype.ext (Prod.ext h.symm h.symm)⟩
          exact ⟨Sum.inr false, Subtype.ext (Prod.ext h.symm h.symm)⟩
        · have Q : pol b = pol a := by
            have T := diff a b; rw [h, mul_zero] at T;
            exact (sub_eq_zero.mp T).symm
          use
            Sum.inl
              ⟨pol a,
                ⟨(a, b),
                  mem_offDiag.mpr
                    ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, Q⟩, E⟩⟩⟩;
          rfl
    rw [← Nat.card_congr e, Nat.card_sum, Jc, Nat.card_eq_fintype_card, Fintype.card_bool]
  have Z := pairNum P S; dsimp only at Z; change Nat.card (pairs (p := p)) + r = p + 1 at Z;
  rw [base, C] at Z; simp only [id_eq] at B; rw [sumc] at B; rw [two] at A B Z;
  norm_num at A B Z; omega

private abbrev R (p k : ℕ) :=
  ZMod (p ^ (k + 1))

private def red (p k : ℕ) : R p k →+* F p :=
  ZMod.castHom (dvd_pow_self _ (by omega)) _

private lemma mapPol {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    f (pol a) = pol (f a) := by simp [pol, map_ofNat]

private lemma mapDif {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x y : A) :
    f (dif x y) = dif (f x) (f y) := by simp [dif, map_ofNat]

private lemma redSur (p k : ℕ) [Fact p.Prime] : Function.Surjective (red p k) := by
  intro a;
  use (a.val : R p k); rw [map_natCast, ZMod.natCast_zmod_val]

private lemma invert {p k : ℕ} [fp : Fact p.Prime] {a : R p k} (h : red p k a ≠ 0) :
    IsUnit a := by
  rw [← ZMod.natCast_zmod_val a, map_natCast] at h;
  have hh : ¬p ∣ a.val := fun H ↦ h ((ZMod.natCast_eq_zero_iff ..).mpr H);
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime];
  exact (fp.out.coprime_iff_not_dvd.mpr hh).symm.pow_right _

private abbrev cls {p k : ℕ} (a : F p) :=
  { x : R p k // red p k x = a }

private lemma sameCard {p k : ℕ} [Fact p.Prime] (a b : F p) :
    Nat.card (cls (k := k) a) = Nat.card (cls (k := k) b) := by
  obtain ⟨z, Z⟩ := redSur p k (b - a); apply Nat.card_congr;
  exact
    ⟨fun x ↦ ⟨x.val + z, by rw [map_add, x.prop, Z]; ring⟩, fun x ↦
      ⟨x.val - z, by rw [map_sub, x.prop, Z]; ring⟩, fun _ ↦
      Subtype.ext (add_sub_cancel_right ..), fun _ ↦ Subtype.ext (sub_add_cancel ..)⟩

private def simpleMap {p k : ℕ} [Fact p.Prime] (a : F p) (h : der a ≠ 0) :
    cls (k := k) a ≃ cls (k := k) (pol a) := by
  let f : cls (k := k) a → cls (k := k) (pol a) := fun x ↦
    ⟨pol x.val, by rw [mapPol, x.prop]⟩;
  apply Equiv.ofBijective f; apply (Fintype.bijective_iff_injective_and_card _).mpr;
  refine
    ⟨?_, by simpa only [Nat.card_eq_fintype_card] using sameCard (p := p) (k := k) a (pol a)⟩;
  intro x y H; apply Subtype.ext; have T : pol x.val = pol y.val := congrArg Subtype.val H;
  have d : IsUnit (dif x.val y.val) :=
    invert (by rw [mapDif, x.prop, y.prop]; convert h using 1; unfold dif der; ring);
  have Q := diff x.val y.val; rw [T, sub_self] at Q; apply sub_eq_zero.mp;
  apply d.mul_right_cancel; rw [← Q, zero_mul]

private abbrev restricted {p k : ℕ} (b : R p k) (a : F p) :=
  { x : R p k // red p k x = a ∧ pol x = b }

private lemma simpleCount {p k : ℕ} [Fact p.Prime] (b : R p k) (a : F p)
    (H : pol a = red p k b) (D : der a ≠ 0) : Nat.card (restricted b a) = 1 := by
  let y : cls (k := k) (pol a) := ⟨b, H.symm⟩; let f := simpleMap (k := k) a D;
  obtain ⟨x, X⟩ := f.surjective y; have fx : pol x.val = b := congrArg Subtype.val X;
  apply Nat.card_eq_one_iff_unique.mpr; refine ⟨⟨?_⟩, ⟨⟨x.val, x.prop, fx⟩⟩⟩; intro v w;
  let v' : cls (k := k) a := ⟨v.val, v.prop.1⟩; let w' : cls (k := k) a := ⟨w.val, w.prop.1⟩;
  have E : f v' = f w' := Subtype.ext (v.prop.2.trans w.prop.2.symm);
  exact Subtype.ext (congrArg (fun z : cls (k := k) a ↦ z.val) (f.injective E))

private lemma fibersOver {p k : ℕ} [Fact p.Prime] (b : R p k) :
    cnt b = ∑ a : ↥(pre (red p k b)), Nat.card (restricted b a.val) := by
  classical
  let e : ↥(pre b) ≃ ((a : ↥(pre (red p k b))) × restricted b a.val) := by
    refine
      ⟨fun x ↦
        ⟨⟨red p k x.val,
            mem_filter.mpr ⟨mem_univ _, by rw [← mapPol, (mem_filter.mp x.prop).2]⟩⟩,
          ⟨x.val, rfl, (mem_filter.mp x.prop).2⟩⟩,
        fun a ↦ ⟨a.2.val, mem_filter.mpr ⟨mem_univ _, a.2.prop.2⟩⟩, fun _ ↦ rfl, ?_⟩
    rintro ⟨⟨a, A⟩, ⟨x, h, H⟩⟩; change red p k x = a at h; subst a; rfl
  have T : Nat.card ↥(pre b) = (pre b).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact T.symm.trans ((Nat.card_congr e).trans Nat.card_sigma)

private lemma simpleAll {p k : ℕ} [Fact p.Prime] (b : R p k)
    (h : ∀ a ∈ pre (red p k b), der a ≠ 0) : cnt b = cnt (red p k b) := by
  rw [fibersOver];
  simp_rw [show ∀ a : ↥(pre (red p k b)), Nat.card (restricted b a.val) = 1 from fun a ↦
      simpleCount b a.val (mem_filter.mp a.prop).2 (h _ a.prop)];
  simp [cnt]

private def squareOne {p k : ℕ} [Fact p.Prime] (h : (2 : F p) ≠ 0) :
    cls (k := k) (1 : F p) ≃ cls (k := k) (1 : F p) := by
  let f : cls (k := k) (1 : F p) → cls (k := k) (1 : F p) := fun x ↦
    ⟨x.val ^ 2, by rw [map_pow, x.prop, one_pow]⟩;
  apply Equiv.ofBijective f; apply Finite.injective_iff_bijective.mp; intro x y E;
  apply Subtype.ext;
  have U : IsUnit (x.val + y.val) :=
    invert (by rw [map_add, x.prop, y.prop, one_add_one_eq_two]; exact h);
  have A : x.val ^ 2 = y.val ^ 2 := congrArg Subtype.val E; apply sub_eq_zero.mp;
  apply U.mul_right_cancel; rw [zero_mul]; linear_combination A

private def parameter {p k : ℕ} [Fact p.Prime] (b : R p k) (U : IsUnit b) :
    cls (k := k) (1 : F p) ≃ cls (k := k) (0 : F p) := by
  let f : cls (k := k) (1 : F p) → cls (k := k) (0 : F p) := fun g ↦
    ⟨b * (g.val - 1), by simp [g.prop]⟩;
  apply Equiv.ofBijective f; apply (Fintype.bijective_iff_injective_and_card _).mpr;
  refine
    ⟨?_, by
      simpa only [Nat.card_eq_fintype_card] using sameCard (p := p) (k := k) (1 : F p) 0⟩;
  intro x y h; apply Subtype.ext; apply sub_left_inj.mp;
  exact U.mul_left_cancel (congrArg Subtype.val h)

private lemma criticalCount {p k : ℕ} [Fact p.Prime] (h₂ : (2 : F p) ≠ 0) (c u : R p k)
    (D : der c = 0) (B : red p k (3 * c + 2) ≠ 0) :
    Nat.card (restricted u (red p k c)) =
      Nat.card { y : R p k // red p k y = 0 ∧ (3 * c + 2) * y ^ 2 = u - pol c } := by
  let φ := red p k; let b := 3 * c + 2; let cb := φ c; let G := cls (k := k) (1 : F p);
  let Z := cls (k := k) (0 : F p); let bunit := invert B; let lin := parameter b bunit;
  let sq := squareOne (k := k) h₂
  let y (g : G) : R p k := (lin (sq g)).val; have Y (g : G) : y g = b * (g.val ^ 2 - 1) := rfl
  let w (g : G) : Z :=
    ⟨y g * g.val, by rw [map_mul, show red p k (y g) = 0 from (lin (sq g)).prop, zero_mul]⟩;
  have inj : Function.Injective w := by
    intro g h E;
    have S : y g * g.val = y h * h.val := congrArg Subtype.val E; rw [Y, Y] at S;
    have T : (g.val ^ 2 - 1) * g.val = (h.val ^ 2 - 1) * h.val :=
      bunit.mul_left_cancel (by simpa [mul_assoc] using S);
    have V : IsUnit (g.val ^ 2 + g.val * h.val + h.val ^ 2 - 1) :=
      invert (by simp [g.prop, h.prop, one_add_one_eq_two, h₂]);
    apply Subtype.ext; apply sub_eq_zero.mp; apply V.mul_right_cancel; rw [zero_mul];
    linear_combination T
  let we : G ≃ Z :=
    Equiv.ofBijective w
      ((Fintype.bijective_iff_injective_and_card w).mpr
        ⟨inj, by simpa only [Nat.card_eq_fintype_card] using sameCard (k := k) (1 : F p) 0⟩);
  let tr : Z ≃ cls (k := k) cb :=
    ⟨fun y ↦ ⟨c + y.val, by simp [cb, φ, y.prop]⟩, fun x ↦
      ⟨x.val - c, by simp [cb, φ, x.prop]⟩, fun _ ↦ Subtype.ext (by dsimp; ring), fun _ ↦
      Subtype.ext (by dsimp; ring)⟩
  let a : G ≃ cls (k := k) cb := (sq.trans lin).trans tr;
  have A (g : G) : pol (a g).val = pol c + b * (we g).val ^ 2 := by
    change pol (c + y g) = pol c + b * (y g * g.val) ^ 2; rw [Y]; unfold pol der at *;
    dsimp only [b]; linear_combination (3 * c + 2) * (g.val ^ 2 - 1) * D
  let e := a.symm.trans we;
  let X : { x : cls (k := k) cb // pol x.val = u } ≃ restricted u cb :=
    ⟨fun x ↦ ⟨x.val.val, x.val.prop, x.prop⟩, fun x ↦ ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩;
  let W :
    { y : Z // b * y.val ^ 2 = u - pol c } ≃
      { y : R p k // φ y = 0 ∧ b * y ^ 2 = u - pol c } :=
    ⟨fun x ↦ ⟨x.val.val, x.val.prop, x.prop⟩, fun x ↦ ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩
  apply Nat.card_congr; refine X.symm.trans ((e.subtypeEquiv ?_).trans W); intro x;
  obtain ⟨g, rfl⟩ := a.surjective x;
  change pol (a g).val = u ↔ b * (we (a.symm (a g))).val ^ 2 = u - pol c;
  rw [a.symm_apply_apply, A]; constructor <;> intro h <;> linear_combination h

private abbrev rootsN (p k w : ℕ) :=
  { x : Fin (p ^ k) // x.val ^ 2 ≡ w [MOD p ^ k] }

private lemma bridge {p : ℕ} [fp : Fact p.Prime] (k w : ℕ) :
    Nat.card { x : ZMod (p ^ k) // x ^ 2 = (w : ZMod (p ^ k)) } = Nat.card (rootsN p k w) := by
  let nz : NeZero (p ^ k) := ⟨pow_ne_zero _ fp.out.ne_zero⟩;
  let e : Fin (p ^ k) ≃ ZMod (p ^ k) :=
    ⟨fun i ↦ (i.val : ZMod (p ^ k)), fun z ↦ ⟨z.val, ZMod.val_lt z⟩, fun i ↦
      Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun z ↦ ZMod.natCast_zmod_val z⟩
  symm; apply Nat.card_congr; apply e.subtypeEquiv; intro i;
  change _ ↔ (i.val : ZMod (p ^ k)) ^ 2 = (w : ZMod (p ^ k));
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]

private lemma recRoots {p : ℕ} (P : Nat.Prime p) (k w : ℕ) :
    Nat.card (rootsN p (k + 2) (p ^ 2 * w)) = p * Nat.card (rootsN p k w) := by
  let d := p ^ k; have E : p ^ (k + 2) = p ^ 2 * d := by dsimp [d]; ring
  have dp : 0 < d := pow_pos P.pos _
  have strip (y : ℕ) : (p * y) ^ 2 ≡ p ^ 2 * w [MOD p ^ (k + 2)] ↔ y ^ 2 ≡ w [MOD d] := by
    rw [mul_pow, E];
    exact ⟨Nat.ModEq.mul_left_cancel' (pow_ne_zero _ P.ne_zero), Nat.ModEq.mul_left' _⟩
  let f (u : Fin p × rootsN p k w) : rootsN p (k + 2) (p ^ 2 * w) := by
    let j := u.1.val; let r := u.2.val.val; let y := d * j + r;
    have L : y < d * p := by
      have A := u.2.val.isLt;
      have K := Nat.mul_le_mul_left d (Nat.succ_le_of_lt u.1.isLt); rw [Nat.mul_succ] at K;
      dsimp only [y, r, j, d] at *; omega
    have Y : y ≡ r [MOD d] := by
      dsimp [y, Nat.ModEq];
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    exact
      ⟨⟨p * y, lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left L P.pos) (by rw [E]; ring)⟩,
        (strip y).mpr ((Y.pow 2).trans u.2.prop)⟩
  have divide (x : rootsN p (k + 2) (p ^ 2 * w)) : p ∣ x.val.val := by
    apply P.dvd_of_dvd_pow;
    apply (x.prop.dvd_iff (dvd_pow_self p (by omega))).mpr;
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  let g (x : rootsN p (k + 2) (p ^ 2 * w)) : Fin p × rootsN p k w := by
    let y := x.val.val / p; have X : p * y = x.val.val := Nat.mul_div_cancel' (divide x);
    have l : y < d * p := by
      apply Nat.lt_of_mul_lt_mul_left (a := p); rw [X];
      exact lt_of_lt_of_eq x.val.isLt (by rw [E]; ring)
    have Q : y ^ 2 ≡ w [MOD d] := (strip y).mp (X ▸ x.prop);
    exact
      (⟨y / d, (Nat.div_lt_iff_lt_mul dp).mpr (by simpa [mul_comm] using l)⟩,
        ⟨⟨y % d, Nat.mod_lt _ dp⟩, ((Nat.mod_modEq y d).pow 2).trans Q⟩)
  let e : Fin p × rootsN p k w ≃ rootsN p (k + 2) (p ^ 2 * w) :=
    ⟨f, g, by
      intro u; apply Prod.ext;
      · apply Fin.ext; dsimp [g, f];
        rw [Nat.mul_div_cancel_left _ P.pos, Nat.mul_add_div dp,
          Nat.div_eq_of_lt u.2.val.isLt, add_zero]
      apply Subtype.ext; apply Fin.ext; dsimp [g, f];
      rw [Nat.mul_div_cancel_left _ P.pos, Nat.add_mod, Nat.mul_mod_right, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt u.2.val.isLt],
      by
      intro x; apply Subtype.ext; apply Fin.ext;
      change p * (d * (x.val.val / p / d) + (x.val.val / p) % d) = x.val.val;
      rw [Nat.div_add_mod, Nat.mul_div_cancel' (divide x)]⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin]

private lemma zeroRoots {p : ℕ} [fp : Fact p.Prime] (k : ℕ) :
    Nat.card (rootsN p k 0) = p ^ (k / 2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]; apply Nat.card_eq_one_iff_unique.mpr
    exact
      ⟨⟨fun a b ↦
          Subtype.ext
            (Fin.ext
              (by
                have I := lt_of_lt_of_eq a.val.isLt (pow_zero p);
                have J := lt_of_lt_of_eq b.val.isLt (pow_zero p); omega))⟩,
        ⟨⟨⟨0, by simp⟩, Nat.ModEq.refl _⟩⟩⟩
  | one =>
    rw [show 1 / 2 = 0 by decide, pow_zero, ← bridge]
    apply Nat.card_eq_one_iff_unique.mpr; have e : (p ^ 1) = p := pow_one p; rw [e];
    exact
      ⟨⟨fun a b ↦
          Subtype.ext
            ((sq_eq_zero_iff.mp (by simpa using a.prop)).trans
              (sq_eq_zero_iff.mp (by simpa using b.prop)).symm)⟩,
        ⟨⟨0, by simp⟩⟩⟩
  | more k ih _ =>
    have E := recRoots fp.out k 0; rw [mul_zero, ih] at E
    rw [E, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ, mul_comm]

private lemma rootsUnit {p : ℕ} [fp : Fact p.Prime] (h₂ : (2 : F p) ≠ 0) (k t : ℕ)
    (T : ¬p ∣ t) : Nat.card (rootsN p (k + 1) t) = if IsSquare (t : F p) then 2 else 0 := by
  classical
  let ψ := red p k; let v := (t : R p k); have V : ψ v = (t : F p) := map_natCast ..;
  have T0 : (t : F p) ≠ 0 := fun e ↦ T ((ZMod.natCast_eq_zero_iff ..).mp e)
  let Y := { y : F p // y ^ 2 = (t : F p) }; let X := { x : R p k // x ^ 2 = v };
  let f : X → Y := fun x ↦ ⟨ψ x.val, by rw [← map_pow, x.prop, V]⟩
  have cancel {x y : R p k} (E : ψ x = ψ y) (N : ψ y ≠ 0) (H : x ^ 2 = y ^ 2) : x = y := by
    apply sub_eq_zero.mp;
    have U : IsUnit (x + y) :=
      invert (by change ψ (x + y) ≠ 0; rw [map_add, E, ← two_mul]; exact mul_ne_zero h₂ N);
    apply U.mul_right_cancel; rw [zero_mul]; linear_combination H
  have nz (a : Y) : a.val ≠ 0 := by
    intro Z; have H := a.prop;
    rw [Z, zero_pow (by decide : 2 ≠ 0)] at H; exact T0 H.symm
  have fi : Function.Injective f := by
    intro x y H; apply Subtype.ext;
    exact cancel (congrArg Subtype.val H) (nz (f y)) (x.prop.trans y.prop.symm)
  have fs : Function.Surjective f := by
    intro a;
    let g : cls (k := k) a.val → cls (k := k) (t : F p) := fun x ↦
      ⟨x.val ^ 2, by rw [map_pow, x.prop, a.prop]⟩;
    have gi : Function.Injective g := by
      intro x y H;
      exact
        Subtype.ext
          (cancel (x.prop.trans y.prop.symm)
            (by rw [show ψ y.val = a.val from y.prop]; exact nz a)
            (congrArg Subtype.val H))
    have gs :=
      ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨gi, by
            simpa only [Nat.card_eq_fintype_card] using sameCard (k := k) a.val (t : F p)⟩).2;
    obtain ⟨x, H⟩ := gs ⟨v, V⟩; use ⟨x.val, congrArg Subtype.val H⟩; exact Subtype.ext x.prop
  rw [← bridge, Nat.card_congr (Equiv.ofBijective f ⟨fi, fs⟩)];
  change Nat.card { a : F p // a ^ 2 = (t : F p) } = _;
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; split_ifs with Z
  · obtain ⟨a, A⟩ := Z; have N : a ≠ 0 := fun h ↦ T0 (by rw [A, h, zero_mul]);
    apply card_eq_two.mpr; use a, -a; constructor;
    · intro E; apply mul_ne_zero h₂ N; linear_combination E
    ext x; simp [A, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro x H; apply Z; use x;
    exact (sq x) ▸ ((mem_filter.mp H).2).symm

private lemma scaledRoots {p : ℕ} [fp : Fact p.Prime] (h₂ : (2 : F p) ≠ 0) (v k t : ℕ)
    (V : v < k) (T : ¬p ∣ t) :
    Nat.card (rootsN p k (p ^ v * t)) =
      if v % 2 = 0 ∧ IsSquare (t : F p) then 2 * p ^ (v / 2) else 0 := by
  classical
    induction v using Nat.twoStepInduction generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [pow_zero, one_mul, Nat.zero_mod, true_and, Nat.zero_div, mul_one] using
      (rootsUnit h₂ k t T)
  |
    one =>
    have J : ¬p ^ 2 ∣ p * t := by
      intro d; apply T;
      apply (Nat.mul_dvd_mul_iff_left fp.out.pos).mp; simpa [pow_two] using d
    simp only [pow_one, show ¬1 % 2 = 0 by decide, false_and, ite_false];
    apply Nat.card_eq_zero.mpr; left; constructor; intro x; have A := x.prop;
    have D := A.dvd_iff (Nat.pow_dvd_pow p (show 2 ≤ k by omega));
    have P : p ∣ x.val.val :=
      fp.out.dvd_of_dvd_pow ((A.dvd_iff (dvd_pow_self p (by omega))).mpr (dvd_mul_right ..));
    exact J (D.mp (pow_dvd_pow_of_dvd P 2))
  | more v ih _ =>
    let m := k - 2; have K : k = m + 2 := by dsimp [m]; omega
    rw [K, show p ^ (v + 2) * t = p ^ 2 * (p ^ v * t) by ring, recRoots fp.out,
      ih m (by omega), show (v + 2) / 2 = v / 2 + 1 by omega,
      show (v + 2) % 2 = v % 2 by omega, pow_succ];
    split_ifs <;> ring

private def critical {p k : ℕ} (s : Bool) : R p k :=
  if s then -3 else 5 * (3 : R p k)⁻¹

private lemma criticalData {p k : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) (s : Bool) :
    let c := critical (p := p) (k := k) s;
    red p k c = crit s ∧ der c = 0 ∧ red p k (3 * c + 2) ≠ 0 := by
  intro c; obtain ⟨n2, n3, n7⟩ := nzs P S;
  have u : IsUnit (3 : R p k) := invert (by simpa only [map_ofNat] using n3);
  have X : (3 : R p k) * 3⁻¹ = 1 := ZMod.mul_inv_of_unit _ u
  have F : red p k ((3 : R p k)⁻¹) = (3 : F p)⁻¹ := by
    apply mul_left_cancel₀ n3;
    rw [mul_inv_cancel₀ n3, ← show red p k (3 : R p k) = 3 from map_ofNat .., ← map_mul, X,
      map_one]
  have Z : red p k c = crit s := by
    cases s <;> simp [c, critical, crit, F, map_ofNat, div_eq_mul_inv]
  refine ⟨Z, ?_, ?_⟩
  · have eq : der c = (c + 3) * (3 * c - 5) := by unfold der; ring
    rw [eq]; cases s
    · have Y : 3 * c - 5 = 0 := by
        change 3 * (5 * (3 : R p k)⁻¹) - 5 = 0;
        linear_combination 5 * X
      rw [Y, mul_zero]
    · rw [show c + 3 = 0 from neg_add_cancel (3 : R p k), zero_mul]
  · simpa only [map_add, map_mul, map_ofNat, Z] using (critLaw n2 n3 n7).2.2.2 s

private lemma atBranch {p k : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) (s : Bool) (u : R p k)
    (H : red p k u = pol (crit s)) :
    let c := critical (p := p) (k := k) s;
    let b := 3 * c + 2;
    let w := (u - pol c) * b⁻¹;
    cnt u = 1 + Nat.card { y : R p k // red p k y = 0 ∧ b * y ^ 2 = u - pol c } ∧
      (w = 0 → cnt u = 1 + p ^ ((k + 1) / 2)) ∧
        (w ≠ 0 →
          ∃ v t : ℕ,
            v < k + 1 ∧
              ¬p ∣ t ∧
                w.val = p ^ v * t ∧
                  cnt u =
                    1 + (if v % 2 = 0 ∧ IsSquare (t : F p) then 2 * p ^ (v / 2) else 0)) := by
  classical
  intro c b w; obtain ⟨N2, N3, N7⟩ := nzs P S;
  obtain ⟨C, D, U⟩ := criticalData (k := k) P S s; let a := crit (K := F p) s;
  let d := -2 - 2 * a;
  have da : der a = 0 := ((critLaw N2 N3 N7).2.2.1 a).mpr (by cases s <;> simp [a]);
  have B : 3 * a + 2 ≠ 0 := (critLaw N2 N3 N7).2.2.2 s;
  have n : a ≠ d := fun h ↦ B (by dsimp [d] at h; linear_combination h);
  have dd : der d ≠ 0 := by
    intro z; apply pow_ne_zero 2 B; dsimp [d, der] at *;
    linear_combination z - da
  have preEq : pre (red p k u) = { a, d } := by
    ext x;
    simp only [pre, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; rw [H];
    exact atCrit da x
  let f (x : F p) := Nat.card (restricted u x);
  have F : cnt u = f a + 1 := by
    rw [fibersOver, ← sum_subtype (pre (red p k u)) (fun _ ↦ Iff.rfl) f, preEq, sum_pair n];
    change f a + f d = f a + 1;
    rw [show f d = 1 from simpleCount u d (((atCrit da d).mpr (Or.inr rfl)).trans H.symm) dd]
  have A : f a = Nat.card { y : R p k // red p k y = 0 ∧ b * y ^ 2 = u - pol c } := by
    rw [← show red p k c = a from C]; exact criticalCount N2 c u D U
  have V : cnt u = 1 + Nat.card { y : R p k // red p k y = 0 ∧ b * y ^ 2 = u - pol c } := by
    rw [F, A, add_comm]
  have unit : IsUnit b := invert U;
  have bw : b * w = u - pol c := by
    dsimp [w];
    rw [mul_left_comm, ZMod.mul_inv_of_unit b unit, mul_one]
  have rw0 : red p k w = 0 := by
    dsimp [w];
    rw [map_mul, map_sub, mapPol, C, H, sub_self, zero_mul]
  have all : cnt u = 1 + Nat.card { y : R p k // y ^ 2 = w } := by
    rw [V]; congr 1; apply Nat.card_congr; apply (Equiv.refl _).subtypeEquiv; intro y;
    change _ ↔ y ^ 2 = w; constructor;
    · rintro ⟨_, E⟩; exact unit.mul_left_cancel (E.trans bw.symm)
    intro Y; refine ⟨?_, Y ▸ bw⟩; apply sq_eq_zero_iff.mp; rw [← map_pow, Y, rw0]
  refine ⟨V, ?_, ?_⟩
  · intro Z; rw [all, Z]; congr 1;
    simpa only [Nat.cast_zero] using (bridge (p := p) (k + 1) 0).trans (zeroRoots _)
  · intro NZ; have nzw : w.val ≠ 0 := by simpa using NZ
    obtain ⟨v, t, T, E⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd nzw p (Fact.out : p.Prime).ne_one;
    have tpos : 0 < t := Nat.pos_of_ne_zero (fun z ↦ T (z ▸ dvd_zero p))
    have bound : v < k + 1 := by
      have V := ZMod.val_lt w; rw [E] at V;
      apply (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp;
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ tpos) V
    use v, t, bound, T, E; rw [all]; congr 1;
    have z : w = (↑(p ^ v * t : ℕ) : R p k) := by rw [← E, ZMod.natCast_zmod_val]
    rw [z];
    exact (bridge (p := p) (k + 1) (p ^ v * t)).trans (scaledRoots N2 v (k + 1) t bound T)

private lemma away {p k : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) (u : R p k)
    (H : ∀ s : Bool, red p k u ≠ pol (crit s)) : cnt u = cnt (red p k u) := by
  apply simpleAll; intro a T d; have E : pol a = red p k u := (mem_filter.mp T).2;
  obtain ⟨N2, N3, N7⟩ := nzs P S; rcases ((critLaw N2 N3 N7).2.2.1 a).mp d with rfl | rfl;
  · exact H true E.symm
  exact H false E.symm

private lemma scaledFreq {p : ℕ} [Fact p.Prime] (P : 5 ≤ p) (S : p ≠ 7) (j : ℕ) :
    Nat.card { u : F p // cnt (4 * u) = j } = freq p j := by
  have N : (4 : F p) ≠ 0 := by
    rw [show (4 : F p) = 2 * 2 by ring];
    exact mul_ne_zero (nzs P S).1 (nzs P S).1
  let e : { u : F p // cnt (4 * u) = j } ≃ { b : F p // cnt b = j } :=
    (Equiv.mulLeft₀ (4 : F p) N).subtypeEquiv (fun _ ↦ Iff.rfl);
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

end
end LenstraCubic
open LenstraCubic Finset

/-- **Residue fibers of Lenstra’s cubic cover at good prime powers.**

Fix a prime $p\ne2,3,7$ and put $f(x)=(x^3+2x^2-15x)/4$. Let
$s=(p-6-(\frac{-3}{p}))/6$. Modulo $p$ the numbers of parameters with zero, one, two
and three distinct preimages are $2s+2$, $p-4-3s$, $2$ and $s$, respectively. These
are all the possibilities. Only the parameters $9$ and $-100/27$ have two preimages.
For any $e\ge1$ the count modulo $p^e$ is unchanged outside those two residue classes.
Inside one of them let $c=-3$ or $5/3$ be the corresponding critical point and put
$w=4(u-f(c))/(3c+2)$ in the residue ring. The number of preimages is one plus the
number of square roots of $w$ congruent to zero modulo $p$. At $w=0$ this correction
is $p^{\lfloor e/2\rfloor}$. Otherwise write its least nonnegative representative as
$p^v t$ with $p\nmid t$. The correction is $2p^{v/2}$ if $v$ is even and $t$ is a
square modulo $p$, and zero otherwise.

Source: H. W. Lenstra, [Galois theory for schemes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1985b/GSchemes.pdf#page=7),
electronic third edition (2008), introduction, pp. 2–4. Lenstra gives the cubic,
its discriminant and its branch values. The finite residue counts are derived here. -/
public theorem residue_fibers_of_lenstras_cubic_cover {p : ℕ} [Fact p.Prime] (P : 5 ≤ p)
    (S : p ≠ 7) :
    let G (x : ZMod p) := x ^ 3 + 2 * x ^ 2 - 15 * x
    let h (u : ZMod p) := (univ.filter (fun x ↦ G x = 4 * u)).card
    let H (j : ℕ) := Nat.card { u : ZMod p // h u = j }
    let r : ℕ := if IsSquare (-3 : ZMod p) then 2 else 0;
    let s := (p - 5 - r) / 6
    (H 0, H 1, H 2, H 3) = (2 * s + 2, p - 4 - 3 * s, 2, s) ∧
      (∀ u, h u ≤ 3 ∧ (h u = 2 ↔ u = 9 ∨ u = (-100 : ZMod p) / (27 : ZMod p))) ∧
        ∀ k : ℕ,
          ∀ u : ZMod (p ^ (k + 1)),
            let φ := ZMod.castHom (dvd_pow_self p (by omega : k + 1 ≠ 0)) (ZMod p);
            let N :=
              (univ.filter
                  (fun x : ZMod (p ^ (k + 1)) ↦ x ^ 3 + 2 * x ^ 2 - 15 * x = 4 * u)).card
            ((φ u ≠ 9 ∧ φ u ≠ (-100 : ZMod p) / (27 : ZMod p)) → N = h (φ u)) ∧
              ∀ b : Bool,
                let c : ZMod (p ^ (k + 1)) := if b then -3 else 5 * (3 : ZMod (p ^ (k + 1)))⁻¹
                φ u = (if b then 9 else (-100 : ZMod p) / (27 : ZMod p)) →
                  let w := (4 * u - (c ^ 3 + 2 * c ^ 2 - 15 * c)) * (3 * c + 2)⁻¹
                  N = 1 + Nat.card { y : ZMod (p ^ (k + 1)) // φ y = 0 ∧ y ^ 2 = w } ∧
                    (w = 0 → N = 1 + p ^ ((k + 1) / 2)) ∧
                      (w ≠ 0 →
                        ∃ v t : ℕ,
                          v < k + 1 ∧
                            ¬p ∣ t ∧
                              w.val = p ^ v * t ∧
                                N =
                                  1 +
                                    (if v % 2 = 0 ∧ IsSquare (t : ZMod p) then 2 * p ^ (v / 2)
                                    else 0)) := by
  classical
  intro G h H r s; obtain ⟨N2, N3, N7⟩ := nzs P S;
  have four : (4 : F p) ≠ 0 := by rw [show (4 : F p) = 2 * 2 by ring]; exact mul_ne_zero N2 N2
  have V (u : F p) (b : Bool) :
    4 * u = pol (crit (K := F p) b) ↔
      u = (if b then 9 else (-100 : ZMod p) / (27 : ZMod p)) := by
    have Z :
      pol (crit (K := F p) b) = 4 * (if b then 9 else (-100 : ZMod p) / (27 : ZMod p)) := by
      cases b <;> dsimp [pol, crit] <;>
          field_simp [show (27 : F p) ≠ 0 by
                rw [show (27 : F p) = 3 ^ 3 by ring];
                exact pow_ne_zero _ N3] <;>
        ring
    rw [Z, mul_right_inj' four]
  obtain ⟨c0, c1, c2, c3⟩ := primeLaw P S;
  have C3 : 6 * freq p 3 + 5 + r = p := by
    by_cases h : IsSquare (-3 : F p) <;> simpa [r, h] using c3
  have eq (j : ℕ) : H j = freq p j := scaledFreq P S j;
  have sr : s = freq p 3 := by dsimp [s]; omega
  refine ⟨?_, ?_, ?_⟩
  · have c : freq p 1 = p - 4 - 3 * freq p 3 := by omega
    rw [eq, eq, eq, eq, sr, c0, c2, c]
  · intro u; exact ⟨cardBound _, (twoFib P S (4 * u)).trans (or_congr (V u true) (V u false))⟩
  · intro k u φ N; have scaled : φ (4 * u) = 4 * (φ u) := by rw [map_mul, map_ofNat]
    constructor
    · intro ⟨a, b⟩;
      have A : ∀ s : Bool, φ (4 * u) ≠ pol (crit s) := by
        intro s h;
        have q := (V (φ u) s).mp (scaled.symm.trans h); cases s <;> contradiction
      change cnt (4 * u) = cnt (4 * (φ u)); rw [← scaled]; exact away P S (4 * u) A
    · intro b c X w; have E : φ (4 * u) = pol (crit b) := (scaled.trans ((V _ _).mpr X));
      obtain ⟨d, z, t⟩ := atBranch P S b (4 * u) E; refine ⟨?_, z, ?_⟩
      · change cnt (4 * u) = _; rw [d]; congr 1;
        have U : IsUnit (3 * c + 2) := invert (criticalData (k := k) P S b).2.2;
        have W : (3 * c + 2) * w = 4 * u - pol c := by
          dsimp [w];
          rw [mul_left_comm, ZMod.mul_inv_of_unit _ U, mul_one]; rfl
        apply Nat.card_congr; apply (Equiv.refl _).subtypeEquiv; intro y;
        apply and_congr_right; intro _; constructor;
        · intro h; exact U.mul_left_cancel (h.trans W.symm)
        intro h; change y ^ 2 = w at h; change (3 * c + 2) * y ^ 2 = 4 * u - pol c; rw [h];
        exact W
      · intro hn; obtain ⟨v, t, hh, unit, val, C⟩ := t hn; use v, t, hh, unit, val;
        have LL : N = cnt (4 * u) := rfl
        rw [LL]; by_cases sq : v % 2 = 0 ∧ IsSquare (t : ZMod p)
        · rw [ite_eq_left sq]; exact C.trans (by rw [ite_eq_left sq])
        · rw [ite_eq_right sq]; exact C.trans (by rw [ite_eq_right sq])

end MetaMathlibExt
