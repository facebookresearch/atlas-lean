/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Finite-index orders in the split rational cubic algebra
-/

namespace SplitCubicOrder
open Finset
private abbrev H :=
  ℕ × ℕ × ℕ

private abbrev V :=
  ℤ × ℤ × ℤ

private def basic (h : H) (z i j : ℤ) : V :=
  let (a, b, c) := h
  (z + a * i + b * j, z + c * j, z)

private def belong (h : H) (v : V) : Prop :=
  let (a, b, c) := h
  let (x, y, z) := v
  (c : ℤ) ∣ y - z ∧ (a : ℤ) ∣ x - z - b * ((y - z) / c)

private instance instSplitMembership (h : H) (v : V) : Decidable (belong h v) := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨x, y, z⟩ := v; unfold belong; infer_instance

private def good (h : H) : Prop :=
  let (a, b, c) := h
  (a : ℤ) ∣ (b : ℤ) * (b - c)

private instance instSplitClosure (h : H) : Decidable (good h) := by
  obtain ⟨a, b, c⟩ := h; unfold good; infer_instance

private lemma basis {a b c : ℕ} (cn : c ≠ 0) (v : V) :
    belong (a, b, c) v ↔ ∃ z i j : ℤ, v = basic (a, b, c) z i j := by
  obtain ⟨x, y, z⟩ := v; have n : (c : ℤ) ≠ 0 := by exact_mod_cast cn
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩; change x - z - b * ((y - z) / c) = a * i at hi
    rw [hj, Int.mul_ediv_cancel_left _ n] at hi; refine ⟨z, i, j, ?_⟩; dsimp [basic]
    congr 1 <;>
      first
      | linear_combination hi
      | exact Prod.ext (by linear_combination hj) rfl
  · rintro ⟨z, i, j, h⟩; change (x, y, _) = (_, _, _) at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj; unfold belong
    simp only [add_sub_cancel_left, dvd_mul_right, true_and, Int.mul_ediv_cancel_left _ n]
    exact ⟨i, by ring⟩

private lemma closure (a b c : ℕ) (cn : c ≠ 0) :
    (∀ v w : V, belong (a, b, c) v → belong (a, b, c) w → belong (a, b, c) (v * w)) ↔
      good (a, b, c) := by
  constructor
  · intro cl; let v := basic (a, b, c) 0 0 1
    have hv : belong (a, b, c) v := (basis cn _).mpr ⟨0, 0, 1, rfl⟩
    obtain ⟨z, i, j, e⟩ := (basis cn _).mp (cl v v hv hv); have h1 := congrArg Prod.fst e
    have h2 := congrArg (fun x : V => x.2.1) e
    have h3 := congrArg (fun x : V => x.2.2) e; dsimp [v, basic] at h1 h2 h3
    simp only [mul_zero,mul_one,zero_add,add_zero] at h1 h2 h3
    have hj : j = c := by
      apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by exact_mod_cast cn)
      linear_combination -h2 + h3
    exact ⟨i, by linear_combination h1 - h3 + (b : ℤ) * hj⟩
  · rintro ⟨k, hk⟩ v w hv hw; obtain ⟨z, i, j, rfl⟩ := (basis cn _).mp hv
    obtain ⟨s, l, m, rfl⟩ := (basis cn _).mp hw; apply (basis cn _).mpr
    refine
      ⟨z * s, z * l + s * i + a * i * l + b * (i * m + j * l) + k * j * m,
        z * m + s * j + c * j * m, ?_⟩
    dsimp [basic]; apply Prod.ext
    · dsimp; linear_combination j * m * hk
    · apply Prod.ext <;> dsimp; ring

private def perm (u : Fin 6) (v : V) : V :=
  let (x, y, z) := v
  ![(x, y, z), (y, x, z), (z, y, x), (x, z, y), (y, z, x), (z, x, y)] u

private def inv (u : Fin 6) : Fin 6 :=
  ![0, 1, 2, 3, 5, 4] u

private lemma undo (u : Fin 6) (v : V) :
    perm (inv u) (perm u v) = v ∧ perm u (perm (inv u) v) = v := by
  obtain ⟨x, y, z⟩ := v
  fin_cases u <;> exact ⟨rfl, rfl⟩

private lemma aff {h : H} (u : Fin 6) (z i j : ℤ) :
    perm u (basic h z i j) =
      (z, z, z) + i • perm u (basic h 0 1 0) + j • perm u (basic h 0 0 1) :=
  by obtain ⟨a, b, c⟩ := h; fin_cases u <;> ext <;> simp [perm, basic] <;> ring

private lemma mix (h : H) (z i j a b c d e f : ℤ) :
    (z, z, z) + i • basic h a b c + j • basic h d e f =
      basic h (z + i * a + j * d) (i * b + j * e) (i * c + j * f) :=
  by obtain ⟨k, l, m⟩ := h; ext <;> simp [basic] <;> ring

private def contained (u : Fin 6) (h g : H) : Bool :=
  decide (belong g (perm u (basic h 0 1 0)) ∧ belong g (perm u (basic h 0 0 1)))

private lemma inclusion (u : Fin 6) (h g : H) (hc : h.2.2 ≠ 0) (gc : g.2.2 ≠ 0) :
    contained u h g = true ↔ ∀ v : V, belong h v → belong g (perm u v) := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨k, l, m⟩ := g; unfold contained; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hy⟩ v hv; obtain ⟨z, i, j, rfl⟩ := (basis hc v).mp hv
    obtain ⟨x, y, r, hx⟩ := (basis gc _).mp hx
    obtain ⟨t, s, n, hy⟩ := (basis gc _).mp hy; rw [aff, hx, hy, mix]
    exact (basis gc _).mpr ⟨_, _, _, rfl⟩
  · intro f
    exact ⟨f _ ((basis hc _).mpr ⟨0, 1, 0, rfl⟩), f _ ((basis hc _).mpr ⟨0, 0, 1, rfl⟩)⟩

private def matchP (u : Fin 6) (h g : H) : Bool :=
  contained u h g && contained (inv u) g h

private lemma matchesOrder (u : Fin 6) (h g : H) (hc : h.2.2 ≠ 0) (gc : g.2.2 ≠ 0) :
    matchP u h g = true ↔ ∀ v : V, belong h v ↔ belong g (perm u v) := by
  simp only [matchP, Bool.and_eq_true, inclusion u h g hc gc,
    inclusion (inv u) g h gc hc]
  constructor
  · rintro ⟨x, y⟩ v; exact ⟨x _, fun e => by simpa only [(undo u v).1] using y _ e⟩
  · intro f; refine ⟨fun v => (f v).mp, ?_⟩; intro v hv; apply (f _).mpr
    simpa only [(undo u v).2] using hv

private def pool (n : ℕ) : Finset H :=
  ((range n).filter fun a => a + 1 ∣ n).biUnion fun a =>
    ((range (a + 1)).filter fun b => good (a + 1, b, n / (a + 1))).image fun b =>
      (a + 1, b, n / (a + 1))

private lemma member {n : ℕ} (hn : n ≠ 0) (a b c : ℕ) :
    (a, b, c) ∈ pool n ↔ 0 < a ∧ 0 < c ∧ b < a ∧ a * c = n ∧ good (a, b, c) := by
  simp only [pool, mem_biUnion, mem_filter, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨_, h⟩, v, ⟨vlt, g⟩, rfl, rfl, rfl⟩; have e := Nat.mul_div_cancel' h
    exact
      ⟨by omega, by
        by_contra! z; rw [Nat.eq_zero_of_le_zero z, mul_zero] at e
        exact hn e.symm, vlt, e, g⟩
  · rintro ⟨ap, cp, bp, rfl, g⟩; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
    have d : (u + 1) * c / (u + 1) = c := Nat.mul_div_cancel_left c (by omega)
    exact ⟨u, ⟨by nlinarith, dvd_mul_right ..⟩, b, ⟨bp, by rwa [d]⟩, rfl, rfl, d⟩

private def equivB (h g : H) : Bool :=
  decide (∃ u : Fin 6, matchP u h g = true)

private def key (h : H) : ℕ :=
  h.1 * 31 * 31 + h.2.1 * 31 + h.2.2

private def keep (n : ℕ) : Finset H :=
  (pool n).filter fun h => ∀ g ∈ pool n, equivB h g = true → key h ≤ key g

private def aut (h : H) : ℕ :=
  ((univ : Finset (Fin 6)).filter fun u => matchP u h h).card

private def counts : Fin 30 → ℕ :=
  ![1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 3, 1, 2, 2, 4, 1, 3, 1, 3, 2, 2, 1, 4, 2, 2, 3, 3, 1,
    5]

private def census (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let P := keep n
  ((pool n).card, P.card, (P.filter fun g => aut g = 1).card,
    (P.filter fun g => aut g = 2).card, (P.filter fun g => aut g = 6).card)

private def numbers : Fin 30 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(1, 1, 0, 0, 1), (3, 1, 0, 1, 0), (3, 1, 0, 1, 0), (4, 2, 0, 1, 1), (3, 1, 0, 1, 0),
    (9, 2, 1, 1, 0), (3, 1, 0, 1, 0), (6, 2, 0, 2, 0), (4, 2, 0, 1, 1), (9, 2, 1, 1, 0),
    (3, 1, 0, 1, 0), (12, 3, 1, 2, 0), (3, 1, 0, 1, 0), (9, 2, 1, 1, 0), (9, 2, 1, 1, 0),
    (10, 4, 0, 3, 1), (3, 1, 0, 1, 0), (12, 3, 1, 2, 0), (3, 1, 0, 1, 0),
    (12, 3, 1, 2, 0), (9, 2, 1, 1, 0), (9, 2, 1, 1, 0), (3, 1, 0, 1, 0), (18, 4, 2, 2, 0),
    (4, 2, 0, 1, 1), (9, 2, 1, 1, 0), (7, 3, 0, 2, 1), (12, 3, 1, 2, 0), (3, 1, 0, 1, 0),
    (27, 5, 4, 1, 0)]

private lemma certificate (n : Fin 30) :
    census (n.val + 1) = numbers n ∧
      ∀ h ∈ pool (n.val + 1), ((keep (n.val + 1)).filter fun g => equivB h g).card = 1 :=
  by fin_cases n <;> decide +kernel

private lemma atThirty :
    keep 30 = {(1, 0, 30), (2, 0, 15), (3, 0, 10), (5, 0, 6), (6, 2, 5)} := by
  decide +kernel

private lemma detBasis (a b c : ℤ) :
    (Matrix.det !![1, a, b; 1, 0, c; 1, 0, 0]) ^ 2 = (a * c) ^ 2 := by
  rw [Matrix.det_fin_three]; simp

private lemma summary :
    (∑ i : Fin 30, (pool (i.val + 1)).card) = 222 ∧
      (∑ i : Fin 30, (keep (i.val + 1)).card) = 61 ∧
        (∑ i : Fin 30, ((keep (i.val + 1)).filter fun h => aut h = 1).card) = 17 ∧
          (∑ i : Fin 30, ((keep (i.val + 1)).filter fun h => aut h = 2).card) = 38 ∧
            (∑ i : Fin 30, ((keep (i.val + 1)).filter fun h => aut h = 6).card) = 6 := by
  have z (i : Fin 30) : census (i.val + 1) = numbers i := (certificate i).1
  change
    (∑ i : Fin 30, (census (i.val + 1)).1) = 222 ∧
      (∑ i : Fin 30, (census (i.val + 1)).2.1) = 61 ∧
        (∑ i : Fin 30, (census (i.val + 1)).2.2.1) = 17 ∧
          (∑ i : Fin 30, (census (i.val + 1)).2.2.2.1) = 38 ∧
            (∑ i : Fin 30, (census (i.val + 1)).2.2.2.2) = 6
  simp_rw [z]; decide +kernel

/-- **Split cubic orders of discriminant at most $900$.**
There are $222$ unital full-rank orders in the fixed normalization
$\mathbf Z^3$ in this range. Up to ring isomorphism there are $61$:
$17$ have one automorphism, $38$ have two, and $6$ have six.

Use Hermite normal form on the difference coordinates $(x-z,y-z)$.
The order with basis $1=(1,1,1)$, $U=(a,0,0)$, $V=(b,c,0)$ has index
$ac$, with $a,c>0$ and $0\le b<a$. Multiplicative closure is equivalent
to $a\mid b(b-c)$: $U^2=aU$, $UV=bU$, and
$V^2=cV+(b(b-c)/a)U$. The discriminant is $(ac)^2$. An isomorphism
extends to a permutation of the factors of $\mathbf Q^3$; conversely a
permutation carrying one lattice onto another gives an isomorphism.
Testing the two nonconstant generators in both directions therefore
identifies precisely the isomorphic orders. At index $30$ the five
representatives $(a,b,c)$ are $(1,0,30),(2,0,15),(3,0,10),(5,0,6)$
and $(6,2,5)$.

Source: M. M. Wood, [Asymptotics for number fields and class groups](https://swc-math.github.io/aws/2014/2014WoodNotes.pdf#page=29),
§11.1, Exercise 11.3 and equations (7)–(9), pp. 28–29. The exercise includes
the split cubic ring. The bounded order census is derived here. -/
public theorem split_cubic_orders_of_discriminant_at_most_nine_hundred :
    let H := ℕ × ℕ × ℕ
    let V := ℤ × ℤ × ℤ
    let B (h : H) (z i j : ℤ) : V :=
      let (a, b, c) := h
      (z + a * i + b * j, z + c * j, z)
    let test (h : H) (v : V) : Bool :=
      let (a, b, c) := h
      let (x, y, z) := v
      decide ((c : ℤ) ∣ y - z ∧ (a : ℤ) ∣ x - z - b * ((y - z) / c))
    let pe (u : Fin 6) (v : V) : V :=
      let (x, y, z) := v
      ![(x, y, z), (y, x, z), (z, y, x), (x, z, y), (y, z, x), (z, x, y)] u
    let inc (u : Fin 6) (h g : H) : Bool :=
      test g (pe u (B h 0 1 0)) && test g (pe u (B h 0 0 1))
    let iso (u : Fin 6) (h g : H) : Bool := inc u h g && inc (![0, 1, 2, 3, 5, 4] u) g h
    let eqv (h g : H) : Bool := decide (∃ u : Fin 6, iso u h g = true)
    let key (h : H) : ℕ := h.1 * 31 * 31 + h.2.1 * 31 + h.2.2
    let good (a b c : ℕ) : Bool := decide ((a : ℤ) ∣ (b : ℤ) * (b - c))
    let P (n : ℕ) : Finset H :=
      ((range n).filter fun a => a + 1 ∣ n).biUnion fun a =>
        ((range (a + 1)).filter fun b => good (a + 1) b (n / (a + 1))).image fun b =>
          (a + 1, b, n / (a + 1))
    let R (n : ℕ) : Finset H :=
      (P n).filter fun h => ∀ g ∈ P n, eqv h g = true → key h ≤ key g
    let aut (g : H) : ℕ := ((univ : Finset (Fin 6)).filter fun u => iso u g g).card
    (∀ a b c : ℕ,
        0 < c → ∀ v : V, test (a, b, c) v = true ↔ ∃ z i j : ℤ, v = B (a, b, c) z i j) ∧
      (∀ a b c : ℕ,
          0 < c →
            ((∀ v w : V,
                test (a, b, c) v = true →
                  test (a, b, c) w = true → test (a, b, c) (v * w) = true) ↔
              good a b c = true)) ∧
        (∀ a b c : ℤ, (Matrix.det !![1, a, b; 1, 0, c; 1, 0, 0]) ^ 2 = (a * c) ^ 2) ∧
          (∀ u : Fin 6,
              ∀ h g : H,
                h.2.2 ≠ 0 →
                  g.2.2 ≠ 0 →
                    (iso u h g = true ↔
                      ∀ v : V, test h v = true ↔ test g (pe u v) = true)) ∧
            (∀ i : Fin 30,
                ∀ a b c : ℕ,
                  (a, b, c) ∈ P (i.val + 1) ↔
                    0 < a ∧ 0 < c ∧ b < a ∧ a * c = i.val + 1 ∧ good a b c = true) ∧
              (∀ i : Fin 30,
                  ∀ h ∈ P (i.val + 1),
                    ((R (i.val + 1)).filter fun g => eqv h g).card = 1) ∧
                R 30 = {(1, 0, 30), (2, 0, 15), (3, 0, 10), (5, 0, 6), (6, 2, 5)} ∧
                  (∑ i : Fin 30, (P (i.val + 1)).card) = 222 ∧
                    (∑ i : Fin 30, (R (i.val + 1)).card) = 61 ∧
                      (∑ i : Fin 30, ((R (i.val + 1)).filter fun h => aut h = 1).card) =
                          17 ∧
                        (∑ i : Fin 30, ((R (i.val + 1)).filter fun h => aut h = 2).card) =
                            38 ∧
                          (∑ i : Fin 30,
                              ((R (i.val + 1)).filter fun h => aut h = 6).card) =
                            6 := by
  intro H V B test pe inc iso eqv key gd P R au
  have tv (h : H) (v : V) : test h v = true ↔ belong h v := by
    obtain ⟨a, b, c⟩ := h
    obtain ⟨x, y, z⟩ := v; exact decide_eq_true_iff
  have g (a b c : ℕ) : gd a b c = true ↔ good (a, b, c) := decide_eq_true_iff
  have t (u : Fin 6) (h k : H) : inc u h k = contained u h k := by
    apply Bool.eq_iff_iff.mpr
    change
      (test k (pe u (B h 0 1 0)) && test k (pe u (B h 0 0 1))) = true ↔
        decide (belong k (perm u (basic h 0 1 0)) ∧ belong k (perm u (basic h 0 0 1))) =
          true
    simp only [Bool.and_eq_true, decide_eq_true_eq, tv]; rfl
  have is (u : Fin 6) (h k : H) : iso u h k = matchP u h k := by
    dsimp only [iso, matchP]
    rw [t, t]; rfl
  have ev (h k : H) : eqv h k = equivB h k := by dsimp only [eqv, equivB]; simp only [is]
  have pp (n : ℕ) : P n = pool n := by dsimp only [P, pool]; congr 1
  have rr (n : ℕ) : R n = keep n := by dsimp only [R, keep]; simp only [pp, ev]; rfl
  have uu (h : H) : au h = aut h := by dsimp only [au, aut]; simp only [is]
  refine ⟨?_, ?_, detBasis, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c cn v; exact (tv ..).trans (basis cn.ne' v)
  · intro a b c cn; simp only [tv, g]; exact closure _ _ _ cn.ne'
  · intro u h k hc kc; rw [is]; simp only [tv]; exact matchesOrder u h k hc kc
  · intro i a b c; rw [pp, g]; exact member (by omega) ..
  · intro i; simp only [pp, rr, ev]; exact (certificate i).2
  · rw [rr]; exact atThirty
  · simp only [pp, rr, uu]; exact summary


end SplitCubicOrder
