/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Point counts and zeta numerators of quadratic Artin–Schreier tails
-/
namespace QuadraticArtinSchreierTails
open Finset
private def p : Fin 5 → ℕ :=
  ![5, 5, 7, 7, 7]

private def n : Fin 5 → ℕ :=
  ![1, 2, 1, 2, 3]

private instance instTailPrime (t : Fin 5) : Fact (p t).Prime :=
  ⟨by fin_cases t <;> decide⟩

private abbrev F (t : Fin 5) :=
  ZMod (p t)

private abbrev V (t : Fin 5) :=
  F t × F t × F t

private def ok (t : Fin 5) (v : V t) : Prop :=
  (n t = 1 → v.2.1 = 0) ∧ (n t ≤ 2 → v.2.2 = 0)

private instance instTailOk (t : Fin 5) (v : V t) : Decidable (ok t v) := by
  unfold ok
  infer_instance

private def space (t : Fin 5) : Finset (V t) :=
  univ.filter (ok t)

private def sq (t : Fin 5) (v : V t) : V t :=
  let (a, b, c) := v
  if n t = 1 then (a ^ 2, 0, 0)
  else
    if n t = 2 then (a ^ 2 - b ^ 2, 2 * a * b - (if p t = 5 then b ^ 2 else 0), 0)
    else
      (a ^ 2 - 2 * b * c + c ^ 2, 2 * a * b - c ^ 2,
        b ^ 2 + 2 * a * c - 2 * b * c + c ^ 2)

private def as (t : Fin 5) (v : V t) : V t :=
  let (_, b, c) := v
  if n t = 1 then 0
  else
    if n t = 2 then (if p t = 5 then -b else 0, -2 * b, 0)
    else (4 * b + 6 * c, b, 3 * b + 3 * c)

private def trace (t : Fin 5) (v : V t) : F t :=
  let (a, b, c) := v
  if n t = 1 then a
  else if n t = 2 then 2 * a - (if p t = 5 then b else 0) else 3 * a - b + c

private def sectionV (t : Fin 5) (v : V t) : F t × F t :=
  if n t = 1 then (0, 0)
  else if n t = 2 then (-v.2.1 / 2, 0) else (v.2.1, v.2.2 / 3 - v.2.1)

private def rhs (t : Fin 5) (d c : F t) (x : V t) : V t :=
  let v := sq t x
  (d * v.1 + c, d * v.2.1, d * v.2.2)

private def src {K : Type*} [Field K] (t : Fin 5) (f : F t →+* K) (z : K) (v : V t) : K :=
  f v.1 + f v.2.1 * z + f v.2.2 * z ^ 2

private def relation {K : Type*} [Field K] (t : Fin 5) (z : K) : Prop :=
  if n t = 1 then z = 0
  else if n t = 2 then z ^ 2 = -1 - (if p t = 5 then z else 0) else z ^ 3 = -1 - z ^ 2

private lemma maps {K : Type*} [Field K] (t : Fin 5) [CharP K (p t)] (f : F t →+* K)
    (z : K) (rel : relation t z) (x : V t) (h : ok t x) :
    src t f z (sq t x) = (src t f z x) ^ 2 ∧
      src t f z (as t x) = (src t f z x) ^ (p t) - src t f z x := by
  obtain ⟨a, b, c⟩ := x
  have fr (a : F t) : (f a) ^ (p t) = f a := by rw [← map_pow]; exact congrArg f (by simp)
  have fro :
    (src t f z (a, b, c)) ^ (p t) = f a + f b * z ^ (p t) + f c * (z ^ (p t)) ^ 2 := by
    dsimp [src]; rw [add_pow_char, add_pow_char, mul_pow, mul_pow, fr, fr, fr]; ring
  rw [fro]
  fin_cases t <;> dsimp [n, p, relation, ok] at rel h <;> dsimp [src, sq, as, n, p]
  · obtain ⟨hb, hc⟩ := h; subst z; simp
  · have hc : c = 0 := h.2 (by decide); subst c
    have z5 : z ^ 5 = -1 - z := by linear_combination (z ^ 3 - z ^ 2 + 1) * rel
    simp [z5, map_ofNat]; constructor
    · linear_combination -(f b) ^ 2 * rel
    · ring
  · subst z; simp
  · have hc : c = 0 := h.2 (by decide); subst c
    have z7 : z ^ 7 = -z := by linear_combination (z ^ 5 - z ^ 3 + z) * rel
    simp [z7, map_ofNat]; constructor
    · linear_combination -(f b) ^ 2 * rel
    · ring
  · have seven : (7 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 7)
    have z7 : z ^ 7 = 4 + 2 * z + 3 * z ^ 2 := by
      linear_combination (z ^ 4 - z ^ 3 + z ^ 2 - 2 * z + 3) * rel - (1 + z ^ 2) * seven
    have z14 : z ^ 7 * z ^ 7 = 6 + 4 * z ^ 2 := by
      rw [z7]
      linear_combination (9 * z + 3) * rel + (3 * z ^ 2 + z + 1) * seven
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; constructor
    · linear_combination ((-2 * f b * f c) - (f c) ^ 2 * (z - 1)) * rel
    · rw [pow_two (z ^ 7), z14, z7]; ring

private lemma linearRhs {K : Type*} [Field K] (t : Fin 5) (f : F t →+* K) (z : K)
    (x : V t) (d c : F t) : src t f z (rhs t d c x) = f d * src t f z (sq t x) + f c := by
  dsimp only [src, rhs]; simp only [map_add, map_mul]; ring

private lemma properties :
    ∀ t : Fin 5,
      (∀ x : V t,
          ok t x →
            ok t (sq t x) ∧
              ok t (as t x) ∧ trace t (as t x) = 0 ∧ sectionV t (as t x) = x.2) ∧
        (∀ v : V t,
          ok t v → trace t v = 0 → ok t (0, sectionV t v) ∧ as t (0, sectionV t v) = v) :=
  by intro t; fin_cases t <;> decide +kernel

private def fibers (t : Fin 5) (v : V t) : Finset (V t) :=
  (space t).filter fun y => as t y = v

private lemma fiberCount (t : Fin 5) (v : V t) (h : ok t v) :
    (fibers t v).card = if trace t v = 0 then p t else 0 := by
  by_cases ht : trace t v = 0
  · rw [ite_eq_left ht]
    let e : F t ≃ ↥(fibers t v) :=
      {
        toFun := fun a =>
          ⟨(a, sectionV t v),
            mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, ((properties t).2 v h ht).1⟩,
                ((properties t).2 v h ht).2⟩⟩,
        invFun := fun x => x.val.1, left_inv := fun _ => rfl,
        right_inv := by
          intro x; apply Subtype.ext; refine Prod.ext rfl ?_
          change sectionV t v = x.val.2
          have y := (properties t).1 x.val (mem_filter.mp (mem_filter.mp x.property).1).2
          exact (congrArg (sectionV t) (mem_filter.mp x.property).2).symm.trans y.2.2.2 }
    simpa only [ZMod.card, Fintype.card_coe] using (Fintype.card_congr e).symm
  · rw [ite_eq_right ht, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro y hy
    obtain ⟨hm, e⟩ := mem_filter.mp hy
    exact ht (e ▸ ((properties t).1 y (mem_filter.mp hm).2).2.2.1)

private def hist (t : Fin 5) (u : F t) : ℕ :=
  ((space t).filter fun x => trace t (sq t x) = u).card

private def moments (t : Fin 5) (d c : F t) : ℕ :=
  1 + p t * hist t (-n t * c / d)

private def points (t : Fin 5) (d c : F t) : ℕ :=
  1 + ∑ x ∈ space t, (fibers t (rhs t d c x)).card

private lemma reduceCount (t : Fin 5) (d c : F t) (hd : d ≠ 0) :
    points t d c = moments t d c := by
  have e (x : V t) (hx : x ∈ space t) :
    (fibers t (rhs t d c x)).card =
      (if trace t (sq t x) = -(n t : F t) * c / d then p t else 0) := by
    have hz := ((properties t).1 x (mem_filter.mp hx).2).1; rw [fiberCount]; swap
    · exact
        ⟨fun hn => by change d * (sq t x).2.1 = 0; rw [hz.1 hn, mul_zero], fun hn => by
          change d * (sq t x).2.2 = 0; rw [hz.2 hn, mul_zero]⟩
    have tr : trace t (rhs t d c x) = d * trace t (sq t x) + (n t : F t) * c := by
      fin_cases t <;> dsimp [trace, rhs, p, n] <;> ring
    rw [tr]; apply ite_congr ?_ (fun _ => rfl) (fun _ => rfl); apply propext
    rw [eq_div_iff hd]; constructor <;> intro H <;> linear_combination H
  unfold points moments hist; rw [sum_congr rfl e]; rw [← sum_filter]; simp [mul_comm]

private def cls (t : Fin 5) (d c : F t) : Fin 3 :=
  if c = 0 then 0 else if ∃ s : Fin (p t), c * (s.val : F t) ^ 2 = d then 1 else 2

private def tab (t : Fin 5) (u : Fin 3) : ℕ :=
  (![![6, 11, 1], ![6, 31, 31], ![8, 1, 15], ![92, 43, 43], ![344, 295, 393]] t) u

private lemma atLevel (t : Fin 5) (d c : F t) (hd : d ≠ 0) :
    points t d c = tab t (cls t d c) := by
  rw [reduceCount _ _ _ hd]
  exact
    (by decide +kernel :
        ∀ t : Fin 5, ∀ d c : F t, d ≠ 0 → moments t d c = tab t (cls t d c))
      t d c hd

private lemma actualCount {K : Type*} [Field K] (t : Fin 5) [CharP K (p t)]
    (f : F t →+* K) (z : K) (rel : relation t z)
    (chart : Function.Bijective (fun v : ↥(space t) => src t f z v.val)) (d c : F t)
    (hd : d ≠ 0) :
    1 + Nat.card { xy : K × K // xy.2 ^ (p t) - xy.2 = f d * xy.1 ^ 2 + f c } =
      tab t (cls t d c) := by
  let T := Σ x : ↥(space t), ↥(fibers t (rhs t d c x.val))
  let pair (v : T) : K × K := (src t f z v.1.val, src t f z v.2.val)
  have prop (v : T) : (pair v).2 ^ (p t) - (pair v).2 = f d * (pair v).1 ^ 2 + f c := by
    have hx : ok t v.1.val := (mem_filter.mp v.1.property).2
    obtain ⟨hy, he⟩ := mem_filter.mp v.2.property
    change (src t f z v.2.val) ^ _ - _ = f d * (src t f z v.1.val) ^ 2 + _
    rw [← (maps t f z rel _ (mem_filter.mp hy).2).2, ← (maps t f z rel _ hx).1, ←
      linearRhs, he]
  have inj {x y : V t} (hx : x ∈ space t) (hy : y ∈ space t)
    (h : src t f z x = src t f z y) : x = y :=
    congrArg Subtype.val (chart.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  let emb (v : T) : { xy : K × K // xy.2 ^ (p t) - xy.2 = f d * xy.1 ^ 2 + f c } :=
    ⟨pair v, prop v⟩
  have one : Function.Injective emb := by
    rintro ⟨x, y⟩ ⟨u, v⟩ e
    have a := congrArg (fun t => t.val.1) e; have b := congrArg (fun t => t.val.2) e
    have xu : x = u := Subtype.ext (inj x.property u.property a); subst u
    have yv : y = v :=
      Subtype.ext (inj (mem_filter.mp y.property).1 (mem_filter.mp v.property).1 b)
    subst v; rfl
  have onto : Function.Surjective emb := by
    rintro ⟨⟨a, b⟩, h⟩; obtain ⟨x, rfl⟩ := chart.2 a; obtain ⟨y, rfl⟩ := chart.2 b
    let u := rhs t d c x.val
    have hx := (mem_filter.mp x.property).2; have hy := (mem_filter.mp y.property).2
    have o := ((properties t).1 x.val hx).1
    have ou : ok t u :=
      ⟨fun hn => by change d * (sq t x.val).2.1 = 0; rw [o.1 hn, mul_zero], fun hn => by
        change d * (sq t x.val).2.2 = 0; rw [o.2 hn, mul_zero]⟩
    have eq : as t y.val = u := by
      apply
        inj (mem_filter.mpr ⟨mem_univ _, ((properties t).1 _ hy).2.1⟩)
          (mem_filter.mpr ⟨mem_univ _, ou⟩)
      rw [(maps t f z rel _ hy).2, linearRhs, (maps t f z rel _ hx).1]; exact h
    exact ⟨⟨x, ⟨y.val, mem_filter.mpr ⟨y.property, eq⟩⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective emb ⟨one, onto⟩), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [show
      (∑ x : ↥(space t), (fibers t (rhs t d c x.val)).card) =
        ∑ x ∈ space t, (fibers t (rhs t d c x)).card
      from sum_coe_sort _ (fun x => (fibers t (rhs t d c x)).card)]
  exact atLevel t d c hd

private def seqN (s : Bool) (u : Fin 3) (j : ℕ) : ℤ :=
  if s then ([tab 2 u, tab 3 u, tab 4 u] : List ℕ)[j]?.getD 0
  else ([tab 0 u, tab 1 u] : List ℕ)[j]?.getD 0

private def vect (s : Bool) (u : Fin 3) : List ℤ :=
  if s then
    ![[1, 0, 21, 0, 147, 0, 343], [1, -7, 21, -49, 147, -343, 343],
        [1, 7, 21, 49, 147, 343, 343]]
      u
  else ![[1, 0, -10, 0, 25], [1, 5, 15, 25, 25], [1, -5, 15, -25, 25]] u

private def zc (s : Bool) (u : Fin 3) (j : ℕ) : ℤ :=
  (vect s u)[j]?.getD 0

private lemma recover (s : Bool) (u : Fin 3) (P : ℕ → ℤ) :
    let p : ℤ := if s then 7 else 5
    let g : ℕ := if s then 3 else 2
    P 0 = 1 →
      (∀ i ≤ 2 * g, g < i → P i = p ^ (i - g) * P (2 * g - i)) →
        (∀ k < g,
            (k + 1 : ℕ) * P (k + 1) =
              ∑ j ∈ range (k + 1), (seqN s u j - p ^ (j + 1) - 1) * P (k - j)) →
          ∀ i ≤ 2 * g, P i = zc s u i := by
  intro p g z sym rec
  have init : zc s u 0 = 1 := (by decide +kernel : ∀ s u, zc s u 0 = 1) s u
  have c :
    ∀ k : Fin g,
      (k.val + 1 : ℕ) * zc s u (k.val + 1) =
        ∑ j ∈ range (k.val + 1), (seqN s u j - p ^ (j + 1) - 1) * zc s u (k.val - j) :=
    by cases s <;> fin_cases u <;> decide +kernel
  have low (k : ℕ) (h : k ≤ g) : P k = zc s u k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact z.trans init.symm
      | succ k =>
        have y := rec k (by omega); have eq := c ⟨k, by omega⟩
        apply (mul_left_cancel₀ (show ((k + 1 : ℕ) : ℤ) ≠ 0 by positivity)); rw [y, eq]
        apply sum_congr rfl; intro j _; rw [ih (k - j) (by omega) (by omega)]
  intro i hi; by_cases h : i ≤ g; · exact low i h
  rw [sym i hi (by omega), low _ (by omega)]
  have all :
    ∀ i : Fin (2 * g + 1),
      g < i.val → p ^ (i.val - g) * zc s u (2 * g - i.val) = zc s u i.val :=
    by cases s <;> fin_cases u <;> decide +kernel
  exact all ⟨i, by omega⟩ (show g < i from Nat.lt_of_not_ge h)

private lemma chartCount (t : Fin 5) (K : Type*) [Field K] [CharP K (p t)] (f : F t →+* K)
    (z : K) (h : relation t z)
    (chart : Function.Bijective (fun x : { v : V t // ok t v } => src t f z x.val))
    (d c : F t) (hd : d ≠ 0) :
    1 + Nat.card { xy : K × K // xy.2 ^ (p t) - xy.2 = f d * xy.1 ^ 2 + f c } =
      tab t (cls t d c) := by
  apply actualCount t f z h _ d c hd; constructor
  · intro v w eq
    let okv : { v : V t // ok t v } := ⟨v.val, (mem_filter.mp v.property).2⟩
    let okw : { v : V t // ok t v } := ⟨w.val, (mem_filter.mp w.property).2⟩
    exact
      Subtype.ext
        (congrArg (fun a : { v : V t // ok t v } => a.val)
          (chart.1 (a₁ := okv) (a₂ := okw) eq))
  · intro y; obtain ⟨⟨v, hv⟩, eq⟩ := chart.2 y
    exact ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩, eq⟩

/-- **Zeta numerators of quadratic Artin–Schreier tails at five and seven.**
For $p=5,7$, let $d,c\in\mathbf F_p$ with $d\ne0$ and take the smooth projective
completion of $y^p-y=dx^2+c$. Write its zeta function as
$P(T)/((1-T)(1-pT))$. When $c=0$, the numerators are $(1-5T^2)^2$ at five and
$(1+7T^2)^3$ at seven. When $c\ne0$ and $d/c$ is a square, they are respectively
$1+5T+15T^2+25T^3+25T^4$ and $1-7T+21T^2-49T^3+147T^4-343T^5+343T^6$.
For nonsquare $d/c$ substitute $-T$ for $T$ in the corresponding polynomial.
These curves are specified over the prime field, without asserting a particular
descent for the special component of a Kummer cover.

Use one point at infinity, genus $g=(p-1)/2$, and the curve zeta function's
reciprocity and point-count identities. For degree $r\le g$, use the power basis
in the extension field. At five the quadratic generator satisfies $z^2+z+1=0$;
at seven use $z^2+1=0$ and $z^3+z^2+1=0$ in degrees two and three. In degree one
take $z=0$ and only the constant coefficient. For each $x$, the equation for $y$
has $p$ solutions if the trace of $dx^2+c$ is zero, and none otherwise.
In degrees one and two the counts at five are $6,6$ for $c=0$, $11,31$ in the square
case and $1,31$ in the nonsquare case. At seven the counts in degrees one through
three are respectively $8,92,344$; $1,43,295$; and $15,43,393$.

Source: I. Bouw and S. Wewers, [Group actions on curves and the lifting problem](https://swc-math.github.io/aws/2012/2012BouwWewersNotesPreliminary.pdf#page=29),
Example 3.8, equation (10), pp. 29–30. The notes identify the normalized special
component and its genus. The finite-field forms, counts and zeta numerators are derived here.
-/
public theorem zeta_numerators_of_quadratic_artin_schreier_tails_at_five_and_seven :
    let p : Fin 5 → ℕ := ![5, 5, 7, 7, 7]
    let n : Fin 5 → ℕ := ![1, 2, 1, 2, 3]
    let T (t : Fin 5) (u : Fin 3) : ℕ :=
      (![![6, 11, 1], ![6, 31, 31], ![8, 1, 15], ![92, 43, 43], ![344, 295, 393]] t) u
    (∀ (t : Fin 5) (K : Type) [Field K] [CharP K (p t)] (f : ZMod (p t) →+* K) (z : K),
        (if n t = 1 then z = 0
          else
            if n t = 2 then z ^ 2 = -1 - (if p t = 5 then z else 0)
            else z ^ 3 = -1 - z ^ 2) →
          Function.Bijective
              (fun x :
                  { v : ZMod (p t) × ZMod (p t) × ZMod (p t) //
                    (n t = 1 → v.2.1 = 0) ∧ (n t ≤ 2 → v.2.2 = 0) } =>
                f x.val.1 + f x.val.2.1 * z + f x.val.2.2 * z ^ 2) →
            ∀ d c : ZMod (p t),
              d ≠ 0 →
                1 +
                    Nat.card
                      { xy : K × K // xy.2 ^ (p t) - xy.2 = f d * xy.1 ^ 2 + f c } =
                  T t
                    (if c = 0 then 0
                    else
                      if ∃ s : Fin (p t), c * (s.val : ZMod (p t)) ^ 2 = d then 1
                      else 2)) ∧
      (∀ s : Bool,
        ∀ u : Fin 3,
          ∀ P : ℕ → ℤ,
            let q : ℤ := if s then 7 else 5
            let g : ℕ := if s then 3 else 2
            let N (j : ℕ) : ℤ :=
              if s then ([T 2 u, T 3 u, T 4 u] : List ℕ)[j]?.getD 0
              else ([T 0 u, T 1 u] : List ℕ)[j]?.getD 0
            P 0 = 1 →
              (∀ i ≤ 2 * g, g < i → P i = q ^ (i - g) * P (2 * g - i)) →
                (∀ k < g,
                    (k + 1 : ℕ) * P (k + 1) =
                      ∑ j ∈ range (k + 1), (N j - q ^ (j + 1) - 1) * P (k - j)) →
                  ∀ i ≤ 2 * g,
                    P i =
                      ((if s then
                                ![[1, 0, 21, 0, 147, 0, 343],
                                    [1, -7, 21, -49, 147, -343, 343],
                                    [1, 7, 21, 49, 147, 343, 343]]
                                  u
                              else
                                ![[1, 0, -10, 0, 25], [1, 5, 15, 25, 25],
                                    [1, -5, 15, -25, 25]]
                                  u) :
                              List ℤ)[i]?.getD
                        0) :=
  by intro p n T; exact ⟨fun t K _ _ => chartCount t K, recover⟩


end QuadraticArtinSchreierTails
