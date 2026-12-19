/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Monomial heights of diagonal cubics on six primes
-/
namespace DiagonalCubicHeights
open Finset
private abbrev J :=
  ZMod 3

private abbrev P :=
  Fin 6

private abbrev I :=
  Fin 32

private abbrev W :=
  Fin 243

private abbrev V :=
  J → ℕ

private def prime : P → ℕ :=
  ![2, 3, 5, 7, 11, 13]

private lemma primes : (∀ p : P, (prime p).Prime) ∧ Function.Injective prime := by
  decide +kernel

private def sign (i : I) (p : P) : J :=
  if p.val = 0 then 1 else if i.val.testBit (p.val - 1) then 2 else 1

private def shift (w : W) (p : P) : J :=
  if p.val = 0 then 0 else ((w.val / 3 ^ (p.val - 1)) % 3 : ℕ)

private def exponent (i : I) (w : W) (p : P) (j : J) : J :=
  sign i p * j + shift w p

private def product (f : P → ℕ) : ℕ :=
  ∏ p : P, (prime p) ^ (f p)

private def model (i : I) (w : W) : V := fun j =>
  product (fun p => (exponent i w p j).val)

private def height (v : V) : ℕ :=
  max (v 0) (max (v 1) (v 2))

private def mn : I → ℕ :=
  ![38115, 39325, 39325, 42588, 46475, 40425, 34650, 44044, 35035, 47775, 39039, 33124,
    40898, 38025, 53361, 36300, 35574, 40898, 37180, 33124, 40898, 35574, 59150, 41405,
    34650, 37180, 44044, 33033, 40425, 31850, 42588, 48510]

private def best : I → W :=
  ![68, 141, 141, 52, 195, 52, 181, 170, 129, 106, 199, 62, 98, 170, 74, 129, 123, 52,
    145, 116, 44, 116, 74, 183, 139, 98, 52, 145, 52, 193, 141, 141]

private lemma positive (f : P → ℕ) : 0 < product f :=
  Finset.prod_pos (fun p _ => pow_pos (primes.1 p).pos _)

private lemma valProd (f : P → ℕ) (p : P) : (product f).factorization (prime p) = f p := by
  rw [product,
    Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (primes.1 j).ne_zero),
    sum_eq_single p]
  · exact Nat.factorization_pow_self (primes.1 _)
  · intro j _ hj
    rw [(primes.1 j).factorization_pow,
      Finsupp.single_eq_of_ne (fun e => hj (primes.2 e.symm))]
  · simp

private lemma prodDvd (n : ℕ) (hn : 0 < n) (f : P → ℕ)
    (h : ∀ p : P, f p ≤ n.factorization (prime p)) : product f ∣ n := by
  apply (Nat.factorization_le_iff_dvd (positive f).ne' hn.ne').mp; intro t
  by_cases eq : ∃ p : P, prime p = t
  · obtain ⟨p, rfl⟩ := eq; rw [valProd]; exact h p
  · rw [product,
      Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (primes.1 j).ne_zero),
      sum_eq_zero]
    · exact Nat.zero_le _
    · intro j _
      rw [(primes.1 j).factorization_pow,
        Finsupp.single_eq_of_ne (fun e => eq ⟨j, e.symm⟩)]

private def related (x y : V) : Prop :=
  ∃ σ : J ≃ J,
    ∃ c d : ℕ,
      0 < c ∧
        0 < d ∧ ∀ j : J, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ c * x (σ j) * u ^ 3 = d * y j * v ^ 3

private def starts (x : V) : Prop :=
  ∃ f : P → J ≃ J, ∀ j : J, x j = product (fun p => (f p j).val)

private lemma slope (e : J ≃ J) : ∃ a : J, a ≠ 0 ∧ ∀ j : J, e j = a * j + e 0 := by
  exact (by decide +kernel : ∀ e : J ≃ J, ∃ a : J, a ≠ 0 ∧ ∀ j : J, e j = a * j + e 0) e

private lemma coordS :
    (∀ i : I, sign i 0 = 1 ∧ ∀ p : P, sign i p ≠ 0) ∧
      (∀ w : W, shift w 0 = 0) ∧ Function.Injective sign ∧ Function.Injective shift :=
  by decide +kernel

private lemma allS (a b : P → J) (a0 : a 0 = 1) (b0 : b 0 = 0) (ha : ∀ p, a p ≠ 0) :
    ∃ i : I, ∃ w : W, sign i = a ∧ shift w = b := by
  have A :
    ∀ f : Fin 5 → Bool, ∃ i : I, ∀ j : Fin 5, sign i j.succ = if f j then 2 else 1 := by
    decide +kernel
  have B : ∀ f : Fin 5 → J, ∃ w : W, ∀ j : Fin 5, shift w j.succ = f j := by
    decide +kernel
  obtain ⟨i, hi⟩ := A (fun j => decide (a j.succ = 2))
  obtain ⟨w, hw⟩ := B (fun j => b j.succ); refine ⟨i, w, ?_, ?_⟩
  · funext j; refine Fin.cases ((coordS.1 i).1.trans a0.symm) (fun j => ?_) j; rw [hi]
    have v := ha j.succ
    exact
      (by decide +kernel : ∀ x : J, x ≠ 0 → (if decide (x = 2) = true then 2 else 1) = x)
        _ v
  · funext j; exact Fin.cases ((coordS.2.1 w).trans b0.symm) hw j

private lemma classify (x : V) (h : starts x) :
    ∃ i : I, ∃ w : W, ∃ σ : J ≃ J, ∀ j : J, x (σ j) = model i w j := by
  obtain ⟨f, hx⟩ := h; let σ : J ≃ J := (f 0).symm
  let g (p : P) : J ≃ J := σ.trans (f p); choose a ha eq using fun p => slope (g p)
  have e : (∀ j : J, g 0 j = j) := fun j => (f 0).apply_symm_apply j
  have b0 : g 0 0 = 0 := e 0
  have a0 : a 0 = 1 := by
    have v := eq 0 1; rw [e, b0, mul_one, add_zero] at v
    exact v.symm
  obtain ⟨i, w, as, bs⟩ := allS a (fun p => g p 0) a0 b0 ha; refine ⟨i, w, σ, ?_⟩
  intro j; rw [hx]; unfold model; congr 1; funext p
  change (g p j).val = (sign i p * j + shift w p).val
  rw [eq, congrFun as p, congrFun bs p]

private lemma modelStart (i : I) (w : W) : starts (model i w) := by
  have perm (p : P) : Function.Bijective (exponent i w p) := by
    exact
      (by decide +kernel : ∀ a b : J, a ≠ 0 → Function.Bijective (fun j : J => a * j + b))
        _ _ ((coordS.1 i).2 p)
  exact ⟨fun p => Equiv.ofBijective _ (perm p), fun _ => rfl⟩

private lemma unique (i h : I) (w v : W) (σ : J ≃ J)
    (eq : ∀ j : J, model i w (σ j) = model h v j) : i = h ∧ w = v := by
  have row (p : P) (j : J) : exponent i w p (σ j) = exponent h v p j := by
    apply ZMod.val_injective
    exact
      (valProd _ _).symm.trans
        ((congrArg (fun n : ℕ => n.factorization (prime p)) (eq j)).trans (valProd _ _))
  have sid (j : J) : σ j = j := by
    have t := row 0 j
    simpa [exponent, sign, shift] using t
  have b : shift w = shift v := by
    funext p; have t := row p 0
    simpa [sid, exponent] using t
  have a : sign i = sign h := by
    funext p; have t := row p 1
    simpa [sid, exponent, b] using t
  exact ⟨coordS.2.2.1 a, coordS.2.2.2 b⟩

private lemma sameClass (i : I) (u w : W) : related (model i u) (model i w) := by
  let e := exponent i u; let f := exponent i w
  let k : P → ℕ := fun p => (shift w p - shift u p).val
  have ek (p : P) (j : J) :
    (e p j).val + k p = (f p j).val + 3 * (((e p j).val + k p) / 3) := by
    have h : e p j + (k p : J) = f p j := by simp [e, f, k, exponent]
    have z := congrArg ZMod.val h; rw [ZMod.val_add] at z; unfold k at z
    simp only [ZMod.natCast_zmod_val] at z
    change ((e p j).val + k p) % 3 = (f p j).val at z; omega
  refine ⟨Equiv.refl J, product k, 1, positive _, by decide, ?_⟩; intro j
  refine ⟨1, product (fun p => ((e p j).val + k p) / 3), by decide, positive _, ?_⟩
  simp only [Equiv.refl_apply, one_pow, mul_one, one_mul]; unfold model product
  rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]; apply prod_congr rfl
  intro p _; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
  change k p + (e p j).val = (f p j).val + ((e p j).val + k p) / 3 * 3; have h := ek p j
  omega

private lemma residue {x y : V} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (rel : related x y) :
    ∃ σ : J ≃ J,
      ∃ k : P → J,
        ∀ p j,
          ((y j).factorization (prime p) : J) =
            ((x (σ j)).factorization (prime p) : J) + k p := by
  obtain ⟨σ, c, d, hc, hd, h⟩ := rel
  refine
    ⟨σ, fun p =>
      ((c.factorization (prime p) : ℕ) : J) - ((d.factorization (prime p) : ℕ) : J), ?_⟩
  intro p j; obtain ⟨u, v, hu, hv, eq⟩ := h j
  have a := congrArg (fun n : ℕ => ((n.factorization (prime p) : ℕ) : J)) eq
  simp only [Nat.factorization_mul (mul_pos hc (hx _)).ne' (pow_pos hu _).ne',
    Nat.factorization_mul (mul_pos hd (hy _)).ne' (pow_pos hv _).ne',
    Nat.factorization_mul hc.ne' (hx _).ne', Nat.factorization_mul hd.ne' (hy _).ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (3 : J) = 0 by decide, zero_mul,
    add_zero] at a
  linear_combination -a

private lemma valueModel (i : I) (w : W) (p : P) (j : J) :
    ((model i w j).factorization (prime p) : J) = exponent i w p j := by
  change ((product _).factorization _ : J) = _; rw [valProd, ZMod.natCast_zmod_val]

private lemma toW (b : P → J) (h : b 0 = 0) : ∃ w : W, shift w = b := by
  obtain ⟨_, w, _, e⟩ := allS (fun _ => 1) b rfl h (fun _ => one_ne_zero); exact ⟨w, e⟩

private lemma reduced (i : I) (u : W) (y : V) (pos : ∀ j, 0 < y j)
    (h : related (model i u) y) : ∃ w : W, ∃ σ : J ≃ J, ∀ j : J, model i w j ∣ y (σ j) := by
  obtain ⟨π, k, eq⟩ := residue (fun _ => positive _) pos h
  let b : P → J := fun p => shift u p + k p - sign i p * k 0
  have b0 : b 0 = 0 := by simp [b, sign, shift]
  obtain ⟨w, hw⟩ := toW b b0; let σ : J ≃ J := (Equiv.addRight (-k 0)).trans π.symm
  refine ⟨w, σ, ?_⟩; intro j; apply prodDvd _ (pos _) _; intro p; have r := eq p (σ j)
  simp only [valProd, ZMod.natCast_zmod_val] at r
  have e : exponent i w p j = ((y (σ j)).factorization (prime p) : J) := by
    rw [r]
    change
      sign i p * j + shift w p = sign i p * (π (π.symm (j + -k 0))) + shift u p + k p
    rw [π.apply_symm_apply, congrFun hw]; unfold b; ring
  rw [e, ZMod.val_natCast]; exact Nat.mod_le ..

private lemma distinct (i h : I) (u w : W) (eq : related (model i u) (model h w)) :
    i = h := by
  obtain ⟨π, k, hh⟩ := residue (fun _ => positive _) (fun _ => positive _) eq
  have row (p : P) (j : J) : exponent h w p j = exponent i u p (π j) + k p := by
    simpa only [valProd, ZMod.natCast_zmod_val] using hh p j
  have p0 (j : J) : j = π j + k 0 := by simpa [exponent, shift, sign] using row 0 j
  apply coordS.2.2.1; funext p; have A := row p 1; have B := row p 0
  unfold exponent at A B; have one : π 1 = 1 - k 0 := eq_sub_of_add_eq (p0 1).symm
  have zero : π 0 = 0 - k 0 := eq_sub_of_add_eq (p0 0).symm; rw [one, mul_one] at A
  rw [zero, mul_zero, zero_add] at B; linear_combination B - A

private lemma leH (v : V) (j : J) : v j ≤ height v := by
  fin_cases j <;> simp [height, le_max_iff] <;> omega

private lemma monoH (x y : V) (π : J ≃ J) (h : ∀ j, x j ≤ y (π j)) :
    height x ≤ height y := by
  change max _ (max _ _) ≤ _; simp only [max_le_iff]
  exact ⟨(h 0).trans (leH y _), (h 1).trans (leH y _), (h 2).trans (leH y _)⟩

private lemma lowCheck (i : I) (w : W) :
    mn i ≤ height (model i w) ∧ (height (model i w) = mn i ↔ w = best i) := by
  have chk (i : I) :
    ∀ w : W, mn i ≤ height (model i w) ∧ (height (model i w) = mn i ↔ w = best i) := by
    fin_cases i
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact chk i w

private lemma minA (i : I) (y : V) (hy : ∀ j, 0 < y j) (h : related (model i 0) y) :
    mn i ≤ height y := by
  obtain ⟨w, σ, hw⟩ := reduced i _ y hy h
  exact (lowCheck i w).1.trans (monoH _ _ σ (fun j => Nat.le_of_dvd (hy _) (hw j)))

private lemma formExtreme :
    (univ.image mn).card = 22 ∧
      (∀ i : I, 31850 ≤ mn i ∧ mn i ≤ 59150) ∧
        (∃! i : I, mn i = 31850) ∧
          (∃! i : I, mn i = 59150) ∧
            ∀ i : I,
              (mn i = 31850 → univ.image (model i (best i)) = { 27885, 30492, 31850 }) ∧
                (mn i = 59150 → univ.image (model i (best i)) = { 8580, 53361, 59150 }) := by
  refine
    ⟨by decide +kernel, by decide +kernel, ⟨29, by decide +kernel, by decide +kernel⟩,
      ⟨22, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private lemma representatives (x : V) (hx : starts x) :
    ∃! iw : I × W, ∃ π : J ≃ J, ∀ j, x (π j) = model iw.1 iw.2 j := by
  obtain ⟨i, w, π, h⟩ := classify x hx; refine ⟨(i, w), ⟨π, h⟩, ?_⟩
  rintro ⟨i', w'⟩ ⟨σ, s⟩
  obtain ⟨e, v⟩ := unique i' i w' w (π.trans σ.symm) (fun j => by rw [← s, ← h]; simp)
  exact Prod.ext e v

private lemma equivH (x y : V) (π : J ≃ J) (eq : ∀ j, x (π j) = y j) :
    height x = height y :=
  le_antisymm (monoH x y π.symm (fun j => by rw [← eq, π.apply_symm_apply]))
    (monoH y x π (fun j => (eq j).symm.le))

private lemma bestUnique (i : I) (y : V) (hy : starts y) (rel : related (model i 0) y)
    (eq : height y = mn i) : ∃ π : J ≃ J, ∀ j, y (π j) = model i (best i) j := by
  obtain ⟨h, w, π, hy⟩ := classify y hy
  have r : related (model i 0) (model h w) := by
    obtain ⟨σ, c, d, hc, hd, m⟩ := rel
    refine ⟨π.trans σ, c, d, hc, hd, ?_⟩; intro j; obtain ⟨u, v, hu, hv, e⟩ := m (π j)
    exact ⟨u, v, hu, hv, by simpa only [Equiv.trans_apply, hy] using e⟩
  obtain rfl := distinct _ _ _ _ r
  have z := ((lowCheck i w).2).1 ((equivH _ _ π hy).symm.trans eq); subst w; exact ⟨π, hy⟩

/-- **Extremal monomial heights of diagonal plane cubics.** Consider the curves
$aX^3+bY^3+cZ^3=0$ with positive cube-free integral coefficients supported on
$S=\{2,3,5,7,11,13\}$. For each $p\in S$ require the three coefficient valuations to be
$0,1,2$ in some order; call these curves starting cubics. Give a rational diagonal equation
the height $\max(|a|,|b|,|c|)$ after primitive integral normalization. Minimize this height
under permutations, nonzero rational rescalings of the three variables and multiplication of
the equation by a nonzero rational scalar.

Up to permutation there are 7,776 starting cubics and 32 equivalence classes. In every class
exactly one starting cubic, up to permutation, attains the minimum. The 32 minima take 22
distinct values. The smallest is 31,850 and belongs only to the class of
$27885X^3+30492Y^3+31850Z^3=0$. The largest is 59,150 and belongs only to the class of
$8580X^3+53361Y^3+59150Z^3=0$. Only monomial transformations are allowed here; this is not a
minimum under arbitrary projective linear changes, or an assertion about the order of a
torsor.

Source: J. E. Cremona and B. Mazur, [Visualizing elements in the Shafarevich-Tate group](https://swc-math.github.io/aws/1999/99MazurCremonaV.pdf#page=3), 1999 Arizona Winter School materials, §2, pp. 2–3, the height problem for plane cubics and the discussion of diagonal cubics. The authors ask about unrestricted projective height versus conductor. The six-prime monomial extremum is a separate finite problem, not the bound asked for in the problem they pose in §2.
-/
public theorem minimal_monomial_heights_for_six_prime_diagonal_plane_cubics :
    let S : Fin 6 → ℕ := ![2, 3, 5, 7, 11, 13]
    let J := ZMod 3
    let V := J → ℕ
    let starts (x : V) : Prop :=
      ∃ v : Fin 6 → (J ≃ J), ∀ j : J, x j = ∏ p : Fin 6, (S p) ^ ((v p j).val)
    let rel (x y : V) : Prop :=
      ∃ σ : J ≃ J,
        ∃ c d : ℕ,
          0 < c ∧
            0 < d ∧
              ∀ j : J, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ c * x (σ j) * u ^ 3 = d * y j * v ^ 3
    let H (x : V) : ℕ := max (x 0) (max (x 1) (x 2))
    ∃ (P : Fin 32 → Fin 243 → V) (m : Fin 32 → ℕ) (w : Fin 32 → Fin 243),
      (∀ i v, starts (P i v)) ∧
        (∀ x : V,
            starts x →
              ∃! i : Fin 32 × Fin 243, ∃ π : J ≃ J, ∀ j : J, x (π j) = P i.1 i.2 j) ∧
          (∀ i h u v, rel (P i u) (P h v) ↔ i = h) ∧
            (∀ i,
                H (P i (w i)) = m i ∧
                  (∀ y : V, (∀ j, 0 < y j) → rel (P i 0) y → m i ≤ H y) ∧
                    (∀ y : V,
                      starts y →
                        rel (P i 0) y →
                          H y = m i → ∃ π : J ≃ J, ∀ j, y (π j) = P i (w i) j)) ∧
              (univ.image m).card = 22 ∧
                (∀ i, 31850 ≤ m i ∧ m i ≤ 59150) ∧
                  (∃! i, m i = 31850) ∧
                    (∃! i, m i = 59150) ∧
                      (∀ i,
                          (m i = 31850 →
                              univ.image (P i (w i)) = { 27885, 30492, 31850 }) ∧
                            (m i = 59150 →
                              univ.image (P i (w i)) = { 8580, 53361, 59150 })) ∧
                        Fintype.card (Fin 32 × Fin 243) = 7776 := by
  intro S J V start rel H; obtain ⟨sz, bounds, lo, hi, vals⟩ := formExtreme
  refine
    ⟨model, mn, best, modelStart, representatives, ?_, ?_, sz, bounds, lo, hi, vals, by
      simp⟩
  · intro i h u v; exact ⟨distinct i h u v, fun eq => by subst h; exact sameClass i u v⟩
  · intro i; exact ⟨((lowCheck i (best i)).2).2 rfl, minA i, bestUnique i⟩


end DiagonalCubicHeights
