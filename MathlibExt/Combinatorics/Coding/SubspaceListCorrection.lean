/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Hadamard candidates from random linear restrictions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12, p. 276.
The exercise asks for local list decoding with finite-query and asymptotic efficiency guarantees.
The punctured vote and quantified advice and success conditions are proved here, not a general
machine-time result. -/

public section

namespace Coding.SubspaceList

open Finset
open scoped BigOperators
private abbrev B := ZMod 2
private abbrev W (n : ℕ) := Fin n → B
private abbrev S (d : ℕ) := (univ : Finset (W d)).erase 0

/-- **Evaluation from the basis images.**
Sum the basis images selected by a binary parameter. Vector-valued images specify a linear
map of arbitrary rank; scalar images specify a restriction from one of the $2^d$ advice words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12, p. 276; the source allows noninjective parameterizations. Here they are stored by their standard basis images. -/
@[expose] def eval {d : ℕ} {A : Type*} [AddCommMonoid A] [Module (ZMod 2) A]
    (V : Fin d → A) (y : Fin d → ZMod 2) := ∑ j, y j • V j

/-- **Basis tuples enumerate the full linear-map space.**
For binary inputs of dimension $d$ and a binary module $A$, there is a bijection from
$d$-tuples in $A$ to linear maps from binary $d$-tuples to $A$ that sends each tuple $V$ to the
map $y\mapsto$ `eval V y`. So every such linear map comes from exactly one tuple of basis
images; for $A$ the binary field these maps are the linear forms.

Source: this is Mathlib's `LinearEquiv.piRing` (its inverse), specialized to `eval`; it
identifies the random-map and linear-advice spaces of the hint in Salil P. Vadhan,
*Pseudorandomness*, published December 2012 version, §7.8, Problem 7.12, p. 276. -/
theorem maps (d : ℕ) (A : Type*) [AddCommMonoid A] [Module (ZMod 2) A] :
    ∃ e : (Fin d → A) ≃ ((Fin d → ZMod 2) →ₗ[ZMod 2] A), ∀ V y, e V y = eval V y :=
  ⟨(LinearEquiv.piRing (ZMod 2) A (Fin d) (ZMod 2)).symm.toEquiv, fun V y ↦ by simp [eval]⟩

/-- **Candidate indexed by restriction advice.**
Use every nonzero parameter $y$ and vote with $r(x+V(y))-a(y)$, where $a$ encodes the
restriction's basis values. A tie returns zero. Omitting parameter zero does not forbid a
physical query at $x$ when $V$ has nontrivial kernel. Queries are counted with multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(1), p. 276; the exercise asks for recovery with $2^d-1$ queries. The advice-indexed vote is defined here. -/
@[expose] def candidate {d m : ℕ} (r : (Fin m → ZMod 2) → ZMod 2) (V : Fin d → Fin m → ZMod 2)
    (a : Fin d → ZMod 2) (x : Fin m → ZMod 2) : ZMod 2 :=
  let U := (univ : Finset (Fin d → ZMod 2)).erase 0
  if U.card < 2 * (U.filter fun y ↦ r (x + eval V y) - eval a y = 1).card then 1 else 0

private lemma bit (a : B) : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
private noncomputable abbrev advice {m d : ℕ} (c : W m →ₗ[B] B) (V : Fin d → W m) := fun j ↦ c (V j)
private lemma disagree {m d : ℕ} (r : W m → B) (c : W m →ₗ[B] B) (x : W m) (V : Fin d → W m)
    (h : candidate r V (advice c V) x ≠ c x) :
    (S d).card ≤ 2 * ((S d).filter fun y ↦ r (x + eval V y) ≠ c (x + eval V y)).card := by
  let f (y : W d) := r (x + eval V y) - eval (advice c V) y
  have he (y : W d) : f y ≠ c x ↔ r (x + eval V y) ≠ c (x + eval V y) := by
    dsimp only [f]; rw [map_add, show eval (advice c V) y = c (eval V y) by simp [advice, eval]]
    exact not_congr sub_eq_iff_eq_add
  have H := card_filter_add_card_filter_not (s := S d) (fun y ↦ f y = 1)
  have heq := filter_congr (s := S d) (fun y _ ↦ he y)
  rw [← heq]
  change (if (S d).card < 2 * ((S d).filter (fun y ↦ f y = 1)).card then (1 : B) else 0) ≠ c x at h
  rcases bit (c x) with h0 | h1
  · rw [h0] at h ⊢; have hbit y : f y ≠ 0 ↔ f y = 1 := by rcases bit (f y) with a | a <;> simp [a]
    simp only [hbit]; split_ifs at h with Hlt
    · exact Hlt.le
    · exact (h rfl).elim
  · rw [h1] at h ⊢; split_ifs at h with Hlt
    · exact (h rfl).elim
    · change (S d).card ≤ 2 * ((S d).filter (fun y ↦ ¬f y = 1)).card; omega

private lemma size (d : ℕ) : (S d).card = 2 ^ d - 1 := by simp [S, card_erase_of_mem, ZMod.card]

/-- **Recovery on one affine restriction.**
If $d>0$ and fewer than half the $2^d$ parameter positions are erroneous, the list member
with advice $c(V(e_j))$ returns $c(x)$. The hypothesis counts even repeated positions, and
uses a strict inequality on the full restriction, including the omitted parameter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(1), p. 276;
this proves the requested recovery implication, without imposing full rank or equating a
half-distance tie with success. -/
theorem recover {d m : ℕ} (hd : 0 < d) (r : (Fin m → ZMod 2) → ZMod 2)
    (c : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : Fin m → ZMod 2) (V : Fin d → Fin m → ZMod 2)
    (h : 2 * (univ.filter fun y ↦ r (x + eval V y) ≠ c (x + eval V y)).card < 2 ^ d) :
    candidate r V (fun j ↦ c (V j)) x = c x := by
  by_contra bad; have H := disagree r c x V bad
  have H' := card_le_card (filter_subset_filter (fun y ↦ r (x + eval V y) ≠ c (x + eval V y))
    (erase_subset (s := univ) (0 : W d)))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; rw [size, pow_succ] at H
  rw [pow_succ] at h; unfold S at H; omega

private lemma shift {A : Type*} [Fintype A] [AddCommGroup A] (f : A → ℝ) (x : A) :
    𝔼 a, f (x + a) = 𝔼 a, f a :=
  Fintype.expect_equiv (Equiv.addLeft x) (fun a ↦ f (x + a)) f fun _ ↦ rfl
private lemma push {A C : Type*} [Fintype A] [Fintype C] [AddCommGroup A] [AddCommGroup C]
    (L : A →+ C) (hs : Function.Surjective L) (f : C → ℝ) : 𝔼 a, f (L a) = 𝔼 c, f c := by
  have H (v : C) : 𝔼 a, f (L a + v) = 𝔼 a, f (L a) := by
    obtain ⟨b, rfl⟩ := hs v; simp only [← map_add]
    exact Fintype.expect_equiv (Equiv.addRight b) (fun a ↦ f (L (a + b))) (fun a ↦ f (L a))
      fun _ ↦ rfl
  have h := Finset.expect_comm univ univ (fun (v : C) (a : A) ↦ f (L a + v))
  simp only [H, shift, Fintype.expect_const] at h
  exact h

private def evaluation {d m : ℕ} (y : W d) : (Fin d → W m) →+ W m where
  toFun R := eval R y
  map_zero' := by simp [eval]
  map_add' := by intros; simp [eval, smul_add, sum_add_distrib]
private lemma spike {d m : ℕ} (y : W d) (i : Fin d) (v : W m) :
    eval (Pi.single i v) y = y i • v := by classical simp [eval, Pi.single_apply, smul_ite]
private lemma one_surj {d m : ℕ} (y : W d) (hy : y ≠ 0) :
    Function.Surjective (evaluation (m := m) y) := by
  intro v; obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have h1 := (bit (y i)).resolve_left hi
  exact ⟨Pi.single i v, by change eval _ y = v; rw [spike, h1, one_smul]⟩

private lemma pair_surj {d m : ℕ} (y z : W d) (hy : y ≠ 0) (hz : z ≠ 0) (hne : y ≠ z) :
    Function.Surjective ((evaluation (m := m) y).prod (evaluation z)) := by
  have pivot (a b : W d) (hb : b ≠ 0) (j : Fin d) (ha : a j = 1) (hj : b j = 0) (u v : W m) :
      ∃ R, eval R a = u ∧ eval R b = v := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
    have hk' := (bit (b k)).resolve_left hk
    refine ⟨Pi.single j (u - a k • v) + Pi.single k v, ?_, ?_⟩ <;>
      simp [eval, smul_add, sum_add_distrib, Pi.single_apply, smul_ite, ha, hj, hk']
  rintro ⟨u, v⟩; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rcases bit (y j) with h | h <;> rcases bit (z j) with g | g
  · exact (hj (h.trans g.symm)).elim
  · obtain ⟨R, h1, h2⟩ := pivot z y hy j g h v u; exact ⟨R, Prod.ext h2 h1⟩
  · obtain ⟨R, h1, h2⟩ := pivot y z hz j h g u v; exact ⟨R, Prod.ext h1 h2⟩
  · exact (hj (h.trans g.symm)).elim

/-- **Uniform ordered images of distinct nonzero parameters.**
For distinct nonzero binary parameters $y,z$ and any real function $f$ of a pair of points,
the mean of $f$ at (`eval R y`, `eval R z`) over uniform basis-image tuples $R$ equals the
mean of $f$ over uniform pairs of points. Rank-deficient tuples are included in the average.
This is pairwise uniformity, not joint independence of all $2^d-1$ points.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §3.5.1,
Construction 3.18 and Proposition 3.19, p. 62 (not read; unverified), for one-bit values; the
vector-valued form, one copy of the construction per output coordinate, is noted in §3.5.2, p. 65,
after Proposition 3.24. It serves the random parameterized subspace of the hint in §7.8,
Problem 7.12(2), p. 276. -/
theorem pair_uniform {d m : ℕ} (y z : Fin d → ZMod 2) (hy : y ≠ 0) (hz : z ≠ 0) (hne : y ≠ z)
    (f : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) → ℝ) :
    𝔼 R : Fin d → Fin m → ZMod 2, f (eval R y, eval R z) = 𝔼 p, f p :=
  push _ (pair_surj y z hy hz hne) f

private lemma avprod {A C : Type*} [Fintype A] [Fintype C] (f : A → ℝ) (g : C → ℝ) :
    𝔼 t : A × C, f t.1 * g t.2 = (𝔼 a, f a) * 𝔼 c, g c := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

private lemma energy {d m : ℕ} (g : W m → ℝ) (hg : 𝔼 x, g x = 0) :
    𝔼 V : Fin d → W m, (∑ y ∈ S d, g (eval V y)) ^ 2 = (S d).card * 𝔼 x, g x ^ 2 := by
  have cross (a : W d) (ha : a ∈ S d) (b : W d) (hb : b ∈ S d) :
      𝔼 V : Fin d → W m, g (eval V a) * g (eval V b) =
      if a = b then 𝔼 x, g x ^ 2 else 0 := by
    split_ifs with h
    · subst b; simp only [← sq]; exact push _ (one_surj a (mem_erase.mp ha).1) (fun x ↦ g x ^ 2)
    · rw [pair_uniform a b (mem_erase.mp ha).1 (mem_erase.mp hb).1 h (fun z ↦ g z.1 * g z.2),
        avprod, hg, zero_mul]
  simp only [sq, sum_mul, mul_sum, Finset.expect_sum_comm]
  rw [sum_comm]
  calc _ = ∑ a ∈ S d, ∑ b ∈ S d, if a = b then 𝔼 x, g x ^ 2 else 0 :=
            sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ cross a ha b hb
    _ = ∑ _a ∈ S d, 𝔼 x, g x ^ 2 := sum_congr rfl (fun a ha ↦ by
      rw [sum_ite_eq, ite_eq_left ha])
    _ = _ := by rw [sum_const, nsmul_eq_mul]; simp only [sq]

/-- **Global error fraction.**
For a received table and a binary linear codeword, count a disagreement as one and average
on the whole ambient cube. This does not condition on the sampled subspace or its rank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(2), p. 276; the radius in the exercise is expressed here as a finite uniform disagreement probability. -/
noncomputable def dist {m : ℕ} (r : (Fin m → ZMod 2) → ZMod 2)
    (c : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) : ℝ := 𝔼 x, (if r x ≠ c x then 1 else 0)

/-- **Per-target failure over the first-stage map.**
Let $K=2^d-1>0$. If the received word has error fraction at most $1/2-ε$, the probability
over a fresh uniform map that the true restriction advice gives a wrong vote at a fixed
$x$ is at most $1/(4Kε^2)$. This is not yet a simultaneous guarantee for a single map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(2), p. 276;
the hint specifies a random map and a dimension scale. The bound applies the Pairwise Independent
Tail Inequality, §3.5.4, Proposition 3.28, p. 68, in the form of Problem 3.7, p. 76, with
$\mu(1-\mu)\le1/4$, to the $2^d-1$ nonzero parameters. -/
theorem fixed_failure {d m : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) (r : (Fin m → ZMod 2) → ZMod 2)
    (c : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hr : dist r c ≤ 1 / 2 - ε) (x : Fin m → ZMod 2) :
    𝔼 V : Fin d → Fin m → ZMod 2,
      (if candidate r V (fun j ↦ c (V j)) x ≠ c x then (1 : ℝ) else 0) ≤
      1 / (4 * ((2 : ℝ) ^ d - 1) * ε ^ 2) := by
  let f (v : W m) : ℝ := if r v ≠ c v then 1 else 0
  let p := dist r c; let g v := f (x + v) - p
  let K : ℝ := (S d).card
  have hc : (S d).card + 1 = 2 ^ d := by rw [size]; have := Nat.two_pow_pos d; omega
  have hK : K = 2 ^ d - 1 := by
    dsimp [K]; exact sub_eq_of_eq_add (by exact_mod_cast hc.symm) |>.symm
  have hk : 0 < K := by rw [hK]; have := one_lt_pow₀ (by norm_num : 1 < (2 : ℝ)) hd.ne'; linarith
  have mean : 𝔼 v, f (x + v) = p := shift f x
  have mz : 𝔼 v, g v = 0 := by
    unfold g; rw [Finset.expect_sub_distrib, mean, Fintype.expect_const, sub_self]
  have var : 𝔼 v, g v ^ 2 = p * (1 - p) := by
    have eq v : g v ^ 2 = f (x + v) * (1 - 2 * p) + p ^ 2 := by
      dsimp [g, f]; split_ifs <;> ring
    rw [Fintype.expect_eq_sum_div_card] at mean
    simp only [Fintype.expect_eq_sum_div_card, eq, sum_add_distrib, ← sum_mul, add_div, sum_const,
      card_univ, nsmul_eq_mul]
    have hp : ∑ v, f (x + v) = p * Fintype.card (W m) := (div_eq_iff (by positivity)).mp mean
    rw [hp]; field_simp; ring
  let bad (V : Fin d → W m) := candidate r V (advice c V) x ≠ c x
  have mark (V : Fin d → W m) : (if bad V then 1 else 0) * (K * ε) ^ 2 ≤
      (∑ y ∈ S d, g (eval V y)) ^ 2 := by
    split_ifs with H
    · have hi := disagree r c x V H
      have hi' : K ≤ 2 * ∑ y ∈ S d, f (x + eval V y) := by
        simp only [f, K, sum_boole]; exact_mod_cast hi
      have hs : ∑ y ∈ S d, g (eval V y) = (∑ y ∈ S d, f (x + eval V y)) - K * p := by
        simp [g, K, sum_sub_distrib, nsmul_eq_mul]
      rw [one_mul, hs]; apply pow_le_pow_left₀ (mul_nonneg hk.le he.le)
      nlinarith only [hi', mul_le_mul_of_nonneg_left hr hk.le]
    · simp only [zero_mul]; positivity
  have H := Finset.expect_le_expect (s := univ) (fun V _ ↦ mark V); rw [energy g mz, var] at H
  have hmul : 𝔼 V : Fin d → W m, (if bad V then (1 : ℝ) else 0) * (K * ε) ^ 2 =
      (𝔼 V : Fin d → W m, if bad V then (1 : ℝ) else 0) * (K * ε) ^ 2 :=
    (Finset.expect_mul _ _ _).symm
  rw [hmul] at H; rw [← hK, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := K) _ hk
  change K * ((𝔼 V : Fin d → W m, if bad V then (1 : ℝ) else 0) * (4 * K * ε ^ 2)) ≤ K * 1
  change _ ≤ K * (p * (1 - p)) at H
  nlinarith only [H, mul_nonneg hk.le (sq_nonneg (p - 1 / 2))]

/-- **First-stage list for a sampled map.**
Keep the random map and enumerate every length-$d$ binary tuple of basis values. Some
resulting labels may be useless or describe identical candidate words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(2), p. 276; its hint suggests guessing the restriction. Here the entire finite list of map-advice pairs is specified. -/
@[expose] def labels {d m : ℕ} (V : Fin d → Fin m → ZMod 2) :=
  (univ : Finset (Fin d → ZMod 2)).map ⟨fun a ↦ (V, a), fun _ _ h ↦ congrArg Prod.snd h⟩

/-- **Second-stage random translation.**
Using the same label for both calls, subtract the candidate's value at a fresh uniform $z$
from its value at $x+z$. This reads at most $2(2^d-1)$ received positions counting repeated
queries. It does not give a deterministic linear-time second stage.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §7.5.1, proof of
Proposition 7.40 and Algorithm 7.41, p. 244 (one sample of the random self-reduction), applied to
the candidate for §7.8, Problem 7.12(2), p. 276. -/
@[expose] def decode {d m : ℕ} (r : (Fin m → ZMod 2) → ZMod 2)
    (L : (Fin d → Fin m → ZMod 2) × (Fin d → ZMod 2)) (x z : Fin m → ZMod 2) :=
  candidate r L.1 L.2 (x + z) - candidate r L.1 L.2 z

private lemma amplify {m : ℕ} (u : W m → B) (c : W m →ₗ[B] B) (x : W m) : 1 - 2 * dist u c ≤
    𝔼 z, (if u (x + z) - u z = c x then (1 : ℝ) else 0) := by
  let f (w : W m) : ℝ := if u w ≠ c w then 1 else 0
  have H := Finset.expect_le_expect (s := univ) (f := fun z ↦ 1 - f (x + z) - f z)
    (g := fun z ↦ if u (x + z) - u z = c x then (1 : ℝ) else 0) (fun z _ ↦ by
      dsimp [f]; split_ifs <;> simp_all [map_add])
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Fintype.expect_const, shift] at H
  change 1 - 2 * 𝔼 w, f w ≤ _; linarith

open scoped Classical in
/-- **Local list correction with one advice label good for all targets.**
Suppose the received word disagrees with the fixed codeword on a fraction at most $1/2-ε$.
Take $ε>0$ and choose $d>0$ satisfying $(2^d-1)ε^2\ge9/2$. With
probability at least two thirds over the map, its list contains at least one label for which
every $x$ has success probability at least two thirds over the fresh translation. So the random
translation in `decode` turns a candidate that is good on average over inputs into bounded
error at every target. This holds separately for each close codeword, not simultaneously for
every codeword or coin.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6, Definition 7.54, p. 254,
and §7.8, Problem 7.12(2), p. 276; the exercise asks for local list decoding. The two-stage finite
probability guarantee and sufficient constants are proved here for every linear codeword symbol.
-/
theorem list_success {d m : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε)
    (hk : 9 / 2 ≤ ((2 : ℝ) ^ d - 1) * ε ^ 2) (r : (Fin m → ZMod 2) → ZMod 2)
    (c : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hr : dist r c ≤ 1 / 2 - ε) :
    2 / 3 ≤ 𝔼 V : Fin d → Fin m → ZMod 2, (if ∃ L ∈ labels V,
      ∀ x, 2 / 3 ≤ 𝔼 z, (if decode r L x z = c x then (1 : ℝ) else 0) then (1 : ℝ) else 0) := by
  let D (V : Fin d → W m) := dist (candidate r V (advice c V)) c
  have hx (x : W m) := fixed_failure (d := d) hd he r c hr x
  have hE : 𝔼 V, D V ≤ 1 / 18 := by
    change 𝔼 V : Fin d → W m, 𝔼 x : W m,
      (if candidate r V (advice c V) x ≠ c x then (1 : ℝ) else 0) ≤ _
    rw [Finset.expect_comm]; apply le_trans (Finset.expect_le_expect fun x _ ↦ hx x)
    rw [Fintype.expect_const]; apply (div_le_iff₀ (by nlinarith)).mpr
    nlinarith
  have H (V : Fin d → W m) : 1 - 6 * D V ≤ (if ∃ L ∈ labels V, ∀ x,
      2 / 3 ≤ 𝔼 z, (if decode r L x z = c x then (1 : ℝ) else 0) then (1 : ℝ) else 0) := by
    have hn : 0 ≤ D V := by dsimp [D, dist]; rw [Fintype.expect_eq_sum_div_card]; positivity
    split_ifs with h
    · linarith
    · have hd' : ¬D V ≤ 1 / 6 := by
        intro H; apply h; refine ⟨(V, advice c V), mem_map.mpr ⟨_, mem_univ _, rfl⟩, fun x ↦ ?_⟩
        have hh := amplify (candidate r V (advice c V)) c x
        change _ ≤ 𝔼 z, (if decode r (V, advice c V) x z = c x then (1 : ℝ) else 0) at hh
        change dist (candidate r V (advice c V)) c ≤ _ at H; linarith
      linarith
  have hh := Finset.expect_le_expect (s := univ) fun V _ ↦ H V
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect] at hh; linarith

/-- **A finite dimension and explicit list and query budgets.**
For $ε>0$ there is a positive dimension with enough nonzero parameters for the two-stage
guarantee. Its list has exactly $2^d\le 2(\lceil9/(2ε^2)\rceil+1)$ labels. Each raw vote
uses $2^d-1$ parameters, thus two such votes still cost $O(1/ε^2)$ as $ε$ decreases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(2), p. 276;
the exercise asks for an asymptotic list-size bound. This is an explicit ceiling-log choice with
no machine-time claim. -/
theorem budgets {ε : ℝ} (he : 0 < ε) (m : ℕ) : ∃ d > 0, 9 / 2 ≤ ((2 : ℝ) ^ d - 1) * ε ^ 2 ∧
    (2 ^ d : ℕ) ≤ 2 * (⌈9 / (2 * ε ^ 2)⌉₊ + 1) ∧ ∀ V : Fin d → Fin m → ZMod 2,
    (labels V).card = 2 ^ d ∧ ((univ : Finset (Fin d → ZMod 2)).erase 0).card = 2 ^ d - 1 := by
  let N := ⌈9 / (2 * ε ^ 2)⌉₊ + 1; let d := Nat.clog 2 N
  have hn : 1 < N := by
    dsimp [N]; have := Nat.ceil_pos.mpr (show 0 < 9 / (2 * ε ^ 2) by positivity); omega
  have h := Nat.le_pow_clog (by decide : 1 < 2) N
  have hd : 0 < d := by
    by_contra! hh; have h0 : Nat.clog 2 N = 0 := Nat.eq_zero_of_le_zero hh
    rw [h0] at h; simp at h; omega
  refine ⟨d, hd, ?_, ?_, fun V ↦ ⟨by simp [labels, ZMod.card], size d⟩⟩
  · have h' : (N : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h
    have hceil := Nat.le_ceil (9 / (2 * ε ^ 2))
    dsimp [N] at h'; push_cast at h'; have hle : 9 / (2 * ε ^ 2) ≤ (2 : ℝ) ^ d - 1 := by linarith
    have := (div_le_iff₀ (by positivity)).mp hle; linarith
  · have H : 2 ^ d.pred < N := Nat.pow_pred_clog_lt_self 2 hn
    have eq : d.pred + 1 = d := Nat.succ_pred_eq_of_pos hd
    calc 2 ^ d = 2 ^ d.pred * 2 := by
           rw [← pow_succ]; exact congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) eq.symm
         _ ≤ 2 * N := by omega

end Coding.SubspaceList
