/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance
public import MathlibExt.Probability.FiniteDist
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Probability.FiniteTransport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A seeded extractor after deterministic leakage

Conditioning a uniform input on its revealed label gives a uniform fiber. The extracted joint
law can therefore be compared to an independent uniform output one fiber at a time. No
strong-extractor assumption is used: the comparison does not reveal the seed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, web draft
of January 8, 2007, Lemma 16.49, printed p. 314, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace InformationTheory.ExtractorRecycling

open Finset Fintype
open MathlibExt.Probability.FiniteDist (IsDist)
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteStatisticalDistance (sharedMass tvDist_sharedMass)

variable {A Z B V : Type*} [Fintype A] [Fintype Z] [Fintype B] [Fintype V]

/-- **Output mass with an independent uniform seed.**
For finite input, seed and output alphabets $A,Z,B$, a table $E:A\times Z\to B$ and input
mass function $p$, the mass at $b$ is the sum over $a$ of $p(a)$ times the fraction of seeds
$z$ with $E(a,z)=b$. This is a probability law on $B$ when $p$ is nonnegative with total mass
one and $Z$ is nonempty.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49 and equation (21), p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For binary strings with an $s$-bit disclosure the text recycles an ordinary extractor at error
$\varepsilon/2$ and entropy threshold $n-(s+1)-\log_2(1/\varepsilon)$ to obtain joint error at
most $\varepsilon$. The finite-alphabet real mass table and its zero-denominator convention
are defined here. -/
noncomputable def seededMass [DecidableEq B] (E : A → Z → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ x, p x * ((univ.filter fun z ↦ E x z = b).card / (card Z : ℝ))

/-- **Ordinary extraction at an atom cap.**
For finite alphabets and $K>0$, a seeded map $E:A\times Z\to B$ meets the guarantee at $K,\eta$
if, for every normalized nonnegative input mass with every atom at most $1/K$, the output with
an independent uniform seed is within total variation $\eta$ of uniform on $B$. Thus $K=2^k$
corresponds to $k$ bits of min-entropy. The seed is not part of the observed output.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49 and equation (21), p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For binary strings with an $s$-bit disclosure the text recycles an ordinary extractor at error
$\varepsilon/2$ and entropy threshold $n-(s+1)-\log_2(1/\varepsilon)$ to obtain joint error at
most $\varepsilon$. The all-source atom-cap formulation on general finite alphabets is
specified here instead of the source's bitstring min-entropy parameter. -/
def Extracts [DecidableEq B] (E : A → Z → B) (K η : ℝ) : Prop :=
  ∀ p : A → ℝ, IsDist p → (∀ x, p x ≤ 1 / K) →
    tvDist (seededMass E p) (fun _ ↦ 1 / (card B : ℝ)) ≤ η

private theorem sum_counts {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) :
    (∑ v, ((univ.filter fun x ↦ f x = v).card : ℝ)) = card X := by
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
    (fun _ _ ↦ mem_univ _)).symm.trans Finset.card_univ

private theorem uniform_dist {X : Type*} [Fintype X] [Nonempty X] :
    IsDist (fun _ : X ↦ 1 / (card X : ℝ)) := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp

private theorem seeded_dist [Nonempty Z] [DecidableEq B] (E : A → Z → B) {p : A → ℝ}
    (hp : IsDist p) : IsDist (seededMass E p) := by
  apply MathlibExt.Probability.FiniteTransport.isDist_vecMul (M := fun x b ↦
    ((univ.filter fun z ↦ E x z = b).card : ℝ) / card Z) hp
  intro x
  refine ⟨fun _ ↦ by positivity, ?_⟩
  rw [← sum_div, sum_counts, div_self (by exact_mod_cast Fintype.card_ne_zero : (card Z : ℝ) ≠ 0)]

/-- **Uniform input conditioned on a revealed fiber.**
On a finite input alphabet $A$, revealing $f(x)=v$ restricts a uniform draw to the fiber of
$v$. Give every point there mass $1/|f^{-1}(v)|$ and all others mass zero. For an empty fiber
use the zero table, not a conditional probability; its label has zero weight.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49 and equation (21), p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For binary strings with an $s$-bit disclosure the text recycles an ordinary extractor at error
$\varepsilon/2$ and entropy threshold $n-(s+1)-\log_2(1/\varepsilon)$ to obtain joint error at
most $\varepsilon$. The zero table assigned to an empty fiber in the finite-alphabet
formulation is defined here. -/
noncomputable def fiberMass [DecidableEq V] (f : A → V) (v : V) (x : A) : ℝ :=
  if f x = v then 1 / ((univ.filter fun a ↦ f a = v).card : ℝ) else 0

omit [Fintype V] in
private theorem fiber_dist [DecidableEq V] (f : A → V) (v : V)
    (hv : 0 < (univ.filter fun a ↦ f a = v).card) : IsDist (fiberMass f v) := by
  refine ⟨fun _ ↦ by unfold fiberMass; split <;> positivity, ?_⟩
  simp only [fiberMass, ← sum_filter]
  simp [hv.ne']

omit [Fintype B] [Fintype V] in
private theorem fiber_at [DecidableEq V] [DecidableEq B] (E : A → Z → B) (f : A → V) (v : V)
    (b : B) : seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (card A : ℝ)) (v, b) =
      ((univ.filter fun x ↦ f x = v).card / (card A : ℝ)) * seededMass E (fiberMass f v) b := by
  rw [seededMass, seededMass, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : f x = v
  · have hv : 0 < (univ.filter fun a ↦ f a = v).card := card_pos.mpr ⟨x, by simp [h]⟩
    simp only [Prod.mk.injEq, h, true_and, fiberMass, ite_true]
    field_simp
  · simp [h, fiberMass]

/-- **Joint total variation disintegrates over leakage fibers.**
Let $X,Z,W$ be independent uniform draws from nonempty finite sets $A,Z,B$, let $f:A\to V$
reveal a label in a finite set, and let $E:A\times Z\to B$ be arbitrary. The total variation
between $(f(X),E(X,Z))$ and $(f(X),W)$ equals the sum over labels of the conditional output
distance to uniform, weighted by fiber size divided by $|A|$. A missing label contributes zero.
As an identity of mass tables it also holds for empty alphabets, with division by zero set to zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49 and equation (21), p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For binary strings with an $s$-bit disclosure the text recycles an ordinary extractor at error
$\varepsilon/2$ and entropy threshold $n-(s+1)-\log_2(1/\varepsilon)$ to obtain joint error at
most $\varepsilon$. Equation (21) disintegrates the bitstring law; the finite-alphabet
identity with zero-weight empty fibers is proved here. -/
theorem joint_tv_eq [DecidableEq B] [DecidableEq V]
    (f : A → V) (E : A → Z → B) :
    tvDist (seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (card A : ℝ)))
      (seededMass (fun x (w : B) ↦ (f x, w)) (fun _ ↦ 1 / (card A : ℝ))) =
    ∑ v, ((univ.filter fun x ↦ f x = v).card / (card A : ℝ)) *
      tvDist (seededMass E (fiberMass f v)) (fun _ ↦ 1 / (card B : ℝ)) := by
  let π (v : V) := ((univ.filter fun x ↦ f x = v).card / (card A : ℝ))
  have hact : seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (card A : ℝ)) =
      sharedMass π (fun v ↦ seededMass E (fiberMass f v)) := funext fun ⟨v,b⟩ ↦ fiber_at E f v b
  have hideal : seededMass (fun x (w : B) ↦ (f x,w)) (fun _ ↦ 1 / (card A : ℝ)) =
      sharedMass π (fun _ _ ↦ 1 / (card B : ℝ)) := by
    funext ⟨v,b⟩
    rw [fiber_at]; unfold sharedMass
    by_cases hv : (univ.filter fun x ↦ f x = v).card = 0
    · simp [π, hv]
    · have hsum := (fiber_dist f v (Nat.pos_of_ne_zero hv)).2
      have hf : (univ.filter fun x : B ↦ x = b) = {b} := by ext; simp
      simp [π, seededMass, ← sum_mul, hsum, hf]
  rw [hact, hideal, tvDist_sharedMass (fun v ↦ by dsimp [π]; positivity)]

/-- **Counting inputs in too-small leakage fibers.**
For a map $f:A\to V$ of finite sets and an integer cutoff $h\ge0$, at most
$|V|\max\{h-1,0\}$ inputs lie in a fiber of size strictly less than $h$. The left-hand count
is over inputs, not over labels. A fiber of size exactly $h$ is excluded.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49, p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof bounds the mass of light labels among $2^s$ labels; this integer count for arbitrary
finite sets is proved here. -/
theorem small_fibers_card_le [DecidableEq V] (f : A → V) (h : ℕ) :
    (univ.filter fun x ↦ (univ.filter fun a ↦ f a = f x).card < h).card ≤ card V * (h - 1) := by
  let c (v : V) := (univ.filter fun a ↦ f a = v).card
  let bad := univ.filter fun v ↦ c v < h
  have hh := sum_card_fiberwise_eq_card_filter (univ : Finset A) bad f
  have he : (univ.filter fun x ↦ f x ∈ bad) = univ.filter fun x ↦ c (f x) < h := by
    ext; simp [bad]
  rw [he] at hh
  change (univ.filter fun x ↦ c (f x) < h).card ≤ _
  rw [← hh]
  calc
    _ ≤ ∑ _v ∈ bad, (h - 1) := sum_le_sum fun v hv ↦ by
      have hv' : c v < h := (mem_filter.mp hv).2
      change c v ≤ h - 1; omega
    _ ≤ _ := by simp only [sum_const, smul_eq_mul]; gcongr; exact card_le_univ _

/-- **Quantitative recycling under a finite-valued disclosure.**
Let $X,Z,W$ be independent uniform draws from nonempty finite alphabets $A,Z,B$. Let $f(X)$
be any disclosure with labels in a finite set $V$. Suppose $E:A\times Z\to B$ extracts within
variation distance $\eta\ge0$ of uniform from every source with atoms at most $1/K$, $K>0$.
Then the distance between $(f(X),E(X,Z))$ and $(f(X),W)$ is at most
$\eta+|V|\max\{\lceil K\rceil-1,0\}/|A|$. This counts integer-sized bad fibers, including
zero-sized ones; no uniformity of the disclosure is required.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49 and equation (21), p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For binary strings with an $s$-bit disclosure the text recycles an ordinary extractor at error
$\varepsilon/2$ and entropy threshold $n-(s+1)-\log_2(1/\varepsilon)$ to obtain joint error at
most $\varepsilon$. The rounded finite-alphabet loss $|V|\max\{\lceil K\rceil-1,0\}/|A|$ is
proved here, not quoted from the text. -/
theorem recycling_bound [Nonempty A] [Nonempty Z] [Nonempty B] [DecidableEq B] [DecidableEq V]
    (f : A → V) (E : A → Z → B) {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hE : Extracts E K η) :
    tvDist (seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (card A : ℝ)))
      (seededMass (fun x (w : B) ↦ (f x, w)) (fun _ ↦ 1 / (card A : ℝ))) ≤
      η + card V * ((⌈K⌉₊ - 1 : ℕ) : ℝ) / card A := by
  rw [joint_tv_eq]
  let c (v : V) := (univ.filter fun x ↦ f x = v).card
  let π (v : V) := (c v : ℝ) / card A
  let D (v : V) := tvDist (seededMass E (fiberMass f v)) (fun _ ↦ 1 / (card B : ℝ))
  have sumπ : ∑ v, π v = 1 := by
    simp [π, c, ← sum_div, sum_counts]
  let bad := univ.filter fun v ↦ c v < ⌈K⌉₊
  have row (v : V) : π v * D v ≤ π v * η + (if v ∈ bad then π v else 0) := by
    have hπ : 0 ≤ π v := by dsimp [π]; positivity
    by_cases hgood : ⌈K⌉₊ ≤ c v
    · have hk := (Nat.ceil_le).1 hgood
      have hv : 0 < c v := by exact_mod_cast hK.trans_le hk
      have hD := hE _ (fiber_dist f v hv) (fun x ↦ by
        unfold fiberMass; split
        · exact one_div_le_one_div_of_le hK hk
        · positivity)
      simpa [bad, not_lt.mpr hgood, D] using mul_le_mul_of_nonneg_left hD hπ
    · simp only [bad, mem_filter, mem_univ, true_and, lt_of_not_ge hgood, ite_true]
      by_cases hz : c v = 0
      · simp [π, hz]
      · have hd := MathlibExt.Probability.FiniteTransport.tvDist_le_one
          (seeded_dist E (fiber_dist f v (Nat.pos_of_ne_zero hz))) (uniform_dist (X := B))
        have hh : π v * D v ≤ π v := (mul_le_mul_of_nonneg_left hd hπ).trans (mul_one _).le
        exact hh.trans (le_add_of_nonneg_left (mul_nonneg hπ hη))
  have hb : ∑ v ∈ bad, π v ≤ card V * ((⌈K⌉₊ - 1 : ℕ) : ℝ) / card A := by
    simp only [π, ← sum_div]; apply div_le_div_of_nonneg_right _ (by positivity)
    suffices hh : ∑ v ∈ bad, c v ≤ card V * (⌈K⌉₊ - 1) by exact_mod_cast hh
    unfold c; rw [sum_card_fiberwise_eq_card_filter]
    simpa only [bad, c, mem_filter, mem_univ, true_and] using small_fibers_card_le f ⌈K⌉₊
  calc
    _ ≤ _ := sum_le_sum fun v _ ↦ row v
    _ = η + ∑ v ∈ bad, π v := by rw [sum_add_distrib, ← sum_mul, sumπ, one_mul, ← sum_filter]; simp
    _ ≤ _ := add_le_add le_rfl hb

/-- **Recycling a uniform bitstring after revealing an arbitrary label.**
Fix natural lengths $n,s,t,m$, any map $f$ from $n$ bits to $s$ bits, and an ordinary seeded
extractor $E$ mapping an $n$-bit input and $t$-bit seed to $m$ output bits. For $\varepsilon>0$
put $k=n-(s+1)-\log_2(1/\varepsilon)$, with real subtraction. Assume that every source whose
largest atom is at most $2^{-k}$ yields output within total variation $\varepsilon/2$ of uniform
using an independent uniform seed. For independent uniform $X,Z,W$ of lengths $n,t,m$, the
joint laws of $(f(X),E(X,Z))$ and $(f(X),W)$ are within $\varepsilon$. There is no requirement
that $k$ be integral: the least sufficient integer fiber size is $\lceil2^k\rceil$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 16.49, printed p. 314,
<https://theory.cs.princeton.edu/complexity/book.pdf>. -/
theorem recycling_bits {n s t m : ℕ} (f : (Fin n → Bool) → (Fin s → Bool))
    (E : (Fin n → Bool) → (Fin t → Bool) → (Fin m → Bool)) {ε : ℝ} (hε : 0 < ε)
    (hE : Extracts E ((2 : ℝ) ^ ((n : ℝ) - (s + 1 : ℕ) - Real.logb 2 (1 / ε))) (ε / 2)) :
    tvDist (seededMass (fun x z ↦ (f x, E x z)) (fun _ ↦ 1 / (2 : ℝ) ^ n))
      (seededMass (fun x (w : Fin m → Bool) ↦ (f x, w)) (fun _ ↦ 1 / (2 : ℝ) ^ n)) ≤ ε := by
  let K := (2 : ℝ) ^ ((n : ℝ) - (s + 1 : ℕ) - Real.logb 2 (1 / ε))
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have heq : K = ε * (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ s) := by
    simp only [K, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity : 0 < 1 / ε),
      pow_succ]
    field_simp
  have hr := recycling_bound f E hK (show 0 ≤ ε / 2 by positivity) hE
  simp only [card_fun, Fintype.card_fin, card_bool, Nat.cast_pow, Nat.cast_ofNat] at hr
  refine hr.trans ?_
  have hround : (((⌈K⌉₊ - 1 : ℕ) : ℝ)) ≤ K := by
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hK)]
    simp only [Nat.cast_succ, Nat.cast_zero, zero_add]
    linarith [Nat.ceil_lt_add_one hK.le]
  calc
    _ ≤ ε / 2 + 2 ^ s * K / 2 ^ n := by gcongr
    _ = ε := by rw [heq]; field_simp; ring

end InformationTheory.ExtractorRecycling
