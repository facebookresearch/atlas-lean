/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# Deterministic simulation on sampled inputs from ordinary generator security

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(1)–(2), p. 274. The problem asks for average-case derandomization against
uniform tests, including for samplable inputs. The finite probability transfer and charged
evaluations proved here assume the stated test guarantee. No machine-time inclusion is inferred.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace SamplableInputSimulation

variable {X R U V S : Type} {d k : ℕ}

/-- **Error indicator.** Score a pair of Boolean answers by one for disagreement, zero otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, asks about prediction error. This indicator is used here for both
label error and comparison to a fresh answer. -/
def err (a b : Bool) : ℝ := if a = b then 0 else 1

/-- **Seed-enumeration simulator.** For a generator `G` indexed by `d`-bit seed numbers,
run `A` on the supplied input `x` and every generated tape. Return strict majority (false on a
tie) and the actual number of evaluations in the ballot vector.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(1), p. 274, asks for a deterministic simulation. The concrete tally, tie rule
and charge are given here. -/
def simulate (G : Fin (2 ^ d) → R) (A : X → R → Bool) (x : X) : Bool × ℕ :=
  let votes := Vector.ofFn (fun i => A x (G i))
  (decide (votes.toArray.size < 2 * #{i : Fin (2 ^ d) | votes[i] = true}), votes.toArray.size)

private theorem half_bad {n : ℕ} (votes : Fin n → Bool) (b : Bool)
    (h : decide (n < 2 * #{i | votes i = true}) ≠ b) :
    (n : ℝ) / 2 ≤ ∑ i, err (votes i) b := by
  have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => votes i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hp
  have he (t : Bool) : (∑ i, err (votes i) t) = (#{i | votes i ≠ t} : ℕ) := by
    simp [err, sum_ite]
  rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  cases b
  · simp only [ne_eq, decide_eq_false_iff_not, not_lt, not_le, Bool.not_eq_false] at h ⊢
    exact_mod_cast (by omega : n ≤ _ * 2)
  · simp only [ne_eq, decide_eq_true_eq, not_lt, Bool.not_eq_true] at h ⊢
    exact_mod_cast (by omega : n ≤ _ * 2)

/-- **Simulation error costs half the seeds.** Every input on which deterministic majority
misses its Boolean label has at least half the enumerated seeds wrong, including ties. Thus the
simulator's error indicator is at most twice the generated-tape error for this input. The tally
has `2^d` entries, irrespective of repetitions in the generator image.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, asks for simulation. These finite count and error inequalities are
proved here. -/
theorem tally (G : Fin (2 ^ d) → R) (A : X → R → Bool) (x : X) (b : Bool) :
    (simulate G A x).2 = 2 ^ d ∧ err (simulate G A x).1 b ≤ 2 * (𝔼 s, err (A x (G s)) b) := by
  refine ⟨by simp [simulate], ?_⟩
  have pos : (0 : ℝ) < 2 ^ d := by positivity
  by_cases h : (simulate G A x).1 = b
  · simp only [err, h, ite_true]
    exact mul_nonneg (by norm_num) (le_expect univ_nonempty fun _ _ => by split <;> norm_num)
  · have H := half_bad (fun s => A x (G s)) b (by simpa [simulate, Fin.getElem_fin] using h)
    simp only [err, ite_eq_right_iff.mpr (fun h' => (h h').elim)]
    simp only [expect, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      NNRat.smul_def, NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat]
    unfold err at H
    push_cast at H
    field_simp
    linarith

/-- **Label-free comparison test.** The challenge `z` is a tape, not a generator seed. Sample
`x` once by `sam` and compare the challenge run `A x z` with a separate run `B x v` using fresh
private coins. Neither the true label nor the enumeration simulator is an argument.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(2), p. 274, asks about samplable input laws. This particular disagreement test
for the ordinary generator is constructed here. -/
def compareRuns (sam : U → X) (A : X → R → Bool) (B : X → V → Bool) (z : R) (p : U × V) : Bool :=
  let x := sam p.1
  A x z != B x p.2

/-- **Charged comparison with no enumeration.** Suppose the input sampler, challenge algorithm
and reference algorithm each return a value and charge, bounded by `s,a,b` respectively. Sampling
once, running each algorithm once and charging one comparison gives the same label-free test
and costs at most `s+a+b+1`. Private coins are an input to this accounting; no seed loop occurs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, assumes uniform algorithms and a sampler with a time bound. This
finite charge is conditional on the costs of the supplied routines. -/
theorem comparison_cost (sam : U → X × ℕ) (A : X → R → Bool × ℕ) (B : X → V → Bool × ℕ)
    (s a b : ℕ) (hs : ∀ u, (sam u).2 ≤ s) (ha : ∀ x z, (A x z).2 ≤ a) (hb : ∀ x v, (B x v).2 ≤ b)
    (z : R) (p : U × V) :
    let x := sam p.1
    let y := A x.1 z
    let r := B x.1 p.2
    (y.1 != r.1) = compareRuns (fun u => (sam u).1) (fun w t => (A w t).1)
        (fun w t => (B w t).1) z p ∧ x.2 + y.2 + r.2 + 1 ≤ s + a + b + 1 := by
  refine ⟨rfl, ?_⟩
  have := hs p.1; have := ha (sam p.1).1 z; have := hb (sam p.1).1 p.2; omega

/-- **Ordinary generator gap.** For uniform seed indices `S`, uniform ideal tapes `R`, and
independent private coins `V`, subtract a test's ideal acceptance from its generated acceptance.
The generator input is never given to the test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, assumes indistinguishability against uniform algorithms. The signed
finite gap here is for a supplied test at one length. -/
noncomputable def gap [Fintype S] [Fintype R] [Fintype V] (G : S → R) (T : R → V → Bool) : ℝ :=
  (𝔼 s, 𝔼 v, if T (G s) v then (1 : ℝ) else 0) - 𝔼 z, 𝔼 v, if T z v then (1 : ℝ) else 0

private theorem err_nonneg (a b : Bool) : 0 ≤ err a b := by simp [err]; split <;> norm_num

private theorem fresh {t a : Bool} [Fintype V] [Nonempty V] (B : V → Bool) :
    (𝔼 v, err a (B v)) = (𝔼 v, err (B v) t) + (1 - 2 * (𝔼 v, err (B v) t)) * err a t := by
  by_cases ha : a = t
  · have e (v : V) : err a (B v) = err (B v) t := by simp [err, ha, eq_comm]
    simp only [e, show err a t = 0 by simp [err, ha], mul_zero, add_zero]
  · have e (v : V) : err a (B v) = 1 - err (B v) t := by
      cases a <;> cases t <;> cases B v <;> norm_num [err] at *
    simp only [e, expect_sub_distrib, Fintype.expect_const,
      show err a t = 1 by simp [err, ha], mul_one]; ring

private theorem observed [Fintype S] [Nonempty S] [Fintype U] [Fintype V] [Nonempty V]
    (G : S → R) (sam : U → X) (A : X → R → Bool) (B : X → V → Bool) (L : X → Bool) :
    (𝔼 s, 𝔼 p : U × V, if compareRuns sam A B (G s) p then (1 : ℝ) else 0) =
      (𝔼 u, 𝔼 v, err (B (sam u) v) (L (sam u))) + 𝔼 u,
        (1 - 2 * (𝔼 v, err (B (sam u) v) (L (sam u)))) *
          (𝔼 s, err (A (sam u) (G s)) (L (sam u))) := by
  have h (a b : Bool) : (if a != b then (1 : ℝ) else 0) = err a b := by
    cases a <;> cases b <;> rfl
  have hx (s : S) (p : U × V) :
      (if compareRuns sam A B (G s) p then (1 : ℝ) else 0) =
        err (A (sam p.1) (G s)) (B (sam p.1) p.2) := h ..
  simp only [hx, ← univ_product_univ, expect_product]
  rw [expect_comm univ univ (fun s u => 𝔼 v, err (A (sam u) (G s)) (B (sam u) v))]
  have hz (u : U) (s : S) := fresh (a := A (sam u) (G s)) (t := L (sam u)) (B (sam u))
  simp only [hz]
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]

/-- **Average-case simulation with an ordinary generator.** On inputs sampled by `sam`, the
ideal-uniform error of `A` against the label `L` averages at most `ε`. A fresh reference `B`
has error at most `γ<1/2` at each sampled input. If the signed gap of the label-free comparator
is at most `δ`, deterministic seed majority has error at most $2(\varepsilon+\delta)/(1-2\gamma)$.
Only the input sampling law is used: sampler collisions are allowed; taking `sam=id` gives the
uniform-input case. `L` appears in the guarantee, never in the comparison algorithm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(1)–(2), p. 274, asks for efficient average-case derandomization. This
quantitative finite reduction proves no claim of machine uniformity. -/
theorem simulation [Fintype R] [Nonempty R] [Fintype U] [Fintype V] [Nonempty V]
    (G : Fin (2 ^ d) → R) (sam : U → X) (A : X → R → Bool) (B : X → V → Bool) (L : X → Bool)
    (ε δ γ : ℝ) (hγ : γ < 1 / 2) (href : ∀ u, (𝔼 v, err (B (sam u) v) (L (sam u))) ≤ γ)
    (hideal : (𝔼 u, 𝔼 z, err (A (sam u) z) (L (sam u))) ≤ ε)
    (hgap : gap G (compareRuns sam A B) ≤ δ) :
    (𝔼 u, err (simulate G A (sam u)).1 (L (sam u))) ≤ 2 * (ε + δ) / (1 - 2 * γ) := by
  let q (u : U) := 𝔼 v, err (B (sam u) v) (L (sam u))
  let g (u : U) := 𝔼 s, err (A (sam u) (G s)) (L (sam u))
  let p (u : U) := 𝔼 z, err (A (sam u) z) (L (sam u))
  let w (u : U) := 1 - 2 * q u
  have qpos (u : U) : 0 ≤ q u := le_expect univ_nonempty fun _ _ => err_nonneg ..
  have gp (u : U) : 0 ≤ g u := le_expect univ_nonempty fun _ _ => err_nonneg ..
  have pp (u : U) : 0 ≤ p u := le_expect univ_nonempty fun _ _ => err_nonneg ..
  have hlo (u : U) : (1 - 2 * γ) * g u ≤ w u * g u :=
    mul_le_mul_of_nonneg_right (by dsimp [w, q]; linarith [href u]) (gp u)
  have hup (u : U) : w u * p u ≤ p u := by
    dsimp [w]; nlinarith [mul_nonneg (qpos u) (pp u)]
  have low := expect_le_expect (s := univ) fun u _ => hlo u
  have high := expect_le_expect (s := univ) fun u _ => hup u
  have hb := expect_le_expect (s := univ) fun u _ => (tally G A (sam u) (L (sam u))).2
  change (𝔼 u, err (simulate G A (sam u)).1 (L (sam u))) ≤ 𝔼 u, 2 * g u at hb
  rw [← mul_expect] at low hb
  unfold gap at hgap
  have hi := observed (id : R → R) sam A B L
  simp only [id_eq] at hi
  rw [observed G sam A B L, hi] at hgap
  change (_ + (𝔼 u, w u * g u)) - (_ + (𝔼 u, w u * p u)) ≤ δ at hgap
  have fac : 0 < 1 - 2 * γ := by linarith
  apply (le_div_iff₀ fac).2
  change (𝔼 u, p u) ≤ ε at hideal
  nlinarith [mul_le_mul_of_nonneg_right hb fac.le]

/-- **Amplifying the tested algorithm.** For a fixed input `x` and `k` private tapes, run the
base Boolean algorithm `B` on each tape and take strict majority (false on ties). These `k`
base runs, not all generator seeds, are what a challenge run of the amplified algorithm uses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, starts with a BPP language. This specific finite repetition procedure
is supplied here for the simulation. -/
def amplify (k : ℕ) (B : X → V → Bool) (x : X) (v : Fin k → V) : Bool :=
  decide (k < 2 * #{i | B x (v i) = true})

private theorem coord {V : Type} [Fintype V] [Nonempty V] (F : V → ℝ) (j : Fin k) :
    (𝔼 z : Fin k → V, F (z j)) = 𝔼 v, F v := by
  let e := Equiv.piSplitAt j fun _ => V
  rw [Fintype.expect_equiv e (fun z => F (z j)) (fun p => F p.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp

/-- **Error on genuinely independent amplification tapes.** If the base run on the given input
misses its label with probability at most one third, strict majority of `k>0` independent
uniform tapes errs with probability at most $\exp(-k/18)$. Independence is used only for the
ideal reference distribution, not asserted of the `k` parts of a generator output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9, p. 274, asks for inverse-polynomial simulation error. This finite tape-space
estimate supplies amplification in the proof here. -/
theorem amplified_error [Fintype V] [Nonempty V] (B : X → V → Bool) (x : X) (b : Bool)
    (hk : 0 < k) (h : (𝔼 v, err (B x v) b) ≤ 1 / 3) :
    (𝔼 z : Fin k → V, err (amplify k B x z) b) ≤ Real.exp (-(k : ℝ) / 18) := by
  classical
  let F v := err (B x v) b
  let S (z : Fin k → V) := ∑ j, F (z j)
  let mass : ℝ := (Fintype.card V : ℝ)⁻¹
  have hp : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have pk : (0 : ℝ) < k := by exact_mod_cast hk
  have total : ∑ _v : V, mass = 1 := by simp [mass, hp.ne']
  have hm : ∑ z : Fin k → V, mass ^ k * S z = k * (𝔼 v, F v) := calc
    _ = 𝔼 z, S z := by simp [expect, mass, NNRat.smul_def, ← mul_sum]
    _ = ∑ j : Fin k, 𝔼 z : Fin k → V, F (z j) := expect_sum_comm ..
    _ = _ := by simp [coord]
  have hd (i : Fin k) (v z : Fin k → V) (he : ∀ j, j ≠ i → v j = z j) : |S v - S z| ≤ 1 := by
    have e : S v - S z = F (v i) - F (z i) := by
      simp only [S, ← sum_sub_distrib]
      exact sum_eq_single i (fun j _ hij => by simp [he j hij]) (by simp)
    rw [e]; dsimp [F, err]; split <;> split <;> norm_num
  have mc := mcdiarmid_product_general (α := fun _ : Fin k => V) (fun _ _ => mass)
    (fun _ _ => by positivity) (fun _ => total) S (fun _ => 1) (fun _ => zero_le_one)
    (k / 6) (by positivity) hd
  simp only [prod_const, card_univ, Fintype.card_fin, hm, one_pow, sum_const, nsmul_eq_mul,
    mul_one] at mc
  have hex : -2 * ((k : ℝ) / 6) ^ 2 / k = -k / 18 := by field_simp; ring
  rw [hex] at mc
  have cover : univ.filter (fun z : Fin k → V => amplify k B x z ≠ b) ⊆
      univ.filter (fun z => (k : ℝ) / 6 ≤ S z - k * (𝔼 v, F v)) := by
    intro z hz
    have he := half_bad (fun j => B x (z j)) b (mem_filter.mp hz).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (𝔼 v, F v) ≤ 1 / 3 at h
    change (k : ℝ) / 2 ≤ S z at he
    nlinarith [mul_le_mul_of_nonneg_left h pk.le]
  have hc : ((univ.filter (fun z : Fin k → V => amplify k B x z ≠ b)).card : ℝ) ≤
      (univ.filter (fun z => (k : ℝ) / 6 ≤ S z - k * (𝔼 v, F v))).card :=
    Nat.cast_le.mpr (card_le_card cover)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ mass ^ k)).trans mc)
  simp [err, expect, NNRat.smul_def, mass, sum_ite, mul_comm]

/-- **Inverse-square average error.** For a sampler `sam`, let the base decision routine have
uniform-tape error at most $1/3$ on every sampled input. The challenge is a vector of `k>0`
tapes, with the ideal law uniform; only the generator emits the possibly dependent vector. If
$\exp(-k/18)\le1/(12n^2)$ and the ordinary comparison gap is at most $1/(12n^2)$, enumerating
all generator seeds gives error at most $1/n^2$ on the sampler law. The comparison uses one
sampled input, `k` challenge runs of the base routine and one fresh reference run, independent
of the seed count. No algorithm for the true labels is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(1)–(2), p. 274, asks for inverse-square error and a uniform runtime conclusion.
Here only the displayed finite gap and error transfer are proved. -/
theorem inverse_square [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (sam : U → X) (B : X → V → Bool) (L : X → Bool) (n : ℕ) (hn : 0 < n) (hk : 0 < k)
    (G : Fin (2 ^ d) → Fin k → V) (h : ∀ u, (𝔼 v, err (B (sam u) v) (L (sam u))) ≤ 1 / 3)
    (ham : Real.exp (-(k : ℝ) / 18) ≤ 1 / (12 * n ^ 2 : ℝ))
    (hgap : gap G (compareRuns sam (amplify k B) B) ≤ 1 / (12 * n ^ 2 : ℝ)) :
    (𝔼 u, err (simulate G (amplify k B) (sam u)).1 (L (sam u))) ≤ 1 / (n : ℝ) ^ 2 := by
  have hav : (𝔼 u, 𝔼 z, err (amplify k B (sam u) z) (L (sam u))) ≤ 1 / (12 * n ^ 2 : ℝ) :=
    expect_le univ_nonempty fun u _ => (amplified_error B _ _ hk (h u)).trans ham
  apply (simulation G sam (amplify k B) B L _ _ _ (by norm_num) h hav hgap).trans_eq
  field_simp; ring

/-- **Ordinary bit-string tapes at inverse-length security.** Use `k` blocks of `r>0` bits, so
one ordinary challenge has `m=kr` bits. For a length parameter `n>0`, the sufficient choice
`k≥216n²` is polynomial (not optimized). If the one comparator has signed gap at most `1/m`,
and the base error is at most one third at each sampled input, deterministic majority has
error at most `1/n²`. Splitting a *uniform* word is a bijection onto the product tape space.
Nothing in the test splits or uses a generator seed. Setting the sampler to the identity
specializes this to uniform inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.9(1)–(2), p. 274, asks for average-case derandomization from an ordinary
`(m,1/m)` generator against uniform algorithms. This is a finite bit-length specialization with
explicit parameters, conditional on security for the constructed test. -/
theorem bit_budget [Fintype U] [Nonempty U] (sam : U → X) {r : ℕ} (hr : 0 < r)
    (B : X → (Fin r → Bool) → Bool) (L : X → Bool) (n : ℕ) (hn : 0 < n) (hk : 216 * n ^ 2 ≤ k)
    (G : Fin (2 ^ d) → Fin (k * r) → Bool)
    (h : ∀ u, (𝔼 v, err (B (sam u) v) (L (sam u))) ≤ 1 / 3) :
    let e : (Fin (k * r) → Bool) ≃ (Fin k → Fin r → Bool) :=
      (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
    let T := compareRuns sam (amplify k B) B
    gap G (fun z => T (e z)) ≤ 1 / (k * r : ℝ) →
      (𝔼 u, err (simulate (fun s => e (G s)) (amplify k B) (sam u)).1 (L (sam u))) ≤
        1 / (n : ℝ) ^ 2 := by
  intro e T hs
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (216 : ℝ) * (n : ℝ) ^ 2 ≤ k := by exact_mod_cast hk
  have hm : 12 * (n : ℝ) ^ 2 ≤ (k : ℝ) * r := by
    have := Nat.le_mul_of_pos_right k hr
    exact (by nlinarith : 12 * (n : ℝ) ^ 2 ≤ k).trans (by exact_mod_cast this)
  apply inverse_square sam B L n hn (by nlinarith) _ h
  · rw [neg_div, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.add_one_le_exp ((k : ℝ) / 18)]
  · have base := Fintype.expect_equiv e (fun z => 𝔼 v, if T (e z) v then (1 : ℝ) else 0)
        (fun z => 𝔼 v, if T z v then (1 : ℝ) else 0) (fun _ => rfl)
    unfold gap at hs ⊢
    rw [base] at hs
    exact hs.trans (one_div_le_one_div_of_le (by positivity) hm)

end SamplableInputSimulation
