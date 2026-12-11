/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Necessary advice capacity for black-box generators

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Proposition 7.72, pp. 266–267, and p. 269; the book bounds advice via the list criterion
and an extractor argument; the union-of-ranges and binomial inequalities here use unrestricted
output events. -/

@[expose] public section
namespace Complexity.GeneratorAdviceLowerBound
open Finset
variable {X D Y A : Type*} [Fintype X] [Fintype D] [Fintype Y] [DecidableEq Y] [Fintype A]

/-- **Outputs reachable from a single generator.** For a row $x$ in a finite-seed generator
family $G$, take its set of distinct outputs. Its size counts collisions only once, even
when many seeds at $x$ have the same output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Construction 7.71, p. 266; Γ(f,y)=Gᶠ(y) treats an oracle truth table as a row; here the
distinct outputs of an arbitrary finite row form its support. -/
def support (G : X → D → Y) (x : X) : Finset Y := univ.image (G x)

/-- **Advice sufficient to identify a distinguished row.** For each output event $T$, the
advice decoder supplies one row per advice value. Any row whose output hits $T$ with
probability strictly above its uniform density plus $e$ must occur among those reconstructions.
Seeds and output symbols are uniform on their finite alphabets; division by zero is zero.
Different events need not use the same decoder table. There is no computation bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Proposition 7.72, pp. 266–267; the unrestricted-time criterion bounds each event’s list
by 2ᵏ. Here advice enumerates all rows with strictly positive excess above ε. -/
def Covers (G : X → D → Y) (e : ℝ) (decode : Finset Y → A → X) := ∀ T x,
  (T.card : ℝ) / Fintype.card Y + e < (univ.filter fun d ↦ G x d ∈ T).card / (Fintype.card D : ℝ) →
    ∃ a, decode T a = x

private lemma trapped [Nonempty D] [Nonempty Y] {G : X → D → Y} {e : ℝ}
    {decode : Finset Y → A → X} (h : Covers G e decode) (T : Finset Y)
    (ht : (T.card : ℝ) < (1 - e) * Fintype.card Y) :
    (univ.filter fun x ↦ support G x ⊆ T).card ≤ Fintype.card A := by
  classical
  have hy : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  apply (card_le_card (t := univ.image (decode T)) ?_).trans (card_image_le.trans_eq card_univ)
  intro x hx; have sub := (mem_filter.mp hx).2
  have hu : (univ.filter fun d ↦ G x d ∈ T) = univ :=
    eq_univ_of_forall fun d ↦ mem_filter.mpr ⟨mem_univ _,sub (mem_image_of_mem _ (mem_univ d))⟩
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨a,ha⟩ := h T x (by
    rw [hu, card_univ, div_self hD]
    linarith [(div_lt_iff₀ hy).mpr ht])
  exact mem_image.mpr ⟨a,mem_univ _,ha⟩

/-- **Advice versus union of generator ranges.** Let $K$ be the number of advice values,
$D>0$ the number of seeds and $M>0$ the output alphabet size. If there are more than $K$
rows and the advice identifies every row with one-sided advantage greater than $e$, then
$(1-e)M\le(K+1)D$. This bound uses only the ability to test an arbitrary union of ranges;
it does not assert a limitation on tests restricted to small circuits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Proposition 7.72, pp. 266–267, and p. 269; p. 269 states k≥m−d−log₂(1/ε)−1. Here a union
of K+1 row supports yields (1−ε)M≤(K+1)D when there are >K rows and all events are allowed. -/
theorem range_bound [Nonempty D] [Nonempty Y] {G : X → D → Y} {e : ℝ}
    {decode : Finset Y → A → X} (h : Covers G e decode) (hn : Fintype.card A < Fintype.card X) :
    (1 - e) * Fintype.card Y ≤ (Fintype.card A + 1 : ℝ) * Fintype.card D := by
  classical
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := Fintype.card A+1)
    (by simpa using hn)
  let T := S.biUnion (support G)
  have hsize : T.card ≤ (Fintype.card A + 1) * Fintype.card D := calc
    _ ≤ ∑ x ∈ S, (support G x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, Fintype.card D := sum_le_sum fun x _ ↦ card_image_le.trans_eq card_univ
    _ = _ := by simp [hs]
  by_contra! hl
  have hsmall : (T.card : ℝ) < (1 - e) * Fintype.card Y := lt_of_le_of_lt (by
exact_mod_cast hsize) hl
  have sub : S ⊆ univ.filter fun x ↦ support G x ⊆ T := fun x hx ↦ mem_filter.mpr
    ⟨mem_univ _,fun _ hy ↦ mem_biUnion.mpr ⟨x,hx,hy⟩⟩
  have hh := (card_le_card sub).trans (trapped h T hsmall); omega

/-- **Counting all small output tests gives a second advice bound.** Write $N,M,D,K$ for
the number of rows, output symbols, seeds and advice values. Suppose $0<D\le t\le M$, with
$M>0$ and $t<(1-e)M$, and advice covers all distinguished rows. Then
$N\binom{M-D}{t-D}\le K\binom Mt$. More precisely, each row with $r$ distinct outputs
contributes $\binom{M-r}{t-r}$ to the left-hand count. The differences here are exact since
$r\le D\le t\le M$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, Proposition 7.72, pp. 266–267, and p. 269; the source bounds the list for each test;
counting all t-subsets containing a row support gives the binomial inequality here for
D≤t<(1−ε)M. -/
theorem target_count [Nonempty D] [Nonempty Y] {G : X → D → Y} {e : ℝ}
    {decode : Finset Y → A → X} (h : Covers G e decode) {t : ℕ} (hd : Fintype.card D ≤ t)
    (ht : t ≤ Fintype.card Y) (he : (t : ℝ) < (1 - e) * Fintype.card Y) :
    let M := Fintype.card Y
    let Dn := Fintype.card D
    let sum := ∑ x : X, (M - (support G x).card).choose (t - (support G x).card)
    Fintype.card X * (M-Dn).choose (t-Dn) ≤ sum ∧ sum ≤ Fintype.card A * M.choose t := by
  classical
  intro M Dn sum
  let tests : Finset (Finset Y) := univ.powersetCard t
  have hlen (x : X) : (support G x).card ≤ Dn := card_image_le.trans_eq card_univ
  have eqn (U : Finset Y) (hu : U.card ≤ t) :
      (M-U.card).choose (t-U.card) = (tests.filter (U ⊆ ·)).card := by
    symm; simpa [tests,M] using card_filter_powersetCard_subset U univ t (subset_univ _) hu
  have one (x : X) :
      (M-Dn).choose (t-Dn) ≤ (M-(support G x).card).choose (t-(support G x).card) := by
    obtain ⟨U,hsu,hu⟩ := (support G x).exists_superset_card_eq (hlen x) (hd.trans ht)
    have heq : (M-Dn).choose (t-Dn) = (tests.filter (U ⊆ ·)).card := by
      simpa only [hu] using eqn U (hu.trans_le hd)
    rw [heq, eqn _ ((hlen x).trans hd)]
    apply card_le_card; intro T hT
    exact mem_filter.mpr ⟨(mem_filter.mp hT).1,hsu.trans (mem_filter.mp hT).2⟩
  constructor
  · simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s := (univ : Finset X)) (fun x _ ↦ one x))
  · dsimp only [sum]; simp_rw [fun x ↦ eqn (support G x) ((hlen x).trans hd),card_filter]
    rw [sum_comm]; calc
      _ ≤ ∑ _T ∈ tests, Fintype.card A := by
        apply sum_le_sum; intro T hT
        rw [← card_filter]; apply trapped h T
        rwa [(mem_powersetCard.mp hT).2]
      _ = _ := by simp [tests,M,Nat.mul_comm]


/-- **Bit budget for finite black-box advice.** Suppose $k\ge1$, the generator uses $d$
uniform seed bits and has $m$ output bits, and there are more than $2^k$ candidate rows.
If every one-sided output test of advantage greater than $e<1/4$ can identify the row with
$k$ advice bits, then $m\le d+k$. This conclusion uses all output events as tests and
does not address computationally bounded distinguishers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.2, p. 269, following Proposition 7.72; the book gives k≥m−d−log₂(1/ε)−1. Here >2ᵏ rows,
k≥1, ε<1/4 and unrestricted tests give m≤d+k instead. -/
theorem bit_budget {k d m : ℕ} (hk : 0 < k) {G : X → (Fin d → Bool) → (Fin m → Bool)}
    {e : ℝ} (he : e < 1 / 4) {dec : Finset (Fin m → Bool) → (Fin k → Bool) → X}
    (h : Covers G e dec) (hn : 2 ^ k < Fintype.card X) : m ≤ d+k := by
  have hB := range_bound h (by simpa using hn)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hB
  by_contra! hlt
  have grow : (2 : ℝ)^(d+k+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) hlt
  have step : (3/4 : ℝ)*2^m < (1-e)*2^m := mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have adv : (2 : ℝ) ≤ 2^k := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have lim := mul_le_mul_of_nonneg_right adv (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d)
  rw [pow_succ,pow_add] at grow
  nlinarith only [step.trans_le hB, lim, grow]

end Complexity.GeneratorAdviceLowerBound
