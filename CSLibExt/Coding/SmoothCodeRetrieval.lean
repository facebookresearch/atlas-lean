/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.PrivateInformationRetrievalSchemes
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Retrieval and corruption from smooth queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1)–(2), pp. 272–273.
Vadhan asks for local-decoding and private-retrieval consequences of a supplied smooth code. The
finite protocol, rounded fixed-width communication count and dependence-sensitive error statements
are proved here; no explicit polylogarithmic code construction is claimed. -/

public section

namespace Coding.SmoothRetrieval

open Cslib.Crypto.PrivateInformationRetrieval Finset MeasureTheory
open scoped ENNReal

/-- **Nonadaptive decoding data.**
A length-$n$ Boolean database is encoded in $N$ symbols of type $A$. A requested bit and
private coins determine all $q$ coordinate queries before any answers are seen. The client
uses the index, coins and the $q$ returned symbols to compute its bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, p. 272;
the smooth-code setup is represented by a query tuple and a separate answer combiner with a
supplied coin law. -/
structure Decoder (n N q : ℕ) (A R : Type*) where
  encode : (Fin n → Bool) → Fin N → A
  coins : PMF R
  query : Fin n → R → Fin q → Fin N
  combine : Fin n → R → (Fin q → A) → Bool

variable {n N q : ℕ} {A R : Type*} (D : Decoder n N q A R)

/-- **Decode one bit of a supplied word.**
At each of the $q$ predetermined positions, look up the symbol in the supplied word and
feed the resulting tuple to the combiner. The word need not be an encoding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), pp. 272–273;
this defines the same oracle computation on clean or corrupted words, as required by the question.
-/
@[expose] def run (w : Fin N → A) (i : Fin n) (r : R) :=
  D.combine i r (fun s ↦ w (D.query i r s))

/-- **Clean correctness and uniform query marginals.**
On each encoded message the decoder is correct with probability one for each requested
index. Each server's projected query law is uniform on the same nonempty coordinate set;
no condition is imposed on the joint query tuple or on zero-mass coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, p. 272; this is the smooth-code premise, expressed as equalities of probabilities and marginal laws. -/
abbrev Smooth [NeZero N] := (∀ x i, D.coins.toOuterMeasure {r | run D (D.encode x) i r = x i} = 1) ∧
  ∀ i s, D.coins.map (fun r ↦ D.query i r s) = PMF.uniformFintype (Fin N)

private noncomputable def live (p : PMF R) (r : R) : R := by
  classical exact if r ∈ p.support then r else p.support_nonempty.choose
private lemma live_mem (p : PMF R) (r : R) : live p r ∈ p.support := by
  classical
  unfold live; split_ifs with h
  · exact h
  · exact p.support_nonempty.choose_spec
private lemma live_map {B : Type*} (p : PMF R) (f : R → B) :
    p.map (fun r ↦ f (live p r)) = p.map f := by
  classical
  ext b : 1; simp only [PMF.map_apply]; apply tsum_congr; intro r
  by_cases h : r ∈ p.support
  · simp [live, h]
  · simp [(p.apply_eq_zero_iff r).mpr h]

/-- **One replicated server per smooth query.**
Server $s$ receives one coordinate and reads its symbol from the encoded database. The
client alone retains its index and coins. A null-mass coin is redirected to a supported one
so that the scheme also meets the API's pointwise correctness requirement on such coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(2), pp. 272–273;
the exercise asks for the scheme. This construction supplies its algorithms and reconciles
almost-sure and pointwise correctness. -/
noncomputable def scheme : UniformScheme n Bool (Fin q) (Fin N) A R (Fin n × R) where
  coins := D.coins
  query i r := (D.query i (live D.coins r), i, live D.coins r)
  answer _ x j := D.encode x j
  reconstruct c a := D.combine c.1 c.2 a

/-- **Joint law for any selected group of servers.**
For each requested index, the visible query law of a coalition is exactly the original
coin law projected onto the indicated coordinates of the nonadaptive query tuple. This
identity preserves correlations and makes no coalition privacy assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, p. 272;
only single-server privacy is required there. The joint-law identity for the constructed scheme is
proved here. -/
theorem coalition (T : Finset (Fin q)) (i : Fin n) :
    (scheme D).coalitionLaw T i = D.coins.map (fun r (s : T) ↦ D.query i r s) :=
  live_map D.coins (fun r (s : T) ↦ D.query i r s)

/-- **Private retrieval from a smooth decoder.**
For positive code length and a finite nonempty answer alphabet, the constructed PIR scheme
returns the requested bit for every coin value. Each individual query law is uniform and
therefore independent of the index. Its fixed-width communication is exactly the sum of
the ceiling binary logarithms of the two alphabet sizes, multiplied by the server count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(2), p. 273;
it asks for a logarithmic communication bound. Here exact single-server privacy, correctness and
the rounded fixed-width cost are proved in the scheme API. -/
theorem retrieval [NeZero N] [Fintype A] [Nonempty A] (h : Smooth D) :
    (scheme D).PerfectlyCorrect ∧ (∀ s i, (scheme D).queryLaw s i = PMF.uniformFintype (Fin N)) ∧
    (scheme D).PerfectlyPrivate ∧ (scheme D).communication =
      q * (Nat.clog 2 N + Nat.clog 2 (Fintype.card A)) := by
  have hu (s : Fin q) (i : Fin n) : (scheme D).queryLaw s i = PMF.uniformFintype (Fin N) :=
    (live_map D.coins (fun r ↦ D.query i r s)).trans (h.2 i s)
  refine ⟨fun x i r ↦ ?_, hu, fun s i j ↦ (hu s i).trans (hu s j).symm, ?_⟩
  · exact (D.coins.toOuterMeasure_apply_eq_one_iff _).mp (h.1 x i) (live_mem D.coins r)
  · simp [UniformScheme.communication, uniformCommunication]

/-- **One server's complete visible exchange.**
For a smooth decoder and a fixed database, the joint law of the coordinate a given server
receives and the symbol it returns is obtained by sampling a uniform coordinate and reading
the codeword there. Thus this whole exchange is independent of the desired index. The
statement concerns one server's exchange only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(2), pp. 272–273;
the source requires the marginal query law to hide the index. The joint query-and-answer law of
one server is derived here. -/
theorem server_view [NeZero N] (h : Smooth D) (x : Fin n → Bool) (s : Fin q) (i : Fin n) :
    (scheme D).coins.map (fun r ↦
      let j := ((scheme D).query i r).1 s
      (j, (scheme D).answer s x j)) =
    (PMF.uniformFintype (Fin N)).map (fun j ↦ (j, D.encode x j)) := by
  rw [← h.2 i s, PMF.map_comp]
  exact live_map D.coins (fun r ↦ (D.query i r s, D.encode x (D.query i r s)))

/-- **Real probability of a coin event.**
Sum the probability mass of the coins in an event, expressed as a real number. This measure
is used for the original decoder's error, including when the queried positions coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), pp. 272–273; here the exercise's probabilities are expressed using the supplied PMF. -/
@[expose] noncomputable def chance (p : PMF R) (E : Set R) := (p.toOuterMeasure E).toReal

private lemma chance_univ (p : PMF R) : p.toOuterMeasure Set.univ = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
private lemma finite_event (p : PMF R) (E : Set R) : p.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    ((p.toOuterMeasure.mono (Set.subset_univ E)).trans_eq (chance_univ p))

private lemma chance_sum [Fintype R] (p : PMF R) (E : Set R) [DecidablePred (· ∈ E)] :
    chance p E = ∑ r, if r ∈ E then (p r).toReal else 0 := by
  classical
  simp only [chance, PMF.toOuterMeasure_apply_fintype, Set.indicator_apply]
  rw [ENNReal.toReal_sum (fun r _ ↦ ?_)]; · apply sum_congr rfl; intro r _; split_ifs <;> rfl
  split_ifs
  · exact p.apply_ne_top _
  · simp

/-- **Touch probability for a damaged coordinate set.**
This is the probability, over private coins, of reading at least one position in the given
set. It depends on the joint tuple; repetitions do not count as several touch events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273; the exercise asks for a corruption radius. The exact exposure event is isolated here. -/
@[expose] noncomputable def touch (i : Fin n) (E : Finset (Fin N)) :=
  chance D.coins {r | ∃ s, D.query i r s ∈ E}

private lemma one_slot [NeZero N] (h : Smooth D) (i : Fin n) (s : Fin q) (E : Finset (Fin N)) :
    chance D.coins {r | D.query i r s ∈ E} = E.card / (N : ℝ) := by
  unfold chance
  change (D.coins.toOuterMeasure ((fun r ↦ D.query i r s) ⁻¹' (E : Set _))).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, h.2, PMF.toOuterMeasure_apply_finset]
  simp [PMF.uniformFintype_apply, nsmul_eq_mul, div_eq_mul_inv]

/-- **Excess hits account exactly for union-bound slack.**
For $q$ uniformly distributed queries and a damaged set $E$, let $H(r)$ count slots hitting
$E$ at coin $r$. The chance of any hit plus the expected number of hits beyond the first is
$q|E|/N$. This holds even if several slots always ask the same question.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273; the requested local-decoding radius does not state this finite identity for correlated queries. -/
theorem overlap [Fintype R] [NeZero N] (h : Smooth D) (i : Fin n) (E : Finset (Fin N)) :
    touch D i E + ∑ r, (D.coins r).toReal *
      (((univ.filter fun s ↦ D.query i r s ∈ E).card - 1 : ℕ) : ℝ) = q * (E.card / (N : ℝ)) := by
  classical
  let f (r : R) (s : Fin q) := D.query i r s ∈ E
  have joint (r : R) : (if ∃ s, f r s then (D.coins r).toReal else 0) + (D.coins r).toReal *
      ((#{s | f r s} - 1 : ℕ) : ℝ) = ∑ s, if f r s then (D.coins r).toReal else 0 := by
    by_cases H : ∃ s, f r s
    · have hn : 0 < #{s | f r s} := card_pos.mpr (by obtain ⟨s, hs⟩ := H; exact ⟨s, by simp [hs]⟩)
      rw [ite_eq_left H, Nat.cast_sub hn, ← sum_filter]; simp only [sum_const, nsmul_eq_mul]; ring
    · simp [not_exists.mp H]
  rw [touch, chance_sum, ← sum_add_distrib]
  calc _ = ∑ r, ∑ s, if f r s then (D.coins r).toReal else 0 :=
            sum_congr rfl fun r _ ↦ joint r
    _ = ∑ _ : Fin q, (E.card / (N : ℝ)) := by
      rw [sum_comm]; apply sum_congr rfl; intro s _
      rw [← one_slot D h i s E, chance_sum]; rfl
    _ = _ := by simp [nsmul_eq_mul]

private lemma union_bound [NeZero N] (h : Smooth D) (i : Fin n) (E : Finset (Fin N)) :
    touch D i E ≤ q * (E.card / (N : ℝ)) := by
  let F (s : Fin q) := {r | D.query i r s ∈ E}
  have incl : {r | ∃ s, D.query i r s ∈ E} ⊆ ⋃ s, F s := fun _ hr ↦ Set.mem_iUnion.mpr hr
  have ub := (D.coins.toOuterMeasure.mono incl).trans
    (measure_iUnion_fintype_le D.coins.toOuterMeasure F)
  have fin : ∑ s, D.coins.toOuterMeasure (F s) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun s _ ↦ finite_event D.coins (F s))
  have H := ENNReal.toReal_mono fin ub
  rw [ENNReal.toReal_sum (fun s _ ↦ finite_event D.coins (F s))] at H
  calc _ ≤ ∑ s, chance D.coins (F s) := H
    _ = _ := by
      simp only [F, one_slot D h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Dependence-sensitive range of damage exposure.**
For a positive number of uniform query slots, the chance of reading a fixed damaged set is
between its density and the lesser of one and $q$ times its density. The lower bound uses a
single slot and the upper bound uses their union; neither presumes independent sampling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273;
the exercise asks about decoding error. The lower bound here is for exposure only, not for decoder
error. -/
theorem exposure_range [NeZero q] [NeZero N] (h : Smooth D) (i : Fin n) (E : Finset (Fin N)) :
    touch D i E ∈ Set.Icc (E.card / (N : ℝ)) (min 1 (q * (E.card / (N : ℝ)))) := by
  refine ⟨?_, le_min ?_ (union_bound D h i E)⟩
  · rw [← one_slot D h i (0 : Fin q) E]
    exact ENNReal.toReal_mono (finite_event D.coins _) (D.coins.toOuterMeasure.mono
      (show {r | D.query i r 0 ∈ E} ⊆ {r | ∃ s, D.query i r s ∈ E} from fun _ hr ↦ ⟨0, hr⟩))
  · let E' := {r : R | ∃ s, D.query i r s ∈ E}
    have H : D.coins.toOuterMeasure E' ≤ 1 :=
      (D.coins.toOuterMeasure.mono (Set.subset_univ _)).trans_eq (chance_univ D.coins)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top H).trans_eq ENNReal.toReal_one

/-- **The original decoder fails only upon exposure to damage.**
For a smooth decoder, a message, and a received word, let $E$ be their set of differing
encoded coordinates. The conditional error for any one requested bit is at most the actual
chance of a query hitting $E$, and that chance is at most $q|E|/N$. No independence of the
queries is used, and even the coin space need not be finite for this bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273;
the question asks for radius $1/(3q)$. Here the hit-event bound and the full error-versus-distance
estimate are proved. -/
theorem damaged [NeZero N] [DecidableEq A] (h : Smooth D) (x : Fin n → Bool) (w : Fin N → A)
    (i : Fin n) : let E := univ.filter fun j ↦ w j ≠ D.encode x j
    chance D.coins {r | run D w i r ≠ x i} ≤ touch D i E ∧
      touch D i E ≤ q * ((hammingDist w (D.encode x) : ℝ) / N) := by
  classical
  intro E
  refine ⟨ENNReal.toReal_mono (finite_event D.coins _) (D.coins.toOuterMeasure_mono ?_), ?_⟩
  · rintro r ⟨hw, hr⟩; change ∃ s, D.query i r s ∈ E
    by_contra! hh
    have eq : (fun s ↦ w (D.query i r s)) = fun s ↦ D.encode x (D.query i r s) := by
      funext s; simpa [E] using hh s
    have ok := (D.coins.toOuterMeasure_apply_eq_one_iff _).mp (h.1 x i) hr
    apply hw; change D.combine i r _ = _; rw [eq]; exact ok
  · exact union_bound D h i E

/-- **Error at a specified relative damage level.**
For a smooth decoder with $q>0$ queries and positive block length, at relative Hamming
distance at most $\delta$ from the encoding, each requested bit has error probability at most
$\min(1,q\delta)$ under the original decoder, including if some or all of its coordinate
queries are repeated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273;
the exercise asks for the particular radius $1/(3q)$. Here the error is bounded at an arbitrary
relative distance. -/
theorem error_of_fraction [NeZero N] [NeZero q] [DecidableEq A] (h : Smooth D) (x : Fin n → Bool)
    (w : Fin N → A) (i : Fin n) {δ : ℝ} (hd : (hammingDist w (D.encode x) : ℝ) / N ≤ δ) :
    chance D.coins {r | run D w i r ≠ x i} ≤ min 1 (q * δ) := by
  have H := damaged D h x w i
  exact le_min (H.1.trans ((exposure_range D h i _).2.trans (min_le_left ..)))
    (H.1.trans (H.2.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q))))

/-- **Two-thirds local decoding up to the smooth-code radius.**
For a positive block length $N$, let a smooth decoder use a finite coin type and $q$
requests. If $3q$ times the number of damaged coordinates is at most $N$, then on every
requested message bit its failure probability over its private coins is at most $1/3$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1), p. 273; this proves the requested local decoding guarantee with an inclusive integer error budget. -/
theorem local_decoder [Finite R] [NeZero N] [DecidableEq A] (h : Smooth D)
    (x : Fin n → Bool) (w : Fin N → A) (i : Fin n) (he : 3 * q * hammingDist w (D.encode x) ≤ N) :
    2 / 3 ≤ chance D.coins {r | run D w i r = x i} := by
  classical
  let := Fintype.ofFinite R
  have H := (damaged D h x w i).1.trans (damaged D h x w i).2
  have hb : (q : ℝ) * (hammingDist w (D.encode x) / (N : ℝ)) ≤ 1 / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
    have hh : (3 : ℝ) * q * hammingDist w (D.encode x) ≤ N := by exact_mod_cast he
    linarith
  have hc : chance D.coins {r | run D w i r = x i} +
      chance D.coins {r | run D w i r ≠ x i} = 1 := by
    rw [chance_sum, chance_sum, ← sum_add_distrib]
    calc _ = ∑ r, (D.coins r).toReal := sum_congr rfl fun r _ ↦ by
              by_cases hr : run D w i r = x i <;> simp [hr]
      _ = 1 := by
        have hh := chance_sum D.coins Set.univ
        rw [chance, chance_univ] at hh; simpa using hh.symm
  linarith

end Coding.SmoothRetrieval
