/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.HadamardLocalDecoder
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Locally decodable codes and smooth decoders

A randomized oracle decoder for a code `C : (Fin k → ZMod 2) → (Fin n → Γ)` assigns to each
message coordinate `i` a probability mass function on terminating adaptive query trees, which
read positions of an oracle word in `Fin n → Γ` and output a bit. `locallyDecodableCode` gives
the predicates "local decoder" and "locally decodable code" of Katz and Trevisan (Definition 1),
a "smooth decoder" predicate that bounds the expected number of reads of each position on every
oracle word (their Definition 2 bounds the probability that a position is read), and the fact
that the Hadamard code is a `(2, δ, 1/2 - 2δ)`-locally decodable code for every `δ ∈ [0, 1]`.

## Main definitions

* `OracleQueryTree`, `OracleQueryTree.run`: adaptive query trees and their execution, which
  records every read, repetitions included.
* `OracleDecoder`, `QueryBounded`, `decodingProbability`, `expectedReads`: randomized oracle
  decoders, the query bound, the success probability and the expected number of reads of a
  position.
* `locallyDecodableCode`: the three predicates, with the Hadamard code as an instance.

## Implementation notes

The Hadamard decoder reads the received word at a uniform seed `y` and at `y + eᵢ` and adds the
two answers (`Hadamard.localDecode`); `Hadamard.card_localDecode_ne_le` bounds the number of
failing seeds by twice the number of corrupt positions, which gives success probability at least
`1 - 2δ`. Its positions are those of `Hadamard.encode`, reindexed by `hadamardPositionsEquiv`.

## References

* J. Katz and L. Trevisan, *On the Efficiency of Local Decoding Procedures for Error-Correcting
  Codes*, STOC 2000.
* S. Yekhanin, *Locally Decodable Codes*, Foundations and Trends in Theoretical Computer Science
  6(3), 2012.
-/

@[expose] public section

namespace Cslib.CodingTheory

open scoped ENNReal

inductive OracleQueryTree (Γ : Type*) (n : ℕ) where
  | output (bit : ZMod 2)
  | query (position : Fin n) (next : Γ → OracleQueryTree Γ n)

def OracleQueryTree.run {Γ : Type*} {n : ℕ} :
    OracleQueryTree Γ n → (Fin n → Γ) → ZMod 2 × List (Fin n)
  | .output bit, _ => (bit, [])
  | .query j next, w =>
    let result := (next (w j)).run w
    (result.1, j :: result.2)

abbrev OracleDecoder (Γ : Type*) (k n : ℕ) :=
  Fin k → PMF (OracleQueryTree Γ n)

def QueryBounded {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n) (q : ℕ) : Prop :=
  ∀ (i : Fin k) (t : OracleQueryTree Γ n), t ∈ (D i).support →
    ∀ w : Fin n → Γ, (t.run w).2.length ≤ q

noncomputable def decodingProbability {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n)
    (i : Fin k) (w : Fin n → Γ) (bit : ZMod 2) : ℝ≥0∞ :=
  (D i).toOuterMeasure {t | (t.run w).1 = bit}

noncomputable def expectedReads {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n)
    (i : Fin k) (w : Fin n → Γ) (j : Fin n) : ℝ≥0∞ :=
  ∑' t : OracleQueryTree Γ n, D i t * ((t.run w).2.count j : ℝ≥0∞)

structure LocalDecodingPredicates (Γ : Type*) (k n : ℕ) where
  localDecoder : OracleDecoder Γ k n → Prop
  locallyDecodable : Prop
  smoothDecoder : OracleDecoder Γ k n → Prop

/-- A fixed identification of the Hadamard code's $2^k$ positions with binary vectors. -/
noncomputable def hadamardPositionsEquiv (k : ℕ) :
    Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  (Fintype.equivFinOfCardEq (Hadamard.card_positions k)).symm

-- The positions of the Hadamard code, reindexed by `Fin n`, as seeds of its two-query decoder.
private noncomputable def hadamardSeedEquiv (k n : ℕ) (hLength : n = 2 ^ k) :
    Fin n ≃ (Fin k → ZMod 2) :=
  (finCongr hLength).trans (hadamardPositionsEquiv k)

-- The uniform distribution on the seeds.
private noncomputable def hadamardSeeds (k : ℕ) : PMF (Fin k → ZMod 2) :=
  PMF.ofFintype (fun _ => ((2 : ℝ≥0∞) ^ k)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Hadamard.card_positions, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (by simp))

-- The Hadamard code's two-query decoder: for coordinate `i` and a seed `y`, read the positions
-- of `y` and of `y + eᵢ` and add the two answers, transported to `ZMod 2` by `eΓ`.
private noncomputable def hadamardTree {Γ : Type*} (k n : ℕ) (hLength : n = 2 ^ k)
    (eΓ : Γ ≃ ZMod 2) (i : Fin k) (y : Fin k → ZMod 2) : OracleQueryTree Γ n :=
  .query ((hadamardSeedEquiv k n hLength).symm y) fun a =>
    .query ((hadamardSeedEquiv k n hLength).symm (y + Pi.single i 1)) fun b =>
      .output (eΓ a + eΓ b)

private theorem hadamardTree_run {Γ : Type*} (k n : ℕ) (hLength : n = 2 ^ k)
    (eΓ : Γ ≃ ZMod 2) (i : Fin k) (y : Fin k → ZMod 2) (w : Fin n → Γ) :
    (hadamardTree k n hLength eΓ i y).run w =
      (Hadamard.localDecode (fun z => eΓ (w ((hadamardSeedEquiv k n hLength).symm z))) i y,
        [(hadamardSeedEquiv k n hLength).symm y,
          (hadamardSeedEquiv k n hLength).symm (y + Pi.single i 1)]) := by
  simp [hadamardTree, OracleQueryTree.run, Hadamard.localDecode]

open scoped Finset in
-- The Hadamard code, with its positions reindexed and its alphabet transported, has a two-query
-- local decoder that succeeds with probability at least `1 - 2δ` within relative distance `δ`.
private theorem hadamard_exists_localDecoder {Γ : Type*} [DecidableEq Γ]
    (k n : ℕ) (hLength : n = 2 ^ k) (eΓ : Γ ≃ ZMod 2) (δ : ℝ) :
    ∃ D : OracleDecoder Γ k n, QueryBounded D 2 ∧
      ∀ (x : Fin k → ZMod 2) (i : Fin k) (w : Fin n → Γ),
        (hammingDist w (fun j => eΓ.symm
            (Hadamard.encode x (hadamardPositionsEquiv k (Fin.cast hLength j)))) : ℝ) ≤
          δ * (n : ℝ) →
        ENNReal.ofReal (1 / 2 + (1 / 2 - 2 * δ)) ≤ decodingProbability D i w (x i) := by
  set e := hadamardSeedEquiv k n hLength
  refine ⟨fun i => (hadamardSeeds k).map (hadamardTree k n hLength eΓ i), ?_, ?_⟩
  · intro i t ht w
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    simp [hadamardTree_run]
  · intro x i w hdist
    set w' : (Fin k → ZMod 2) → ZMod 2 := fun z => eΓ (w (e.symm z))
    -- Reindexing by `e` and transporting by `eΓ` preserve the Hamming distance.
    have hd : hammingDist w' (Hadamard.encode x) =
        hammingDist w (fun j => eΓ.symm
          (Hadamard.encode x (hadamardPositionsEquiv k (Fin.cast hLength j)))) := by
      unfold hammingDist
      refine Finset.card_equiv e.symm fun z => ?_
      have hz : hadamardPositionsEquiv k (Fin.cast hLength (e.symm z)) = z := by
        simp [e, hadamardSeedEquiv]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', hz]
      exact not_congr (Equiv.eq_symm_apply eΓ).symm
    have hbad := Hadamard.card_localDecode_ne_le x w' i
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun y => Hadamard.localDecode w' i y = x i)
    rw [Finset.card_univ, Hadamard.card_positions] at hsplit
    have hn : (n : ℝ) = 2 ^ k := by exact_mod_cast hLength
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    have hgood : (1 - 2 * δ) * 2 ^ k ≤
        (#{y | Hadamard.localDecode w' i y = x i} : ℝ) := by
      have h1 : (#{y | Hadamard.localDecode w' i y = x i} : ℝ) +
          #{y | ¬Hadamard.localDecode w' i y = x i} = 2 ^ k := by exact_mod_cast hsplit
      have h2 : (#{y | ¬Hadamard.localDecode w' i y = x i} : ℝ) ≤
          2 * hammingDist w' (Hadamard.encode x) := by
        exact_mod_cast hbad
      rw [hd] at h2
      rw [hn] at hdist
      nlinarith
    have hset : hadamardTree k n hLength eΓ i ⁻¹' {t | (t.run w).1 = x i} =
        ↑(Finset.univ.filter fun y => Hadamard.localDecode w' i y = x i) := by
      ext y
      simp [hadamardTree_run, w', e]
    have hprob : decodingProbability
        (fun i => (hadamardSeeds k).map (hadamardTree k n hLength eΓ i)) i w (x i) =
          ENNReal.ofReal ((#{y | Hadamard.localDecode w' i y = x i} : ℝ) / 2 ^ k) := by
      rw [decodingProbability, PMF.toOuterMeasure_map_apply, hset, PMF.toOuterMeasure_apply_finset,
        ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      simp only [hadamardSeeds, PMF.ofFintype_apply, Finset.sum_const, nsmul_eq_mul]
    rw [hprob]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hpos]
    linarith

-- The fixed statement takes `[Fintype Γ]`, `[Nonempty Γ]`, `hn`, `hδ` and `hc`, which neither the
-- predicates nor the Hadamard instance uses.
set_option linter.unusedVariables false in
/-- **Locally decodable codes and smooth decoders.** Let `Γ` be a nonempty finite alphabet,
`k` a natural number, `n > 0`, `q` a natural number, `0 ≤ δ ≤ 1`, `ε ≤ 1/2`, and `c ≥ 0`.
For a code `C : (Fin k → ZMod 2) → (Fin n → Γ)`, these predicates have the following
defining conditions. A randomized oracle decoder assigns to each `i : Fin k` a probability
mass function on terminating adaptive query trees; execution reads only the queried
positions and records a list containing every read, including repetitions.

`localDecoder D` holds exactly when every supported tree makes at most `q` reads on every
oracle word and, for every `x`, `i`, and `w` with `hammingDist w (C x) ≤ δ * n`,
`Pr[D^w(i) = x i] ≥ 1/2 + ε`. `locallyDecodable` holds exactly when such a decoder exists.
`smoothDecoder D` holds exactly when the same query bound holds, for every `i`, every
oracle word `w`, and every position `j` the expected read multiplicity is at most `c / n`,
and for every `x` and `i`, `Pr[D^(C x)(i) = x i] ≥ 1/2 + ε`. Probabilities are the PMF's
outer measure, and expected multiplicities are the sums of probability masses times
transcript counts, both in `ℝ≥0∞`.

The final conjunct states that the Hadamard code is a `(2, δ, 1/2 - 2δ)`-LDC for every
`δ ∈ [0, 1]`. Its positions are reindexed by `hadamardPositionsEquiv k`; `eΓ` transports
the binary alphabet and `hLength` transports the block length. In particular, take
`Γ = ZMod 2`, `eΓ = Equiv.refl (ZMod 2)`, `n = 2^k`, `hLength = rfl`, `q = 2`,
`ε = 1/2 - 2δ`, and `C x j = Hadamard.encode x (hadamardPositionsEquiv k j)`.
Negative advantages are allowed, so this instance includes `δ > 1/4`; a negative
success lower bound is represented by zero through `ENNReal.ofReal`.

Sources: J. Katz and L. Trevisan, "On the Efficiency of Local Decoding Procedures for
Error-Correcting Codes", STOC 2000; S. Yekhanin, "Locally Decodable Codes", Foundations and
Trends in Theoretical Computer Science 6(3), 2012. Katz and Trevisan's Definition 2 bounds the
probability that a position is read, not its expected number of reads on every oracle word. -/
@[nolint unusedArguments]
noncomputable def locallyDecodableCode {Γ : Type*} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (k n q : ℕ) (hn : 0 < n) (δ c ε : ℝ)
    (hδ : δ ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hε : ε ≤ 1 / 2)
    (C : (Fin k → ZMod 2) → (Fin n → Γ)) :
    { P : LocalDecodingPredicates Γ k n //
      (∀ D : OracleDecoder Γ k n, P.localDecoder D ↔
        QueryBounded D q ∧
          ∀ (x : Fin k → ZMod 2) (i : Fin k) (w : Fin n → Γ),
            (hammingDist w (C x) : ℝ) ≤ δ * (n : ℝ) →
              ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i w (x i)) ∧
      (P.locallyDecodable ↔ ∃ D : OracleDecoder Γ k n, P.localDecoder D) ∧
      (∀ D : OracleDecoder Γ k n, P.smoothDecoder D ↔
        QueryBounded D q ∧
          (∀ (i : Fin k) (w : Fin n → Γ) (j : Fin n),
            expectedReads D i w j ≤ ENNReal.ofReal (c / (n : ℝ))) ∧
          ∀ (x : Fin k → ZMod 2) (i : Fin k),
            ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i (C x) (x i)) ∧
      (∀ (eΓ : Γ ≃ ZMod 2) (hLength : n = 2 ^ k),
        q = 2 → ε = 1 / 2 - 2 * δ →
          C = (fun x j => eΓ.symm
            (Hadamard.encode x (hadamardPositionsEquiv k (Fin.cast hLength j)))) →
          P.locallyDecodable) } :=
  ⟨{ localDecoder := fun D => QueryBounded D q ∧
        ∀ (x : Fin k → ZMod 2) (i : Fin k) (w : Fin n → Γ),
          (hammingDist w (C x) : ℝ) ≤ δ * (n : ℝ) →
            ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i w (x i)
     locallyDecodable := ∃ D : OracleDecoder Γ k n, QueryBounded D q ∧
        ∀ (x : Fin k → ZMod 2) (i : Fin k) (w : Fin n → Γ),
          (hammingDist w (C x) : ℝ) ≤ δ * (n : ℝ) →
            ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i w (x i)
     smoothDecoder := fun D => QueryBounded D q ∧
        (∀ (i : Fin k) (w : Fin n → Γ) (j : Fin n),
          expectedReads D i w j ≤ ENNReal.ofReal (c / (n : ℝ))) ∧
        ∀ (x : Fin k → ZMod 2) (i : Fin k),
          ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i (C x) (x i) },
    fun _ => Iff.rfl, Iff.rfl, fun _ => Iff.rfl, fun eΓ hLength hq hε' hC => by
      subst hq hε' hC
      exact hadamard_exists_localDecoder k n hLength eΓ δ⟩

end Cslib.CodingTheory
