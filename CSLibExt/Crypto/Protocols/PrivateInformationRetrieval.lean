/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

/-!
# Private information retrieval schemes

A one-round scheme sends one query to each server holding a copy of the database.
Each server answers deterministically, and the user reconstructs from the answers and
its retained state. The state can retain the requested index and the coins, as in the source.
We use `Fin n → β` for the database (`β := Bool` for bits) and dependent alphabets for the
messages. A scheme with the same alphabets on every server uses constant families, without
changing any algorithm. The scheme data do not impose correctness or privacy.

Correctness quantifies over every database, index and coin value. The privacy predicates use
uniform coins on a nonempty finite type; they compare the joint query PMFs of each coalition
of at most `t` servers, by equality or by statistical distance. Ordinary privacy is the
case `t = 1`. For perfect privacy on a finite server type, it suffices to check coalitions
of size `min t |S|`.
Communication counts queries and answers in bits for fixed-length encodings of finite
alphabets, taking the empty sum as zero and also assigning width zero to an empty alphabet.

## References

* Benny Chor, Oded Goldreich, Eyal Kushilevitz and Madhu Sudan, *Private Information Retrieval*,
  Journal of the ACM 45(6), 1998, pp. 965–981, Definition 1 (§2.1) and the discussion of
  statistical privacy and coalitions (§2.2). The dependent alphabets and the fixed-length
  cardinality formula extend the common binary string alphabets of Definition 1.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Probability.PMF (uniformOfFintype StatisticallyClose statisticallyClose_zero_iff)
open scoped NNReal BigOperators

/-- **One-round private information retrieval scheme data.** For a database `Fin n → β`
(`β := Bool` for bits) replicated on the server type `S`, the query algorithm takes a requested
index and coins and returns a query in `Q s` for each server `s`, together with retained state.
Server `s` answers from the database and its own query, in `A s`. The reconstruction algorithm
uses the retained state and all replies to output an entry. Common query and answer alphabets
are represented by constant families `Q` and `A`. These data do not assert correctness or
privacy or require the types to be finite. Source: Chor, Goldreich, Kushilevitz and Sudan,
*Private Information Retrieval*, Definition 1 (§2.1), with arbitrary entry and dependent message
alphabets and retained state in place of the index and coins passed to reconstruction. -/
structure Scheme (n : ℕ) (S β Coins State : Type*) (Q A : S → Type*) where
  /-- **Query generation.** The requested index and coins determine all queries and the state
  retained for reconstruction. -/
  query : Fin n → Coins → (∀ s, Q s) × State
  /-- **Server answer.** Each server uses the replicated database and its own query. -/
  answer (s : S) : (Fin n → β) → Q s → A s
  /-- **Reconstruction.** The client outputs one entry using the retained state and all answers. -/
  reconstruct : State → (∀ s, A s) → β

namespace Scheme

variable {n : ℕ} {S β Coins State : Type*} {Q A : S → Type*}
variable (P : Scheme n S β Coins State Q A)

/-- **Perfect correctness.** On every database `x`, index `i`, and choice of coins `r`,
reconstruction from the retained state and the replies to the generated queries returns `x i`.
The universal condition is vacuous when there is no database, index, or coin value.
Source: Chor, Goldreich, Kushilevitz and Sudan, Definition 1 (§2.1). -/
def PerfectlyCorrect : Prop :=
  ∀ x i r, P.reconstruct (P.query i r).2 (fun s => P.answer s x ((P.query i r).1 s)) = x i

/-- **Perfect correctness criterion.** Perfect correctness is equivalent to the pointwise
reconstruction equation for every database, index, and choice of coins. -/
theorem perfectlyCorrect_iff : P.PerfectlyCorrect ↔
    ∀ x i r, P.reconstruct (P.query i r).2 (fun s => P.answer s x ((P.query i r).1 s)) = x i :=
  Iff.rfl

variable [Fintype Coins] [Nonempty Coins]

/-- **Coalition query law.** For index `i`, push uniform coins on the nonempty finite coin type
forward to the queries restricted to `T`. The tuple does not contain the retained state or any
server's answer. For `T = ∅` it has only the empty tuple as a possible outcome. -/
noncomputable def queryLaw (T : Finset S) (i : Fin n) : PMF ((s : T) → Q s) :=
  (uniformOfFintype Coins).map fun r s => (P.query i r).1 s

/-- **Coalition query law as a pushforward.** The mapped function evaluates the query generator
at index `i` and projects to the coordinates belonging to `T`. The source law is uniform on
finite nonempty `Coins`. -/
theorem queryLaw_eq_map (T : Finset S) (i : Fin n) :
    P.queryLaw T i = (uniformOfFintype Coins).map (fun r (s : T) => (P.query i r).1 s) := rfl

/-- **Marginal query law.** With finite nonempty uniform coins, restricting a larger coalition's
query tuple along `T ⊆ U` gives the query law on `T` at the same index. -/
theorem queryLaw_map_restrict {T U : Finset S} (h : T ⊆ U) (i : Fin n) :
    (P.queryLaw U i).map (fun q (s : T) => q ⟨s, h s.property⟩) = P.queryLaw T i := by
  rw [queryLaw_eq_map, queryLaw_eq_map, PMF.map_comp]
  rfl

/-- **Perfect coalition privacy.** With uniform coins on a nonempty finite type, for every
coalition `T` of at most `t` servers and every two requested indices, the joint query PMFs
on `T` are equal. The condition includes the empty coalition; when there are no indices it is
vacuous. Source: Chor, Goldreich, Kushilevitz and Sudan, §2.2 (Coalitions), extended to
arbitrary `t`. -/
def TPrivate (t : ℕ) : Prop :=
  ∀ T : Finset S, T.card ≤ t → ∀ i j, P.queryLaw T i = P.queryLaw T j

/-- **Coalition privacy criterion.** With finite nonempty uniform coins, `t`-privacy is
equivalent to equality of query PMFs for all coalitions of size at most `t` and all index pairs. -/
theorem tPrivate_iff (t : ℕ) : P.TPrivate t ↔
    ∀ T : Finset S, T.card ≤ t → ∀ i j, P.queryLaw T i = P.queryLaw T j := Iff.rfl

/-- **Privacy from the largest coalitions.** For finite servers and finite nonempty uniform
coins, `t`-privacy is equivalent to index independence of the joint query law on every coalition
with exactly `min t (Fintype.card S)` servers. In particular, for `t` at least the server count,
it suffices to check the full coalition. -/
theorem tPrivate_iff_card_eq_min [Fintype S] (t : ℕ) : P.TPrivate t ↔
    ∀ T : Finset S, T.card = min t (Fintype.card S) → ∀ i j, P.queryLaw T i = P.queryLaw T j := by
  rw [tPrivate_iff]
  refine ⟨fun h T hT => h T (hT.le.trans (min_le_left _ _)), ?_⟩
  intro h T hT i j
  obtain ⟨U, hTU, hU⟩ := Finset.exists_superset_card_eq
    (le_min hT (Finset.card_le_univ T)) (min_le_right t (Fintype.card S))
  rw [← P.queryLaw_map_restrict hTU i, ← P.queryLaw_map_restrict hTU j, h U hU i j]

/-- **Ordinary privacy is `1`-privacy.** With finite nonempty uniform coins, `1`-privacy is
equivalent to equality of each individual server's query PMFs for all pairs of indices.
Source: Chor, Goldreich, Kushilevitz and Sudan, Definition 1 (§2.1) and §2.2 (Coalitions). -/
theorem tPrivate_one_iff : P.TPrivate 1 ↔
    ∀ s i j, (uniformOfFintype Coins).map (fun r => (P.query i r).1 s) =
      (uniformOfFintype Coins).map (fun r => (P.query j r).1 s) := by
  classical
  rw [tPrivate_iff]
  have singleton_iff (s : S) (i j : Fin n) :
      P.queryLaw {s} i = P.queryLaw {s} j ↔
        (uniformOfFintype Coins).map (fun r => (P.query i r).1 s) =
          (uniformOfFintype Coins).map (fun r => (P.query j r).1 s) := by
    let : Unique ({s} : Finset S) :=
      ⟨⟨⟨s, Finset.mem_singleton_self s⟩⟩, fun a =>
        Subtype.ext (Finset.mem_singleton.mp a.property)⟩
    let e : ((a : ({s} : Finset S)) → Q a) ≃ Q s := Equiv.piUnique _
    have hmap (k : Fin n) : (P.queryLaw {s} k).map e =
        (uniformOfFintype Coins).map (fun r => (P.query k r).1 s) := by
      rw [queryLaw_eq_map, PMF.map_comp]
      rfl
    rw [← hmap i, ← hmap j]
    constructor
    · exact congrArg (PMF.map e)
    · intro h
      have he : (e.symm : Q s → _) ∘ e = id := funext e.symm_apply_apply
      simpa only [PMF.map_comp, he, PMF.map_id] using congrArg (PMF.map e.symm) h
  refine ⟨fun h s i j => (singleton_iff s i j).mp (h {s} (by simp) i j), ?_⟩
  intro h T hT i j
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [queryLaw_eq_map, queryLaw_eq_map]
    congr 1
    funext r s
    exact (Finset.notMem_empty s.val s.property).elim
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hT (Finset.card_pos.mpr hne))
    exact (singleton_iff s i j).mpr (h s i j)

section StatisticalPrivacy

variable [DecidableEq S] [∀ s, Fintype (Q s)]

/-- **Statistical coalition privacy.** With decidable equality on servers, finite query alphabets,
and finite nonempty uniform coins, for every coalition of at most `t` servers and every pair of
indices, the statistical (total variation) distance between the joint query PMFs is at most the
nonnegative real `δ`. If there are no indices the condition is vacuous.
Source: Chor, Goldreich, Kushilevitz and Sudan, §2.2 (Perfect Privacy and Coalitions). -/
def StatisticallyPrivate (t : ℕ) (δ : ℝ≥0) : Prop :=
  ∀ T : Finset S, T.card ≤ t → ∀ i j, StatisticallyClose (P.queryLaw T i) (P.queryLaw T j) δ

/-- **Statistical privacy criterion.** With decidable equality on servers, finite query alphabets,
and finite nonempty uniform coins, the statistical-privacy bound holds iff the two query laws are
statistically close at that bound for every coalition of size at most `t` and every pair of
indices. -/
theorem statisticallyPrivate_iff (t : ℕ) (δ : ℝ≥0) :
    P.StatisticallyPrivate t δ ↔
      ∀ T : Finset S, T.card ≤ t → ∀ i j, StatisticallyClose (P.queryLaw T i) (P.queryLaw T j) δ :=
  Iff.rfl

/-- **Zero statistical error is perfect coalition privacy.** With decidable equality on servers,
finite query alphabets and finite nonempty uniform coins, statistical privacy with bound zero is
equivalent to `t`-privacy for the same threshold `t`. -/
theorem statisticallyPrivate_zero_iff (t : ℕ) :
    P.StatisticallyPrivate t 0 ↔ P.TPrivate t := by
  simp only [statisticallyPrivate_iff, tPrivate_iff, statisticallyClose_zero_iff]

end StatisticalPrivacy

end Scheme

/-- **Fixed-length communication in bits.** Over a finite server type with finite query and answer
alphabets, sum the query and reply widths for all servers. An alphabet of cardinality `m`
contributes `Nat.clog 2 m`, the least width `b` such that `m ≤ 2^b`. This is the ceiling of the
binary logarithm for `m > 0`; both singleton and empty alphabets have width zero. With no servers
the sum is zero. -/
def communicationBits (S : Type*) [Fintype S] (Q A : S → Type*)
    [∀ s, Fintype (Q s)] [∀ s, Fintype (A s)] : ℕ :=
  ∑ s, (Nat.clog 2 (Fintype.card (Q s)) + Nat.clog 2 (Fintype.card (A s)))

/-- **Communication as a sum of widths.** For finite servers and finite alphabets, the total
fixed-length bit cost is the sum of the two ceiling-logarithm widths at each server. -/
theorem communicationBits_eq_sum (S : Type*) [Fintype S] (Q A : S → Type*)
    [∀ s, Fintype (Q s)] [∀ s, Fintype (A s)] :
    communicationBits S Q A =
      ∑ s, (Nat.clog 2 (Fintype.card (Q s)) + Nat.clog 2 (Fintype.card (A s))) := rfl

/-- **Common-alphabet communication.** For finitely many servers that all use the same finite query
alphabet `Q₀` and the same finite answer alphabet `A₀`, the indexed bit cost is the number of
servers times one server's query and answer widths. -/
theorem communicationBits_const (S Q₀ A₀ : Type*) [Fintype S] [Fintype Q₀] [Fintype A₀] :
    communicationBits S (fun _ => Q₀) (fun _ => A₀) =
      Fintype.card S * (Nat.clog 2 (Fintype.card Q₀) + Nat.clog 2 (Fintype.card A₀)) := by
  simp [communicationBits, Finset.sum_const]

end Cslib.Crypto.Protocols.PIR
