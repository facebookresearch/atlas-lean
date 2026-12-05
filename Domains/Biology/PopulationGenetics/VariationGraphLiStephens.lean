/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Li–Stephens recombination likelihood on variation graphs

Rosen, Eizenga and Paten extend the recombination part of the Li–Stephens copying model to a
reference cohort of haplotypes stored as paths in a variation graph, with recombination allowed
between any two consecutive base pairs. This module states their mosaic likelihood and proves its
decomposition into left-maximal match classes and the linear recurrence between consecutive
prefixes of a haplotype.

The model uses only the node sequences of paths and the number of base pairs of each oriented
node. Oriented nodes form a type `V` with label lengths `len : V → ℕ`; the reference cohort is a
finite family `H : ι → List V` of paths (a multiset of paths, with repetitions allowed); the
haplotype is a sequence of oriented nodes `h : ℕ → V`, and its prefix `h_b` consists of the nodes
`h 0, …, h b`. A position of the cohort is a pair `(p, k)` of a haplotype index and an index along
the path `H p` (`Pos`). A node of `len v` base pairs contributes one base pair entered from the
previous node and `len v - 1` further base pairs (a node with `len v = 0` counts as one base
pair). A recombination mosaic `x` of `h_b` (`IsMosaic`) assigns to each base pair of `h_b` a
cohort position on the same oriented node; copying continues from one base pair to the next when
the position is unchanged inside a node, or advances from `(p, k)` to `(p, k + 1)` at the first
base pair of a node (`Continues`); every other base pair is a recombination. With recombination
weight `π_r` and `π_c = 1 - (|H| - 1) π_r`, a mosaic has weight `π_r ^ R(x) * π_c ^ (|x| - R(x))`
(Eq. (1)) and the likelihood of `h_b` is the sum over its mosaics (Eq. (2)).

## Main results

* `likelihood_eq_mul_sum` (Eq. (3)): in a field with `π_c ≠ 0`,
  `P(h_b) = π_c ^ |h_b| * ∑ x, ρ ^ R(x)` with `ρ = π_r / π_c`; `length_baseSteps_add_one`:
  `|h_b|` is the number of base pairs of `h 0, …, h b` when these labels are nonempty.
* `mem_classSet_iff`: a position lies in the class `S^a_b` of left-maximal matches (Definition 2)
  exactly when it lies on `h b` and its maximal backward match with `h` starts at node `a`
  (`classOf`);
  `sum_card_classSet`: the classes partition the positions on `h b`; `card_classSet_eq_sub`,
  `card_classSet_zero` (Claim 2): `|S^a_b| = J^a_b - J^{a-1}_b` for `0 < a ≤ b`, and
  `|S^0_b| = J^0_b`.
* `prefixWeight_eq_classWeight` (Corollary 1 and Eq. (6)): for every commutative ring and every
  position `s ∈ S^a_b`, the weight `R_b(s) = ∑ ρ ^ R(x)` over the mosaics of `h_b` ending at `s`
  equals `classWeight ρ b a`, defined by the linear recurrence from the values of the previous
  node through the two shared sums `A` and `A + B` over the active classes;
  `prefixWeight_eq_of_mem_classSet` (Corollary 1) and `exists_recombinations_equiv` (Claim 1):
  two positions of one class have equal weights, and their mosaic sets are in a bijection that
  preserves the number of recombinations.
* `likelihood_eq_sum_classWeight` (Eq. (5)): in a field with `π_c ≠ 0`,
  `P(h_b) = π_c ^ |h_b| * ∑_{a ∈ A_b} |S^a_b| * classWeight ρ b a`.

The time bound of the source, the graph positional Burrows–Wheeler search that computes the
counts `J^a_b`, and the mutation model of Section 2.5 are not formalized. The recurrence holds
for every value of `ρ` in a commutative ring and every cohort; no hypothesis on how often a
haplotype visits a node is needed.

## References

* Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
  variation graphs", *Bioinformatics* 33 (2017) i118–i123, Section 2.2 (Eqs. (1)–(3)),
  Section 2.3 (Definitions 1–4, Claim 1, Corollary 1, Eqs. (4)–(8)) and Section 2.4
  (Definition 5, Claim 2). https://doi.org/10.1093/bioinformatics/btx236
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.VariationGraphLiStephens

open Finset MathlibExt.Probability.InhomogeneousPathSums

variable {V ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ## Cohort positions -/

section Cohort

variable (H : ι → List V)

/-- **Position bound of a reference cohort.** For a reference cohort given by paths `H p` of
oriented nodes, indexed by a finite type, the position bound is the largest length of a path
`H p`, and `0` for an empty index type.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (the reference cohort $H$ is a
multiset of paths $p \in S(G)$). -/
def posBound : ℕ := univ.sup fun p => (H p).length

/-- **Positions in a reference cohort.** A position is a pair `(p, k)` of a haplotype index `p`
and an index `k < posBound H`; it lies on the path `H p` when `k` is less than the length of
`H p`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 1 (subintervals
of the haplotypes $p \in H$). -/
abbrev Pos : Type _ := ι × Fin (posBound H)

/-- **Oriented node at a cohort position.** For a position `(p, k)`, the oriented node at `(p, k)`
is the `k`-th entry of the path `H p` (counting from `0`), and `none` when `k` is at least the
length of `H p`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (paths visit oriented nodes
of $G$). -/
def nodeAt (o : Pos H) : Option V := (H o.1)[(o.2 : ℕ)]?

/-- **Cohort positions on an oriented node.** For an oriented node `v`, the finite set of the
positions `o` with `nodeAt H o = some v`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the $w$ reference
subintervals that match a node). -/
def positionsOn (v : V) : Finset (Pos H) := univ.filter fun o => nodeAt H o = some v

/-- **Previous position on the same path.** For a position `(p, k)`, the previous position is
`(p, k - 1)`, with truncated subtraction (`(p, 0)` maps to `(p, 0)`).

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 2 (the node
before $a$ in a subinterval). -/
def prevPos (o : Pos H) : Pos H :=
  (o.1, ⟨(o.2 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) o.2.isLt⟩)

/-- **Copying continues.** At the first base pair of a node (`true`), copying continues from the
position `o` to the position `o'` when `o'` is the next position `(p, k + 1)` on the same path as
`o = (p, k)`; inside a node (`false`), when `o' = o`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (a mosaic is a concatenation
of subsequences of the haplotype sequences; a base pair either stays on its haplotype or
recombines). -/
def Continues : Bool → Pos H → Pos H → Prop
  | true, o, o' => o'.1 = o.1 ∧ (o'.2 : ℕ) = o.2 + 1
  | false, o, o' => o' = o

/-- **Decidability of copying continuation.** Whether copying continues from `o` to `o'` is
decided by the equality of haplotype indices and of position indices, or by the equality `o' = o`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (a base pair either stays on
its haplotype or recombines). -/
instance instDecidableContinues : ∀ (c : Bool) (o o' : Pos H), Decidable (Continues H c o o')
  | true, o, o' => inferInstanceAs (Decidable (o'.1 = o.1 ∧ (o'.2 : ℕ) = o.2 + 1))
  | false, o, o' => inferInstanceAs (Decidable (o' = o))

end Cohort

/-! ## Mosaics and their likelihood -/

section Mosaics

variable (H : ι → List V) (h : ℕ → V) (len : V → ℕ)

/-- **Base-pair steps of a haplotype prefix.** For a haplotype `h`, label lengths `len` and a
node index `b`, the steps of the prefix `h_b` are the base pairs of `h 0, …, h b` after the first
one, each recorded with its oriented node and whether it is the first base pair of its node:
`len (h 0) - 1` steps `(h 0, false)`, then for each `i = 1, …, b` the step `(h i, true)` followed
by `len (h i) - 1` steps `(h i, false)`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (recombination between each
pair of consecutive base pairs) and Section 2.3 (the prefix $h_b$ ending with node $b$). -/
def baseSteps : ℕ → List (V × Bool)
  | 0 => List.replicate (len (h 0) - 1) (h 0, false)
  | b + 1 => baseSteps b ++
      (h (b + 1), true) :: List.replicate (len (h (b + 1)) - 1) (h (b + 1), false)

/-- **Recombination mosaic of a haplotype prefix.** For a node index `b`, a map `x` from the base
pairs `0, …, n` of `h_b` (with `n` steps) to cohort positions is a mosaic of `h_b` when the first
base pair is copied from a position on `h 0` and, for every step `t`, base pair `t + 1` is copied
from a position on the oriented node of step `t`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (recombination mosaics and
the set $\chi(h)$ of mosaics following the node path of $h$). -/
def IsMosaic (b : ℕ) (x : Fin ((baseSteps h len b).length + 1) → Pos H) : Prop :=
  nodeAt H (x 0) = some (h 0) ∧
    ∀ t : Fin (baseSteps h len b).length, nodeAt H (x t.succ) = some (baseSteps h len b)[t].1

/-- **Decidability of being a mosaic.** Whether a map from the base pairs of `h_b` to cohort
positions is a mosaic is decided by the finitely many node conditions.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (the set $\chi(h)$ of
mosaics). -/
instance instDecidablePredIsMosaic (b : ℕ) : DecidablePred (IsMosaic H h len b) := fun x => by
  unfold IsMosaic
  infer_instance

/-- **Number of recombinations of a mosaic.** For a node index `b` and a map `x` from the base
pairs of `h_b` to cohort positions, the number of steps `t` at which copying does not continue
from the position of base pair `t` to that of base pair `t + 1`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eq. (1) ($R(x)$, the number of
recombinations in $x$). -/
def recombinations (b : ℕ) (x : Fin ((baseSteps h len b).length + 1) → Pos H) : ℕ :=
  (univ.filter fun t : Fin (baseSteps h len b).length =>
    ¬ Continues H (baseSteps h len b)[t].2 (x t.castSucc) (x t.succ)).card

/-- **Mosaics of a haplotype prefix.** For a node index `b`, the finite set $\chi(h_b)$ of the
mosaics of `h_b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 ($\chi(h)$, the mosaics
involving the same path through the graph as $h$). -/
def mosaics (b : ℕ) : Finset (Fin ((baseSteps h len b).length + 1) → Pos H) :=
  univ.filter (IsMosaic H h len b)

/-- **Mosaics of a prefix ending at a position.** For a node index `b` and a cohort position `o`,
the mosaics of `h_b` whose last base pair is copied from `o`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 3 (the mosaics
$\chi(h_b)_{s^*}$ whose rightmost segment comes from $s^*$; here $s^*$ is given by its last
position). -/
def endingAt (b : ℕ) (o : Pos H) : Finset (Fin ((baseSteps h len b).length + 1) → Pos H) :=
  (mosaics H h len b).filter fun x => x (Fin.last _) = o

/-- **Staying probability.** For a cohort of `n` haplotypes and a recombination probability
`π_r`, the probability of not recombining between two consecutive base pairs is
`π_c = 1 - (n - 1) π_r`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 ($\pi_c = 1 - (|H| - 1)\pi_r$).
-/
def stayProb {R : Type*} [CommRing R] (n : ℕ) (πr : R) : R := 1 - ((n : R) - 1) * πr

/-- **Probability of a mosaic.** For weights `π_r`, `π_c` and a mosaic `x` of `h_b` with `m` base
pairs and `R(x)` recombinations, the probability of `x` is `π_r ^ R(x) * π_c ^ (m - R(x))`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eq. (1). -/
def mosaicProb {R : Type*} [CommRing R] (πr πc : R) (b : ℕ)
    (x : Fin ((baseSteps h len b).length + 1) → Pos H) : R :=
  πr ^ recombinations H h len b x *
    πc ^ ((baseSteps h len b).length + 1 - recombinations H h len b x)

/-- **Recombination likelihood of a haplotype prefix.** For a recombination probability `π_r`
and a node index `b`, the likelihood of `h_b` is the sum of the probabilities of its mosaics,
with `π_c = stayProb |H| π_r` for the number `|H|` of haplotype indices:
`P(h_b | G, H) = ∑_{x ∈ χ(h_b)} π_r ^ R(x) * π_c ^ (|x| - R(x))`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eq. (2). -/
def likelihood {R : Type*} [CommRing R] (πr : R) (b : ℕ) : R :=
  ∑ x ∈ mosaics H h len b, mosaicProb H h len πr (stayProb (Fintype.card ι) πr) b x

/-- **Prefix weight ending at a position.** For a weight `ρ`, a node index `b` and a cohort
position `s`, the sum of `ρ ^ R(x)` over the mosaics `x` of `h_b` ending at `s`:
`R_b(s) = ∑_{x ∈ χ(h_b)_s} ρ ^ R(x)`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Corollary 1, Eq. (4). -/
def prefixWeight {R : Type*} [CommSemiring R] (ρ : R) (b : ℕ) (s : Pos H) : R :=
  ∑ x ∈ endingAt H h len b s, ρ ^ recombinations H h len b x

end Mosaics

/-! ## Left-maximal match classes -/

section Classes

variable (H : ι → List V) (h : ℕ → V)

/-- **Backward match with the haplotype.** For node indices `b`, `d` and a cohort position
`o = (p, k)`, the subinterval of `H p` ending at `k` matches `h` from node `b - d` to node `b`:
`d ≤ b`, `d ≤ k`, and the entry `k - i` of `H p` is `h (b - i)` for every `i ≤ d`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definitions 1 and 2 (a
subinterval of $h$ from $a$ to $b$ consistent with a subinterval of $p \in H$). -/
def MatchesBack (b d : ℕ) (o : Pos H) : Prop :=
  d ≤ b ∧ d ≤ (o.2 : ℕ) ∧ ∀ i ≤ d, (H o.1)[(o.2 : ℕ) - i]? = some (h (b - i))

/-- **Decidability of a backward match.** Whether the subinterval ending at a cohort position
matches `h` from node `b - d` to node `b` is decided by finitely many node comparisons.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 2. -/
instance instDecidablePredMatchesBack (b d : ℕ) : DecidablePred (MatchesBack H h b d) :=
  fun o => by
    unfold MatchesBack
    infer_instance

/-- **Left-maximal matching subintervals.** For node indices `a`, `b`, the finite set `S^a_b` of
the cohort positions `o` (the last positions of subintervals) such that `a ≤ b`, the subinterval
ending at `o` matches `h` from node `a` to node `b`, and it cannot be extended to the node
`a - 1`: not both `0 < a` and a match from `a - 1` to `b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 2. -/
def classSet (a b : ℕ) : Finset (Pos H) :=
  univ.filter fun o =>
    a ≤ b ∧ MatchesBack H h b (b - a) o ∧ ¬ (0 < a ∧ MatchesBack H h b (b - a + 1) o)

/-- **Number of matching subpaths.** For node indices `a`, `b`, the number `J^a_b` of cohort
positions `o` such that the subinterval ending at `o` matches `h` from node `a` to node `b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.4, Definition 5. -/
def matchCount (a b : ℕ) : ℕ := (univ.filter (MatchesBack H h b (b - a))).card

/-- **Active class indices.** For a node index `b`, the finite set `A_b` of the indices `a ≤ b`
with `S^a_b` nonempty.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 4. -/
def activeClasses (b : ℕ) : Finset ℕ := (range (b + 1)).filter fun a => (classSet H h a b).Nonempty

/-- **Start of the maximal backward match.** For a node index `b` and a cohort position `o`, the
index is `0` when `b = 0`; for `b + 1` it is the index for `b` of the previous position when
`o = (p, k)` has `0 < k` and the previous position lies on `h b`, and `b + 1` otherwise.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 2 (the
left-maximal start $a$ of a matching subinterval). -/
def classOf : ℕ → Pos H → ℕ
  | 0, _ => 0
  | b + 1, o =>
    if 0 < (o.2 : ℕ) ∧ nodeAt H (prevPos H o) = some (h b) then classOf b (prevPos H o) else b + 1

variable (len : V → ℕ)

/-- **Class weights by the prefix recurrence.** For a weight `ρ` in a commutative ring, let `w_b`
be the number of cohort positions on `h b` and `n_b = len (h b) - 1`. The class weights are
`R_0(a) = (1 - ρ + w_0 ρ) ^ n_0`, and for `b + 1`, with `w = w_{b+1}` and `n = n_{b+1}`,

$$R_{b+1}(a) = \rho\, (1 - \rho + w\rho)^n (A + B)
  + (1 - \rho) \left([a \ne b + 1]\, (1 - \rho)^n R_b(a) + c_n A\right),$$

where $A = \sum_{a' \in A_b} |S^{a'}_{b+1}|\, R_b(a')$,
$B = \sum_{a' \in A_b} (|S^{a'}_b| - |S^{a'}_{b+1}|)\, R_b(a')$ (in the ring), and $c_n$ is
`switchCoeff ρ w n`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eqs. (6)–(8) (the recurrence
for $R_b(\cdot)$ from $R_{b-1}(\cdot)$ with the shared sums $A$ and $A + B$ and the polynomials
$f_s$, $f_t$; here the term $(1 - \rho)\, c_n A$ enters for every class, the new class
$a = b + 1$ included). -/
def classWeight {R : Type*} [CommRing R] (ρ : R) : ℕ → ℕ → R
  | 0, _ => (1 - ρ + ((positionsOn H (h 0)).card : R) * ρ) ^ (len (h 0) - 1)
  | b + 1, a =>
    ρ * (1 - ρ + ((positionsOn H (h (b + 1))).card : R) * ρ) ^ (len (h (b + 1)) - 1) *
        ((∑ a' ∈ activeClasses H h b, ((classSet H h a' (b + 1)).card : R) * classWeight ρ b a') +
          ∑ a' ∈ activeClasses H h b,
            (((classSet H h a' b).card : R) - (classSet H h a' (b + 1)).card) *
              classWeight ρ b a') +
      (1 - ρ) * ((if a ≠ b + 1 then (1 - ρ) ^ (len (h (b + 1)) - 1) * classWeight ρ b a else 0) +
        switchCoeff ρ (positionsOn H (h (b + 1))).card (len (h (b + 1)) - 1) *
          ∑ a' ∈ activeClasses H h b, ((classSet H h a' (b + 1)).card : R) * classWeight ρ b a')

end Classes

/-! ## Proofs -/

section Proofs

variable (H : ι → List V) (h : ℕ → V) (len : V → ℕ)

private theorem iteOfPos {c : Prop} [Decidable c] {α : Sort*} {x y : α} (hc : c) :
    (if c then x else y) = x := by
  simp [hc]

private theorem iteOfNeg {c : Prop} [Decidable c] {α : Sort*} {x y : α} (hc : ¬ c) :
    (if c then x else y) = y := by
  simp [hc]

omit [DecidableEq ι] in
/-- **Membership in the positions on a node.** For an oriented node `v` and a cohort position `o`,
`o ∈ positionsOn H v` if and only if `nodeAt H o = some v`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the $w$ reference
subintervals that match a node). -/
theorem mem_positionsOn {v : V} {o : Pos H} : o ∈ positionsOn H v ↔ nodeAt H o = some v := by
  simp [positionsOn]

omit [DecidableEq ι] in
private theorem classOf_le : ∀ (b : ℕ) (o : Pos H), classOf H h b o ≤ b
  | 0, _ => le_rfl
  | b + 1, o => by
    unfold classOf
    split_ifs
    · exact (classOf_le b _).trans (Nat.le_succ b)
    · exact le_rfl

omit [DecidableEq V] [DecidableEq ι] in
private theorem matchesBack_zero_iff {b : ℕ} {o : Pos H} :
    MatchesBack H h b 0 o ↔ nodeAt H o = some (h b) := by
  simp [MatchesBack, nodeAt]

omit [DecidableEq V] [DecidableEq ι] in
private theorem matchesBack_mono {b d d' : ℕ} {o : Pos H} (hd : d' ≤ d)
    (hm : MatchesBack H h b d o) : MatchesBack H h b d' o :=
  ⟨hd.trans hm.1, hd.trans hm.2.1, fun i hi => hm.2.2 i (hi.trans hd)⟩

omit [DecidableEq V] [DecidableEq ι] in
private theorem matchesBack_succ_iff {b d : ℕ} {o : Pos H} :
    MatchesBack H h (b + 1) (d + 1) o ↔
      nodeAt H o = some (h (b + 1)) ∧ 0 < (o.2 : ℕ) ∧ MatchesBack H h b d (prevPos H o) := by
  simp only [MatchesBack, nodeAt, prevPos]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using h3 0 (Nat.zero_le _), by omega, by omega, by omega, fun i hi => ?_⟩
    have := h3 (i + 1) (by omega)
    rwa [show (o.2 : ℕ) - (i + 1) = (o.2 : ℕ) - 1 - i by omega,
      show b + 1 - (i + 1) = b - i by omega] at this
  · rintro ⟨h0, hk, h1, h2, h3⟩
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    rcases i with _ | i
    · simpa using h0
    · have := h3 i (by omega)
      rwa [show (o.2 : ℕ) - 1 - i = (o.2 : ℕ) - (i + 1) by omega,
        show b - i = b + 1 - (i + 1) by omega] at this

omit [DecidableEq ι] in
private theorem matchesBack_iff_classOf : ∀ (b : ℕ) (o : Pos H), nodeAt H o = some (h b) →
    ∀ d, MatchesBack H h b d o ↔ d ≤ b - classOf H h b o
  | 0, o, ho, d => by
    simp only [classOf, Nat.sub_zero, Nat.le_zero]
    constructor
    · exact fun hm => Nat.le_zero.1 hm.1
    · rintro rfl
      exact (matchesBack_zero_iff H h).2 ho
  | b + 1, o, ho, d => by
    have hle := classOf_le H h b (prevPos H o)
    unfold classOf
    split_ifs with hext
    · have ih := matchesBack_iff_classOf b (prevPos H o) hext.2
      rcases d with _ | d
      · simp [(matchesBack_zero_iff H h).2 ho]
      · rw [matchesBack_succ_iff, ih d]
        constructor
        · rintro ⟨-, -, hd⟩
          omega
        · intro hd
          exact ⟨ho, hext.1, by omega⟩
    · rcases d with _ | d
      · simp [(matchesBack_zero_iff H h).2 ho]
      · simp only [Nat.sub_self, Nat.le_zero, Nat.add_one_ne_zero, iff_false]
        rw [matchesBack_succ_iff]
        rintro ⟨-, hk, hm⟩
        exact hext ⟨hk, (matchesBack_zero_iff H h).1 (matchesBack_mono H h (Nat.zero_le _) hm)⟩

omit [DecidableEq ι] in
/-- **Class membership by the maximal backward match.** For node indices `a`, `b` and a cohort
position `o`, `o ∈ S^a_b` if and only if `o` lies on `h b` and `classOf H h b o = a`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Definition 2. -/
theorem mem_classSet_iff {a b : ℕ} {o : Pos H} :
    o ∈ classSet H h a b ↔ nodeAt H o = some (h b) ∧ classOf H h b o = a := by
  simp only [classSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hab, hm, hn⟩
    have ho := (matchesBack_zero_iff H h).1 (matchesBack_mono H h (Nat.zero_le _) hm)
    have key := matchesBack_iff_classOf H h b o ho
    have hc := classOf_le H h b o
    refine ⟨ho, ?_⟩
    have h1 := (key _).1 hm
    by_cases ha : 0 < a
    · have h2 : ¬ b - a + 1 ≤ b - classOf H h b o := fun h2 => hn ⟨ha, (key _).2 h2⟩
      omega
    · omega
  · rintro ⟨ho, rfl⟩
    have key := matchesBack_iff_classOf H h b o ho
    refine ⟨classOf_le H h b o, (key _).2 le_rfl, fun ⟨_, h2⟩ => ?_⟩
    have := (key _).1 h2
    omega

omit [DecidableEq ι] in
/-- **The classes partition the positions on a node.** For a node index `b`, the sizes of the
classes `S^a_b`, `a ≤ b`, add up to the number `w_b` of cohort positions on `h b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6)
($w = \sum_a |S^a_b|$). -/
theorem sum_card_classSet (b : ℕ) :
    ∑ a ∈ range (b + 1), (classSet H h a b).card = (positionsOn H (h b)).card := by
  rw [card_eq_sum_card_fiberwise (f := classOf H h b) (t := range (b + 1))
    fun o _ => mem_range.2 (Nat.lt_succ_of_le (classOf_le H h b o))]
  refine sum_congr rfl fun a _ => congrArg card ?_
  ext o
  simp [mem_classSet_iff, mem_positionsOn]

omit [DecidableEq ι] in
/-- **Class sizes from match counts.** For node indices `a`, `b` with `0 < a ≤ b`,
`|S^a_b| = J^a_b - J^{a-1}_b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.4, Claim 2. -/
theorem card_classSet_eq_sub {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (classSet H h a b).card = matchCount H h a b - matchCount H h (a - 1) b := by
  have e1 : classSet H h a b =
      (univ.filter (MatchesBack H h b (b - a))).filter
        fun o => ¬ MatchesBack H h b (b - (a - 1)) o := by
    ext o
    simp only [classSet, mem_filter, mem_univ, true_and, show b - (a - 1) = b - a + 1 by omega]
    tauto
  have e2 : (univ.filter (MatchesBack H h b (b - a))).filter
      (fun o => MatchesBack H h b (b - (a - 1)) o) =
        univ.filter (MatchesBack H h b (b - (a - 1))) := by
    ext o
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact matchesBack_mono H h (by omega)
  have := card_filter_add_card_filter_not (s := univ.filter (MatchesBack H h b (b - a)))
    (fun o => MatchesBack H h b (b - (a - 1)) o)
  rw [e2] at this
  rw [e1, matchCount, matchCount]
  omega

omit [DecidableEq ι] in
/-- **The first class size is a match count.** For a node index `b`, `|S^0_b| = J^0_b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.4, Claim 2 (with $J^{-1}_b = 0$).
-/
theorem card_classSet_zero (b : ℕ) : (classSet H h 0 b).card = matchCount H h 0 b := by
  congr 1
  ext o
  simp [classSet]

/-! ### Mosaic sums as forward vectors -/

private def initVec {R : Type*} [CommRing R] (o : Pos H) : R :=
  if nodeAt H o = some (h 0) then 1 else 0

private def stepKernel {R : Type*} [CommRing R] (ρ : R) (st : V × Bool) (o o' : Pos H) : R :=
  if nodeAt H o' = some st.1 then (if Continues H st.2 o o' then 1 else ρ) else 0

private def kern {R : Type*} [CommRing R] (ρ : R) (b t : ℕ) : Pos H → Pos H → R :=
  stepKernel H ρ (((baseSteps h len b)[t]?).getD (h 0, false))

private theorem pathWeight_kern {R : Type*} [CommRing R] (ρ : R) (b : ℕ)
    (x : Fin ((baseSteps h len b).length + 1) → Pos H) :
    pathWeight (initVec H h) (kern H h len ρ b) _ x =
      if IsMosaic H h len b x then ρ ^ recombinations H h len b x else 0 := by
  have hk : ∀ t : Fin (baseSteps h len b).length,
      kern H h len ρ b t (x t.castSucc) (x t.succ) =
        if nodeAt H (x t.succ) = some (baseSteps h len b)[t].1 then
          (if Continues H (baseSteps h len b)[t].2 (x t.castSucc) (x t.succ) then 1 else ρ)
        else 0 := by
    intro t
    simp [kern, stepKernel]
  simp only [pathWeight, hk, prod_ite_zero, mem_univ, forall_const, prod_ite, prod_const_one,
    prod_const, one_mul, initVec, IsMosaic, recombinations]
  split_ifs <;> simp_all

private theorem prefixWeight_eq_forwardVec {R : Type*} [CommRing R] (ρ : R) (b : ℕ) (o : Pos H) :
    prefixWeight H h len ρ b o =
      forwardVec (initVec H h) (kern H h len ρ b) (baseSteps h len b).length o := by
  have := sum_pathWeight_mul (initVec H h) (kern H h len ρ b) (baseSteps h len b).length
    (fun s => if s = o then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  rw [← this, prefixWeight, endingAt, mosaics, filter_filter, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [pathWeight_kern]
  split_ifs <;> simp_all

private theorem stepKernel_false {R : Type*} [CommRing R] (ρ : R) (v : V) :
    stepKernel H ρ (v, false) = switchKernel (positionsOn H v) ρ := by
  funext o o'
  simp only [stepKernel, switchKernel, mem_positionsOn, Continues]
  split_ifs <;> simp_all [eq_comm]

omit [DecidableEq V] in
private theorem sum_ite_continues {R : Type*} [CommRing R] (f : Pos H → R) (o : Pos H) :
    ∑ o', (if Continues H true o' o then f o' else 0) =
      if 0 < (o.2 : ℕ) then f (prevPos H o) else 0 := by
  have e : ∀ o', Continues H true o' o ↔ 0 < (o.2 : ℕ) ∧ o' = prevPos H o := by
    intro o'
    simp only [Continues, prevPos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, Prod.ext h1.symm (Fin.ext ?_)⟩
      simp only
      omega
    · rintro ⟨h1, rfl⟩
      simp only [true_and]
      omega
  simp only [e]
  split_ifs with hk
  · simp [hk]
  · simp [hk]

/-- One step into a new node: the boundary weights. -/
private def boundaryVec {R : Type*} [CommRing R] (ρ : R) (b : ℕ) (o : Pos H) : R :=
  ∑ o', prefixWeight H h len ρ b o' * stepKernel H ρ (h (b + 1), true) o' o

private theorem prefixWeight_zero_eq {R : Type*} [CommRing R] (ρ : R) (o : Pos H) :
    prefixWeight H h len ρ 0 o = if nodeAt H o = some (h 0) then
      (1 - ρ + ((positionsOn H (h 0)).card : R) * ρ) ^ (len (h 0) - 1) else 0 := by
  rw [prefixWeight_eq_forwardVec]
  have hlen : (baseSteps h len 0).length = len (h 0) - 1 := by simp [baseSteps]
  rw [forwardVec_congr (initVec H h) (K' := fun _ => switchKernel (positionsOn H (h 0)) ρ)
    fun t ht => by
      simp only [kern, baseSteps]
      rw [List.getElem?_replicate, iteOfPos (by simpa [baseSteps] using ht)]
      exact stepKernel_false H ρ (h 0), hlen]
  rw [forwardVec_switchKernel _ _ _ (fun s hs => by
    simp only [initVec, iteOfNeg (mt (mem_positionsOn H).2 hs)])]
  have hs : ∑ s', initVec (R := R) H h s' = ((positionsOn H (h 0)).card : R) := by
    simp [initVec, sum_boole, positionsOn]
  by_cases ho : nodeAt H o = some (h 0)
  · rw [iteOfPos ((mem_positionsOn H).2 ho), iteOfPos ho, hs,
      ← pow_add_mul_switchCoeff ρ (positionsOn H (h 0)).card]
    simp [initVec, ho]
    ring
  · rw [iteOfNeg (mt (mem_positionsOn H).1 ho), iteOfNeg ho]

private theorem prefixWeight_succ_eq {R : Type*} [CommRing R] (ρ : R) (b : ℕ) (o : Pos H) :
    prefixWeight H h len ρ (b + 1) o = if nodeAt H o = some (h (b + 1)) then
      (1 - ρ) ^ (len (h (b + 1)) - 1) * boundaryVec H h len ρ b o +
        switchCoeff ρ (positionsOn H (h (b + 1))).card (len (h (b + 1)) - 1) *
          ∑ o', boundaryVec H h len ρ b o' else 0 := by
  rw [prefixWeight_eq_forwardVec]
  set L := (baseSteps h len b).length
  set n := len (h (b + 1)) - 1
  have hlen : (baseSteps h len (b + 1)).length = L + (1 + n) := by
    simp [baseSteps, L, n]
    omega
  rw [hlen, forwardVec_add, forwardVec_add]
  have h1 : forwardVec (initVec H h) (kern H h len ρ (b + 1)) L =
      forwardVec (initVec H h) (kern H h len ρ b) L := by
    refine forwardVec_congr _ fun t ht => ?_
    simp only [kern, baseSteps, List.getElem?_append_left ht]
  have h2 : forwardVec (forwardVec (initVec H h) (kern H h len ρ b) L)
      (fun t => kern H h len ρ (b + 1) (L + t)) 1 = boundaryVec H h len ρ b := by
    funext s
    simp only [forwardVec, boundaryVec, prefixWeight_eq_forwardVec, kern, baseSteps]
    rw [List.getElem?_append_right (by omega)]
    simp [L]
  have h3 : forwardVec (boundaryVec H h len ρ b)
      (fun t => kern H h len ρ (b + 1) (L + (1 + t))) n =
        forwardVec (boundaryVec H h len ρ b)
          (fun _ => switchKernel (positionsOn H (h (b + 1))) ρ) n := by
    refine forwardVec_congr _ fun t ht => ?_
    simp only [kern, baseSteps]
    rw [List.getElem?_append_right (by omega),
      show L + (1 + t) - (baseSteps h len b).length = t + 1 by simp [L]; omega,
      List.getElem?_cons_succ, List.getElem?_replicate, iteOfPos ht]
    exact stepKernel_false H ρ (h (b + 1))
  have hsupp : ∀ s ∉ positionsOn H (h (b + 1)), boundaryVec H h len ρ b s = 0 := fun s hs => by
    simp only [boundaryVec, stepKernel, iteOfNeg (mt (mem_positionsOn H).2 hs), mul_zero,
      sum_const_zero]
  rw [h1, h2, h3, forwardVec_switchKernel _ _ _ hsupp]
  by_cases ho : nodeAt H o = some (h (b + 1))
  · rw [iteOfPos ((mem_positionsOn H).2 ho), iteOfPos ho]
  · rw [iteOfNeg (mt (mem_positionsOn H).1 ho), iteOfNeg ho]

private theorem prefixWeight_eq_zero {R : Type*} [CommRing R] (ρ : R) (b : ℕ) {o : Pos H}
    (ho : nodeAt H o ≠ some (h b)) : prefixWeight H h len ρ b o = 0 := by
  cases b with
  | zero => rw [prefixWeight_zero_eq, iteOfNeg ho]
  | succ b => rw [prefixWeight_succ_eq, iteOfNeg ho]

private theorem boundaryVec_eq {R : Type*} [CommRing R] (ρ : R) (b : ℕ) {o : Pos H}
    (ho : nodeAt H o = some (h (b + 1))) :
    boundaryVec H h len ρ b o = ρ * ∑ o', prefixWeight H h len ρ b o' +
      (1 - ρ) * (if 0 < (o.2 : ℕ) then prefixWeight H h len ρ b (prevPos H o) else 0) := by
  have e : ∀ o', prefixWeight H h len ρ b o' * stepKernel H ρ (h (b + 1), true) o' o =
      ρ * prefixWeight H h len ρ b o' +
        (1 - ρ) * (if Continues H true o' o then prefixWeight H h len ρ b o' else 0) := by
    intro o'
    simp only [stepKernel, ho, ite_true]
    split_ifs <;> ring
  simp only [boundaryVec, e, sum_add_distrib, ← mul_sum, sum_ite_continues]

/-- The total weight of a prefix, given the class weights of its last node. -/
private theorem sum_prefixWeight_of {R : Type*} [CommRing R] (ρ : R) (b : ℕ)
    (hIH : ∀ a o, o ∈ classSet H h a b → prefixWeight H h len ρ b o = classWeight H h len ρ b a) :
    ∑ o, prefixWeight H h len ρ b o =
      ∑ a ∈ activeClasses H h b, ((classSet H h a b).card : R) * classWeight H h len ρ b a := by
  rw [← sum_subset (subset_univ (positionsOn H (h b))) fun o _ ho =>
    prefixWeight_eq_zero H h len ρ b (mt (mem_positionsOn H).2 ho)]
  rw [← sum_fiberwise_of_maps_to (g := classOf H h b) (t := range (b + 1))
    fun o _ => mem_range.2 (Nat.lt_succ_of_le (classOf_le H h b o))]
  rw [activeClasses, sum_filter_of_ne fun a _ hne => ?_]
  · refine sum_congr rfl fun a _ => ?_
    have e : (positionsOn H (h b)).filter (fun o => classOf H h b o = a) = classSet H h a b := by
      ext o
      simp [mem_classSet_iff, mem_positionsOn]
    rw [e, sum_congr rfl fun o ho => hIH a o ho, sum_const, nsmul_eq_mul]
  · rw [Finset.nonempty_iff_ne_empty]
    rintro he
    simp [he] at hne

omit [DecidableEq ι] in
private theorem classSet_nonempty_of_succ {a b : ℕ} (hab : a ≤ b)
    (hne : (classSet H h a (b + 1)).Nonempty) : (classSet H h a b).Nonempty := by
  obtain ⟨o, ho⟩ := hne
  rw [mem_classSet_iff] at ho
  obtain ⟨hnode, hcls⟩ := ho
  unfold classOf at hcls
  split_ifs at hcls with hext
  · exact ⟨prevPos H o, (mem_classSet_iff H h).2 ⟨hext.2, hcls⟩⟩
  · omega

/-- **Prefix weights are class weights.** For a weight `ρ` in a commutative ring, node indices
`a`, `b` and a cohort position `s ∈ S^a_b`, `R_b(s) = classWeight H h len ρ b a`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Corollary 1 and Eqs. (6)–(8).
-/
theorem prefixWeight_eq_classWeight {R : Type*} [CommRing R] (ρ : R) :
    ∀ (b a : ℕ) (s : Pos H), s ∈ classSet H h a b →
      prefixWeight H h len ρ b s = classWeight H h len ρ b a
  | 0, a, s, hs => by
    rw [mem_classSet_iff] at hs
    rw [prefixWeight_zero_eq, iteOfPos hs.1, classWeight]
  | b + 1, a, s, hs => by
    have ih := prefixWeight_eq_classWeight ρ b
    rw [mem_classSet_iff] at hs
    obtain ⟨hnode, hcls⟩ := hs
    set w := (positionsOn H (h (b + 1))).card
    set n := len (h (b + 1)) - 1
    set T := ∑ o, prefixWeight H h len ρ b o with hTdef
    set A := ∑ a' ∈ activeClasses H h b,
      ((classSet H h a' (b + 1)).card : R) * classWeight H h len ρ b a' with hAdef
    set B := ∑ a' ∈ activeClasses H h b,
      (((classSet H h a' b).card : R) - (classSet H h a' (b + 1)).card) *
        classWeight H h len ρ b a' with hBdef
    have hT : T = A + B := by
      rw [hTdef, hAdef, hBdef, sum_prefixWeight_of H h len ρ b fun a o ho => ih a o ho,
        ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    -- the continuation term at a position on `h (b + 1)`
    have hcont : ∀ o, nodeAt H o = some (h (b + 1)) →
        (if 0 < (o.2 : ℕ) then prefixWeight H h len ρ b (prevPos H o) else 0) =
          if classOf H h (b + 1) o ≠ b + 1 then classWeight H h len ρ b (classOf H h (b + 1) o)
          else 0 := by
      intro o _
      by_cases hext : 0 < (o.2 : ℕ) ∧ nodeAt H (prevPos H o) = some (h b)
      · have hc : classOf H h (b + 1) o = classOf H h b (prevPos H o) := by
          rw [classOf, iteOfPos hext]
        rw [iteOfPos hext.1, hc, iteOfPos (by have := classOf_le H h b (prevPos H o); omega)]
        exact ih _ _ ((mem_classSet_iff H h).2 ⟨hext.2, rfl⟩)
      · have hc : classOf H h (b + 1) o = b + 1 := by rw [classOf, iteOfNeg hext]
        rw [hc, iteOfNeg (show ¬ (b + 1 ≠ b + 1) from fun hb => hb rfl)]
        split_ifs with hk
        · exact prefixWeight_eq_zero H h len ρ b fun hp => hext ⟨hk, hp⟩
        · rfl
    have hA : ∑ o ∈ positionsOn H (h (b + 1)),
        (if 0 < (o.2 : ℕ) then prefixWeight H h len ρ b (prevPos H o) else 0) = A := by
      rw [sum_congr rfl fun o ho => hcont o ((mem_positionsOn H).1 ho)]
      rw [← sum_fiberwise_of_maps_to (g := classOf H h (b + 1)) (t := range (b + 2))
        fun o _ => mem_range.2 (Nat.lt_succ_of_le (classOf_le H h (b + 1) o))]
      have e : ∀ a', (positionsOn H (h (b + 1))).filter (fun o => classOf H h (b + 1) o = a') =
          classSet H h a' (b + 1) := by
        intro a'
        ext o
        simp [mem_classSet_iff, mem_positionsOn]
      simp only [e]
      rw [sum_range_succ]
      have hlast : ∑ o ∈ classSet H h (b + 1) (b + 1),
          (if classOf H h (b + 1) o ≠ b + 1 then classWeight H h len ρ b (classOf H h (b + 1) o)
            else 0) = 0 := by
        refine sum_eq_zero fun o ho => ?_
        rw [((mem_classSet_iff H h).1 ho).2, iteOfNeg (by simp)]
      rw [hlast, add_zero]
      have hmid : ∀ a' ∈ range (b + 1), ∑ o ∈ classSet H h a' (b + 1),
          (if classOf H h (b + 1) o ≠ b + 1 then classWeight H h len ρ b (classOf H h (b + 1) o)
            else 0) = ((classSet H h a' (b + 1)).card : R) * classWeight H h len ρ b a' := by
        intro a' ha'
        have ha'b : a' ≠ b + 1 := by simp at ha'; omega
        rw [sum_congr rfl fun o ho => by rw [((mem_classSet_iff H h).1 ho).2, iteOfPos ha'b],
          sum_const, nsmul_eq_mul]
      rw [sum_congr rfl hmid]
      rw [hAdef, activeClasses]
      rw [sum_filter_of_ne fun a' ha' hne => ?_]
      refine classSet_nonempty_of_succ H h (Nat.lt_succ_iff.1 (mem_range.1 ha')) ?_
      rw [Finset.nonempty_iff_ne_empty]
      rintro he
      simp [he] at hne
    have hsumB : ∑ o', boundaryVec H h len ρ b o' = w * ρ * T + (1 - ρ) * A := by
      rw [← sum_subset (subset_univ (positionsOn H (h (b + 1)))) fun o _ ho => by
        simp only [boundaryVec, stepKernel, iteOfNeg (mt (mem_positionsOn H).2 ho), mul_zero,
          sum_const_zero]]
      rw [sum_congr rfl fun o ho => boundaryVec_eq H h len ρ b ((mem_positionsOn H).1 ho),
        sum_add_distrib, ← mul_sum, ← mul_sum, hA, sum_const, nsmul_eq_mul]
      ring
    rw [prefixWeight_succ_eq, iteOfPos hnode, boundaryVec_eq H h len ρ b hnode, hsumB,
      hcont s hnode, hcls, classWeight]
    have hq := pow_add_mul_switchCoeff ρ w n
    change _ = ρ * (1 - ρ + (w : R) * ρ) ^ n * (A + B) +
      (1 - ρ) * ((if a ≠ b + 1 then (1 - ρ) ^ n * classWeight H h len ρ b a else 0) +
        switchCoeff ρ w n * A)
    rw [← hT]
    split_ifs
    · linear_combination ρ * T * hq
    · linear_combination ρ * T * hq

/-- **Prefix weights are constant on classes.** For a weight `ρ` in a commutative ring, node
indices `a`, `b` and cohort positions `s₁, s₂ ∈ S^a_b`, `R_b(s₁) = R_b(s₂)`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Corollary 1. -/
theorem prefixWeight_eq_of_mem_classSet {R : Type*} [CommRing R] (ρ : R) {a b : ℕ}
    {s₁ s₂ : Pos H} (h₁ : s₁ ∈ classSet H h a b) (h₂ : s₂ ∈ classSet H h a b) :
    prefixWeight H h len ρ b s₁ = prefixWeight H h len ρ b s₂ := by
  rw [prefixWeight_eq_classWeight H h len ρ b a s₁ h₁,
    prefixWeight_eq_classWeight H h len ρ b a s₂ h₂]

private theorem exists_equiv_of_card_fiber {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ)
    (g : β → ℕ) (hc : ∀ r, Fintype.card {a // f a = r} = Fintype.card {b // g b = r}) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a :=
  ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun r => Fintype.equivOfCardEq (hc r)).trans
      (Equiv.sigmaFiberEquiv g)),
    fun a => (Fintype.equivOfCardEq (hc (f a)) ⟨a, rfl⟩).2⟩

private theorem card_fiber {α : Type*} (s : Finset α) (f : α → ℕ) (r : ℕ) :
    Fintype.card {x : s // f x.1 = r} = (s.filter fun x => f x = r).card := by
  rw [← Fintype.card_coe (s.filter fun x => f x = r)]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, mem_filter.2 ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_filter.1 y.2).1⟩, (mem_filter.1 y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Recombination-preserving bijection within a class.** For node indices `a`, `b` and cohort
positions `s₁, s₂ ∈ S^a_b`, there is a bijection between the mosaics of `h_b` ending at `s₁` and
those ending at `s₂` that preserves the number of recombinations.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Claim 1. -/
theorem exists_recombinations_equiv {a b : ℕ} {s₁ s₂ : Pos H} (h₁ : s₁ ∈ classSet H h a b)
    (h₂ : s₂ ∈ classSet H h a b) :
    ∃ e : endingAt H h len b s₁ ≃ endingAt H h len b s₂,
      ∀ x, recombinations H h len b (e x).1 = recombinations H h len b x.1 := by
  refine exists_equiv_of_card_fiber (fun x : endingAt H h len b s₁ => recombinations H h len b x.1)
    (fun x : endingAt H h len b s₂ => recombinations H h len b x.1) fun r => ?_
  rw [card_fiber, card_fiber]
  have hp := congrArg (Polynomial.lcoeff ℤ r)
    (prefixWeight_eq_of_mem_classSet H h len (Polynomial.X : Polynomial ℤ) h₁ h₂)
  simp only [prefixWeight, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
    sum_boole] at hp
  have e : ∀ s : Pos H, ((endingAt H h len b s).filter fun x => r = recombinations H h len b x) =
      (endingAt H h len b s).filter fun x => recombinations H h len b x = r := fun s =>
    filter_congr fun _ _ => eq_comm
  rw [e, e] at hp
  exact_mod_cast hp

/-- **The mosaic likelihood as a weighted count.** For a recombination probability `π_r` in a
field with `π_c = stayProb |H| π_r ≠ 0` and a node index `b`,
`P(h_b | G, H) = π_c ^ |h_b| * ∑_{x ∈ χ(h_b)} (π_r / π_c) ^ R(x)`, where `|h_b|` is the number of
base pairs of a mosaic of `h_b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eqs. (2)–(3). -/
theorem likelihood_eq_mul_sum {F : Type*} [Field F] (πr : F) (b : ℕ)
    (hc : stayProb (Fintype.card ι) πr ≠ 0) :
    likelihood H h len πr b = stayProb (Fintype.card ι) πr ^ ((baseSteps h len b).length + 1) *
      ∑ x ∈ mosaics H h len b,
        (πr / stayProb (Fintype.card ι) πr) ^ recombinations H h len b x := by
  rw [likelihood, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hR : recombinations H h len b x ≤ (baseSteps h len b).length + 1 := by
    have := card_filter_le (univ : Finset (Fin (baseSteps h len b).length))
      fun t => ¬ Continues H (baseSteps h len b)[t].2 (x t.castSucc) (x t.succ)
    simp only [card_univ, Fintype.card_fin] at this
    exact (this.trans (Nat.le_succ _))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hR
  rw [mosaicProb, hk, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

/-- **The likelihood from the class weights.** For a recombination probability `π_r` in a field
with `π_c = stayProb |H| π_r ≠ 0` and a node index `b`, with `ρ = π_r / π_c`,
`P(h_b | G, H) = π_c ^ |h_b| * ∑_{a ∈ A_b} |S^a_b| * classWeight H h len ρ b a`, where `|h_b|` is
the number of base pairs of a mosaic of `h_b`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (5). -/
theorem likelihood_eq_sum_classWeight {F : Type*} [Field F] (πr : F) (b : ℕ)
    (hc : stayProb (Fintype.card ι) πr ≠ 0) :
    likelihood H h len πr b = stayProb (Fintype.card ι) πr ^ ((baseSteps h len b).length + 1) *
      ∑ a ∈ activeClasses H h b, ((classSet H h a b).card : F) *
        classWeight H h len (πr / stayProb (Fintype.card ι) πr) b a := by
  rw [likelihood_eq_mul_sum H h len πr b hc, ← sum_prefixWeight_of H h len _ b
    fun a o ho => prefixWeight_eq_classWeight H h len _ b a o ho]
  congr 1
  simp only [prefixWeight, endingAt]
  exact (sum_fiberwise (mosaics H h len b) (fun x => x (Fin.last _)) _).symm

omit [DecidableEq V] in
/-- **Number of base pairs of a prefix.** For a node index `b` such that `0 < len (h i)` for every
`i ≤ b`, a mosaic of `h_b` has `∑_{i ≤ b} len (h i)` base pairs.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 ($|x|$, the length of $x$ in
base pairs). -/
theorem length_baseSteps_add_one (b : ℕ) (hpos : ∀ i ≤ b, 0 < len (h i)) :
    (baseSteps h len b).length + 1 = ∑ i ∈ range (b + 1), len (h i) := by
  induction b with
  | zero =>
    have := hpos 0 le_rfl
    simp [baseSteps]
    omega
  | succ b ih =>
    have h1 := ih fun i hi => hpos i (hi.trans (Nat.le_succ b))
    have h2 := hpos (b + 1) le_rfl
    rw [sum_range_succ, ← h1]
    simp [baseSteps]
    omega

end Proofs

end Domains.Biology.PopulationGenetics.VariationGraphLiStephens
