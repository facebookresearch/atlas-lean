/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatchingTest
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Simultaneous certificates for all edges of perfect assignments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §2.1.1, Algorithm 2.7, pp. 15–16. Vadhan bounds polynomial identity
testing error and uses an Edmonds determinant to decide if a bipartite graph has a perfect
matching. The all-edge certificate, deletion equivalence and simultaneous error estimate are
proved here.
-/

@[expose] public section
open Finset MvPolynomial Cslib.Algorithms.Lean.Matrix

namespace MatchingCofactorSupport

variable {n : ℕ} {F : Type*} [Field F]
local notation "Side" => Fin (n + 1)
local notation "Edge" => Side × Side
local notation "Coord" => Fin ((n + 1) * (n + 1))

/-- **Allowed edge.** A mask `G` on two parts of size `n+1` permits edge `(i,j)` in a perfect
assignment if some permutation of columns onto rows sends `j` to `i` and uses present edges
at every column. Being present in `G` alone is not sufficient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Definition 2.5 and Algorithm 2.7, pp. 15–16, identifies perfect matchings with supported
permutations. The fixed-edge requirement is imposed here. -/
def Allowed (G : Side → Side → Prop) (e : Edge) : Prop :=
  ∃ σ : Equiv.Perm Side, σ e.2 = e.1 ∧ ∀ j, G (σ j) j

/-- **Masked deletion criterion.** Delete the proposed row and column from a square bipartite
mask; the remaining `n` columns and `n` rows are indexed in order, skipping those deleted.
A perfect assignment through the proposed edge exists exactly when that edge is present AND
the remaining mask has a perfect assignment. For `n=0` the remainder is the empty assignment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, pp. 15–16, considers existence of a supported permutation. The edgewise restriction and
extension bijections used here are local. -/
theorem deletion (G : Side → Side → Prop) (i j : Side) : Allowed G (i, j) ↔ G i j ∧
    ∃ τ : Equiv.Perm (Fin n), ∀ c, G (i.succAbove (τ c)) (j.succAbove c) := by
  constructor
  · rintro ⟨σ, hij, hp⟩
    change σ j = i at hij
    let E := σ.subtypeEquiv (p := fun c => c ≠ j) (q := fun r => r ≠ i)
      (fun c => by simp [← hij])
    let τ := ((finSuccAboveEquiv j).trans E).trans (finSuccAboveEquiv i).symm
    refine ⟨hij ▸ hp j, τ, fun c => ?_⟩
    have h := congrArg Subtype.val
      ((finSuccAboveEquiv i).apply_symm_apply (E (finSuccAboveEquiv j c)))
    change i.succAbove (τ c) = σ (j.succAbove c) at h
    rw [h]; exact hp _
  · rintro ⟨h, τ, ht⟩
    let σ := (finSuccEquiv' j).trans (τ.optionCongr.trans (finSuccEquiv' i).symm)
    have he : σ j = i := by simp [σ]
    refine ⟨σ, he, ?_⟩
    intro c
    refine Fin.succAboveCases (α := fun x => G (σ x) x) j (by simpa only [he] using h) ?_ c
    intro a; simpa [σ] using ht a

/-- **Generic edge polynomial.**
Over a field `F`, for `n+1` vertices on each side, assign a separate variable to every ordered
pair using `finProdFinEquiv`. A present edge gets the Edmonds determinant of the `n` by `n`
endpoint-deleted mask in those same variables (an unsigned minor); an absent edge gets zero, even
if deleting its endpoints would leave a matching.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, p. 16, uses the full symbolic determinant. The edge-masked minors are the
support certificates introduced here. -/
noncomputable def certificate (F : Type*) [Field F] (G : Side → Side → Prop) [DecidableRel G]
    (e : Edge) : MvPolynomial Coord F :=
  if G e.1 e.2 then rename (fun p : Fin n × Fin n =>
    finProdFinEquiv (e.1.succAbove p.1, e.2.succAbove p.2))
    (edmondsDet (fun a b => G (e.1.succAbove a) (e.2.succAbove b)) F) else 0

/-- **Exact polynomial characterization and degree.** Over any field, the generic polynomial
for an edge is nonzero iff some actual perfect permutation uses the edge; its total degree is
at most `n` for parts of size `n+1`. Injective variable naming is important for this claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, p. 16, gives the determinant criterion and degree for graph decision. Its
application to each forced edge is proved here. -/
theorem generic (F : Type*) [Field F] (G : Side → Side → Prop) [DecidableRel G] (e : Edge) :
    (certificate F G e ≠ 0 ↔ Allowed G e) ∧ (certificate F G e).totalDegree ≤ n := by
  obtain ⟨i,j⟩ := e
  rw [deletion]; by_cases hg : G i j
  · let H (a b : Fin n) := G (i.succAbove a) (j.succAbove b)
    let φ (p : Fin n × Fin n) := finProdFinEquiv (i.succAbove p.1, j.succAbove p.2)
    have inj : Function.Injective φ := by
      intro a b h; obtain ⟨h₁,h₂⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact Prod.ext (Fin.succAbove_inj.mp h₁) (Fin.succAbove_inj.mp h₂)
    simp only [certificate, hg, ite_true, true_and]
    change (rename φ (edmondsDet H F) ≠ 0 ↔ _) ∧ _
    constructor
    · rw [(rename_injective φ inj).ne_iff' (map_zero _), edmondsDet_ne_zero_iff]
    · have hm : (edmondsDet H F).totalDegree ≤ (edmondsMatrix H).det.totalDegree :=
        sup_mono (MvPolynomial.support_map_subset ..)
      exact (totalDegree_rename_le φ _).trans (hm.trans (edmondsMatrix_det_totalDegree_le H))
  · simp [certificate, hg]

/-- **Numerical support estimator.**
Give every matrix position a weight from the field `F`, set nonedges to zero, and form ONE
adjugate of this matrix. Report precisely the present edges `(i,j)` with nonzero transposed
adjugate entry `(j,i)`. This does not divide by the determinant or by the edge weight: it is
meaningful at singular matrices and zero weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, p. 16, evaluates the whole determinant for a decision test. The
one-adjugate readout for all edges is derived here. -/
noncomputable def reported (G : Side → Side → Prop) [DecidableRel G] (w : Coord → F) :
    Finset Edge := by
  classical
  let A := Matrix.of fun i j => if G i j then w (finProdFinEquiv (i,j)) else 0
  let J := A.adjugate
  exact univ.filter fun e => G e.1 e.2 ∧ J e.2 e.1 ≠ 0

/-- **Adjugate readout identity.** For a field specialization `w` of all `(n+1)^2` edge
variables, membership in the returned set is exactly nonvanishing of the corresponding
specialized polynomial. The cofactor sign does not affect the test, in any characteristic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, pp. 15–16, uses weighted edge substitutions. This relationship between specialized
unsigned minors and masked adjugate entries is proved here. -/
theorem readout (G : Side → Side → Prop) [DecidableRel G] (w : Coord → F) (e : Edge) :
    e ∈ reported G w ↔ eval w (certificate F G e) ≠ 0 := by
  obtain ⟨i,j⟩ := e
  by_cases hg : G i j
  · simp only [reported, mem_filter, mem_univ, true_and, hg, certificate, ite_true, eval_rename,
      eval_edmondsDet, Matrix.adjugate_fin_succ_eq_det_submatrix, mul_ne_zero_iff]
    have hs : (-1 : F) ^ (i.val + j.val) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    constructor
    · intro hx; exact hx.2
    · intro hx; exact ⟨hs, hx⟩
  · simp [reported, certificate, hg]

/-- **No false positives.**
Over a field `F`, any set reported by the numerical estimator is contained in the union of all
perfect assignments, for every choice of weights, not only random ones. An edge outside this
union has the zero polynomial; a numerical zero on an allowed edge is inconclusive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, p. 16, gives a one-sided graph test. The simultaneous edge-support soundness statement is
local. -/
theorem sound (G : Side → Side → Prop) [DecidableRel G] (w : Coord → F) (e : Edge)
    (h : e ∈ reported G w) : Allowed G e := by
  apply (generic F G e).1.mp; intro hz; exact (readout G w e).mp h (by simp [hz])

/-- **True support.** The set of present edges used by at least one supported permutation
between the two finite parts, with no optimality requirement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, pp. 15–16, models a perfect matching by a permutation. The union over such matchings is
the target of the edge-support estimator here. -/
noncomputable def allowedSet (G : Side → Side → Prop) : Finset Edge := by
  classical exact univ.filter (Allowed G)

/-- **Simultaneous miss probability.** Draw all `(n+1)^2` weights independently uniformly
from the same nonempty finite subset `S` of a field. The chance that the single reported set
differs from the entire true support is at most `|allowedSet| * n / |S|`, where `n` is the
minor size. No independence of different adjugate entries is assumed; they share the matrix.
Nonemptiness is needed for the uniform sampling interpretation, not the algebraic proof of
the inequality. The bound may be vacuous for small samples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, bounds vanishing of one polynomial, and Algorithm 2.7, p. 16, tests graph
decision. The union bound here is over allowed edges. -/
theorem simultaneous (G : Side → Side → Prop) [DecidableRel G] (S : Finset F)
    (_hs : S.Nonempty) :
    let grid := Fintype.piFinset (fun _ : Coord => S)
    let good := allowedSet G
    (#{w ∈ grid | reported G w ≠ good} : ℚ≥0) / (S.card : ℚ≥0) ^ ((n + 1) * (n + 1)) ≤
      good.card * n / S.card := by
  classical
  intro grid good
  let bad (e : Edge) := grid.filter fun w => eval w (certificate F G e) = 0
  have per (e) (he : e ∈ good) :
      (bad e).card / ((S.card : ℚ≥0) ^ ((n + 1) * (n + 1))) ≤ n / S.card := by
    have hm : Allowed G e := (mem_filter.mp he).2
    have sz := schwartz_zippel_totalDegree ((generic F G e).1.mpr hm) S
    apply sz.trans; gcongr; exact_mod_cast (generic F G e).2
  have inc : (grid.filter fun w => reported G w ≠ good) ⊆ good.biUnion bad := by
    intro w hw; obtain ⟨hg, hne⟩ := mem_filter.mp hw
    by_contra no
    apply hne; ext e; constructor
    · exact fun h => mem_filter.mpr ⟨mem_univ _, sound G w e h⟩
    · intro he; apply (readout G w e).mpr; intro hz
      exact no (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hg, hz⟩⟩)
  calc
    _ ≤ ((∑ e ∈ good, (bad e).card : ℕ) : ℚ≥0) / (S.card : ℚ≥0) ^ ((n + 1) * (n + 1)) := by
      gcongr; exact (card_le_card inc).trans card_biUnion_le
    _ = ∑ e ∈ good, ((bad e).card / ((S.card : ℚ≥0) ^ ((n + 1) * (n + 1))) : ℚ≥0) := by
      rw [Nat.cast_sum, sum_div]
    _ ≤ ∑ _ ∈ good, ((n : ℚ≥0) / S.card) := sum_le_sum per
    _ = _ := by simp [mul_div_assoc]

/-- **Change in the determinant under deletion of one weight.** For a square matrix over a
field, zeroing position `(i,j)` changes its determinant by the original entry times the
transposed adjugate entry. Thus a difference of two determinants also certifies support on a
weighted bipartite mask, but at zero edge weight this difference is necessarily zero even
when the cofactor itself certifies the edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, p. 16, uses a whole-matrix determinant. The comparison to edge deletion and its
limitation at zero weight are supplied here. -/
theorem deletion_difference (A : Matrix Side Side F) (i j : Side) :
    A.det - (A.updateRow i (Function.update (A i) j 0)).det = A i j * A.adjugate j i := by
  let row := Function.update (A i) j 0
  have he : row + A i j • Pi.single j (1 : F) = A i := by
    funext c; by_cases h : c = j
    · subst c; simp [row]
    · simp [row, h]
  have eq := Matrix.det_updateRow_add A i row (A i j • Pi.single j (1 : F))
  rw [he, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply] at eq
  exact sub_eq_iff_eq_add.mpr (eq.trans (add_comm ..))

/-- **A sampling size fixed before the support is known.** For two parts of size `n+1`, let `m`
be the number of present edges (not the number of perfect matchings). Over a field, a sampling
set that is nonempty and has at least `2mn` elements gives probability at most one half of
reporting an incorrect support. The single evaluated matrix suffices, including when there are
no perfect assignments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, p. 16, selects a sampling size for a single existence test. This larger sampling budget
certifies all allowed edges simultaneously. -/
theorem half_error (G : Side → Side → Prop) [DecidableRel G] (S : Finset F)
    (hs : S.Nonempty) (size : 2 * #{e : Edge | G e.1 e.2} * n ≤ S.card) :
    (#{w ∈ Fintype.piFinset (fun _ : Coord => S) | reported G w ≠ allowedSet G} : ℚ≥0) /
      (S.card : ℚ≥0) ^ ((n + 1) * (n + 1)) ≤ 1 / 2 := by
  classical
  have sub : allowedSet G ⊆ univ.filter (fun e : Edge => G e.1 e.2) := by
    intro e he; obtain ⟨σ, h, hm⟩ : Allowed G e := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, h ▸ hm _⟩
  apply (simultaneous G S hs).trans
  apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hs)).mpr
  have small := (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (card_le_card sub))).trans size
  have hh : (2 : ℚ≥0) * (allowedSet G).card * n ≤ S.card := by exact_mod_cast small
  calc
    _ ≤ (S.card : ℚ≥0) / 2 := (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm,
      mul_assoc, mul_left_comm] using hh)
    _ = _ := by rw [div_eq_mul_inv, one_div, mul_comm]

end MatchingCofactorSupport
