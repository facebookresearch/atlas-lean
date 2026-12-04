/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Zuker

/-!
# Candidate sparsification of Zuker's minimum free energy recursions

Sparse folding (Wexler et al. 2007; Backofen et al. 2011) speeds up Zuker's minimum free
energy recursions by scanning, in the partition steps, only right parts `[k, j]` that are
*candidates*: intervals whose best structure is closed by the pair `k · j` and is strictly better
than every partition. Will and Jabbari (2016) carry this over to the loop energy model with
multiloop penalties. This file states their recursions over Zuker's table `V` of
`CSLibExt.Bioinformatics.RNA.Zuker` and proves that sparsification does not change the values.

Intervals are written by start and length: `[i, i + len)` has the positions `i, …, j` with
`j = i + len - 1`. The tables take values in a linearly ordered additive monoid with an absorbing
`⊤` (for Zuker's energies, `WithTop ℝ`, with `⊤` for "no structure"), and are defined for any
table `V` of closed-structure energies:

* `extW V` is the exterior table `W(i, j)` on intervals and `extWp V` its partitionable part
  `W^p(i, j)`, the least of `W(i, j - 1)` and `W(i, k - 1) + W(k, j)` over `i < k < j`;
* `fragWM V b c` is the multiloop-fragment table `WM(i, j)` (at least one branch, branch penalty
  `b`, unpaired-base penalty `c`), `fragWMp` its partitionable part `WM^p(i, j)` (cases
  `WM(i + 1, j) + c`, `WM(i, j - 1) + c`, `WM²(i, j)`) and `fragWM2` the fragments `WM²(i, j)`
  with at least two branches;
* `[k, j]` is a W-candidate (`IsWCandidate`) when `V(k, j) < W^p(k, j)`, and a WM-candidate
  (`IsWMCandidate`) when `V(k, j) + b < WM^p(k, j)`;
* `sparseWp` and `sparseWM2` are the sparsified recursions
  `Ŵ^p(i, j) = min (W(i, j - 1), min_{[k, j] W-candidate, i < k < j} W(i, k - 1) + V(k, j))` and
  `ŴM²(i, j) = min (WM²(i, j - 1) + c, min WM(i, k - 1) + V(k, j) + b)`, the inner minimum
  over the WM-candidates `[k, j]` with `i < k < j`.

## Main results

* `sparseWp_eq_extWp`, `sparseWM2_eq_fragWM2`: the sparsified recursions give the values of the
  unsparsified ones, for every table `V` (Will and Jabbari, Lemma 1). The proofs use only the
  triangle inequalities `extW_le_add` and `fragWM_le_add`.
* `zukerVW_snd_eq_fragWM`, `zukerV_eq_sparseWM2`: Zuker's `WM` table is `fragWM` of its `V`, and
  `V` satisfies its recursion with the multiloop case written with `ŴM²`.
* `extW_zero_eq_zukerExterior`, `extW_length_eq_inf`, `zukerMFE_eq_min_sparseWp`: `W(0, n)` is
  Zuker's exterior recursion, hence the minimum free energy over all secondary structures, and
  for `n ≥ 2` it is `min (Ŵ^p(0, n), V(0, n))`.
* `sum_sparseWpTerms_le`, `sum_sparseWM2Terms_le`, `sum_extWpTerms`: over all intervals of a
  sequence of length `n`, the sparsified minimizations read at most `n² + n · Z` terms, where
  `Z` counts the W- (respectively WM-) candidates, while `W^p` reads `C(n + 1, 3)` terms.
* `exists_zukerV_lt_candInterior`: the interior-loop minimization in the recursion of `V`
  cannot be restricted to candidates (Lemma 4): for some sequence and loop energy model, `V(i, j)`
  is strictly below its recursion with interior loops over inner candidates only
  (`candInterior`).

## Scope

The multiloop convention is that of `LoopEnergy`: a multiloop costs `a + b · r + c · u` with
`r` inner branches, so the source's closing-pair penalty `a + b` is `a` here. `fragWMp` keeps the
three cases of the unsparsified `WM^p`, and the candidate term of `ŴM²` carries the branch
penalty `b` of the branch `k · j`, as in the proof of Lemma 5. Interior loops are unbounded, as in
`zukerVW`. Running time is counted as the number of terms minimized in `Ŵ^p` and `ŴM²`; the space
bound `Θ(n + Z)` (which keeps `M + 1` rows of `V` for interior loops of size at most `M`), the
counterexample of Lemma 4 in the Turner energy parameters, and the trace-back with garbage-
collected trace arrows are not stated.

## References

* S. Will and H. Jabbari, *Sparse RNA folding revisited: space-efficient minimum free energy
  structure prediction*, Algorithms Mol. Biol. 11 (2016), 7.
* Y. Wexler, C. Zilberstein and M. Ziv-Ukelson, *A study of accessible motifs and RNA folding
  complexity*, J. Comput. Biol. 14 (2007), 856–872.
* R. Backofen, D. Tsur, S. Zakov and M. Ziv-Ukelson, *Sparse RNA folding: time and space
  efficient algorithms*, J. Discrete Algorithms 9 (2011), 12–31.
* M. Zuker and D. Sankoff, *RNA secondary structures and their prediction*, Bull. Math. Biol.
  46 (1984), 591–621.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.SparseZuker

open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction
  Cslib.Bioinformatics.RNA.Zuker

section Generic

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α]

/-- **Exterior table on intervals.** For a table `V` of energies of structures closed by the outer
pair, `extW V i len` is the minimum energy `W(i, j)` on the interval `[i, i + len)` (positions
`i, …, j` with `j = i + len - 1`): `0` when `len ≤ 1`, and otherwise the least of `V(i, j)`,
`W(i, j - 1)` (base `j` unpaired) and `W(i, k - 1) + W(k, j)` over `i < k < j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (recursion for `W`) and Results, "Time and space efficient calculation of the MFE"
(recursions for `W` and `W^p`). -/
def extW (V : ℕ → ℕ → α) : ℕ → ℕ → α
  | i, len =>
    if len ≤ 1 then 0
    else
      min
        (min (extW V i (len - 1))
          (Finset.univ.inf fun a : Fin len =>
            if 1 ≤ a.val ∧ a.val + 1 < len then
              extW V i a.val + extW V (i + a.val) (len - a.val)
            else ⊤))
        (V i len)
  termination_by _ len => len
  decreasing_by all_goals omega

/-- **Partitionable exterior energy.** `W^p(i, j)` on `[i, i + len)`: the least of `W(i, j - 1)` and
`W(i, k - 1) + W(k, j)` over `i < k < j`, the energy of the best structure that splits into two
independent parts; `⊤` when `len ≤ 1`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursion for `W^p`). -/
def extWp (V : ℕ → ℕ → α) (i len : ℕ) : α :=
  if len ≤ 1 then ⊤
  else
    min (extW V i (len - 1))
      (Finset.univ.inf fun a : Fin len =>
        if 1 ≤ a.val ∧ a.val + 1 < len then extW V i a.val + extW V (i + a.val) (len - a.val)
        else ⊤)

/-- **W-candidate.** The interval `[k, k + len)` is a W-candidate when closing it by its outer pair
is strictly better than every partition, `V(k, j) < W^p(k, j)`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (candidate criteria). -/
def IsWCandidate (V : ℕ → ℕ → α) (k len : ℕ) : Prop :=
  V k len < extWp V k len

/-- `IsWCandidate` is decidable. -/
instance (V : ℕ → ℕ → α) (k len : ℕ) : Decidable (IsWCandidate V k len) :=
  inferInstanceAs (Decidable (_ < _))

/-- **Sparsified partitionable exterior energy.** `Ŵ^p(i, j)` on `[i, i + len)`: the least of
`W(i, j - 1)` and `W(i, k - 1) + V(k, j)` over the W-candidates `[k, j]` with `i < k < j`; `⊤` when
`len ≤ 1`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (sparsified recurrence for `Ŵ^p`). -/
def sparseWp (V : ℕ → ℕ → α) (i len : ℕ) : α :=
  if len ≤ 1 then ⊤
  else
    min (extW V i (len - 1))
      (Finset.univ.inf fun a : Fin len =>
        if 1 ≤ a.val ∧ a.val + 1 < len ∧ IsWCandidate V (i + a.val) (len - a.val) then
          extW V i a.val + V (i + a.val) (len - a.val)
        else ⊤)

/-- **Multiloop fragment table.** For a table `V`, a branch penalty `b` and an unpaired-base penalty
`c`, `fragWM V b c i len` is the minimum energy `WM(i, j)` of a multiloop fragment with at least one
branch on `[i, i + len)`: `⊤` when `len ≤ 1`, and otherwise the least of `V(i, j) + b`,
`WM(i + 1, j) + c`, `WM(i, j - 1) + c` and `WM(i, k - 1) + WM(k, j)` over `i < k ≤ j` (the split
`k = j` leaves a one-base fragment, `⊤`).

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (recursion for `WM`) and Results, "Time and space efficient calculation of the MFE"
(recursions for `WM`, `WM^p` and `WM²`). -/
def fragWM (V : ℕ → ℕ → α) (b c : α) : ℕ → ℕ → α
  | i, len =>
    if len ≤ 1 then ⊤
    else
      min (V i len + b)
        (min (fragWM V b c (i + 1) (len - 1) + c)
          (min (fragWM V b c i (len - 1) + c)
            (Finset.univ.inf fun a : Fin len =>
              if 1 ≤ a.val then fragWM V b c i a.val + fragWM V b c (i + a.val) (len - a.val)
              else ⊤)))
  termination_by _ len => len
  decreasing_by all_goals omega

/-- **Multiloop fragments with two or more branches.** `WM²(i, j)` on `[i, i + len)`: the least of
`WM(i, k - 1) + WM(k, j)` over `i < k ≤ j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursion for `WM²`). -/
def fragWM2 (V : ℕ → ℕ → α) (b c : α) (i len : ℕ) : α :=
  Finset.univ.inf fun a : Fin len =>
    if 1 ≤ a.val then fragWM V b c i a.val + fragWM V b c (i + a.val) (len - a.val) else ⊤

/-- **Partitionable multiloop fragments.** `WM^p(i, j)` on `[i, i + len)`: the least of
`WM(i + 1, j) + c`, `WM(i, j - 1) + c` and `WM²(i, j)`; `⊤` when `len ≤ 1`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursion for `WM^p`). -/
def fragWMp (V : ℕ → ℕ → α) (b c : α) (i len : ℕ) : α :=
  if len ≤ 1 then ⊤
  else
    min (fragWM V b c (i + 1) (len - 1) + c)
      (min (fragWM V b c i (len - 1) + c) (fragWM2 V b c i len))

/-- **WM-candidate.** The interval `[k, k + len)` is a WM-candidate when a single branch closed by
its outer pair is strictly better than every partitionable fragment, `V(k, j) + b < WM^p(k, j)`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (candidate criteria). -/
def IsWMCandidate (V : ℕ → ℕ → α) (b c : α) (k len : ℕ) : Prop :=
  V k len + b < fragWMp V b c k len

/-- `IsWMCandidate` is decidable. -/
instance (V : ℕ → ℕ → α) (b c : α) (k len : ℕ) : Decidable (IsWMCandidate V b c k len) :=
  inferInstanceAs (Decidable (_ < _))

/-- **Sparsified multiloop fragments.** `ŴM²(i, j)` on `[i, i + len)`: the least of
`WM²(i, j - 1) + c` and `WM(i, k - 1) + V(k, j) + b` over the WM-candidates `[k, j]` with
`i < k < j`, where `b` is the branch penalty of the branch `k · j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (sparsified recurrence for `ŴM²`) and the proof of Lemma 5. -/
def sparseWM2 (V : ℕ → ℕ → α) (b c : α) (i len : ℕ) : α :=
  min (fragWM2 V b c i (len - 1) + c)
    (Finset.univ.inf fun a : Fin len =>
      if 1 ≤ a.val ∧ a.val + 1 < len ∧ IsWMCandidate V b c (i + a.val) (len - a.val) then
        fragWM V b c i a.val + (V (i + a.val) (len - a.val) + b)
      else ⊤)

/-! ### Finite minima over `Fin n` -/

private theorem inf_le_of {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {f : ℕ → α} (a : ℕ)
    (ha : a < n) (hp : p a) :
    (Finset.univ.inf fun x : Fin n => if p x.val then f x.val else ⊤) ≤ f a :=
  (Finset.inf_le (Finset.mem_univ (⟨a, ha⟩ : Fin n))).trans_eq (ite_eq_left hp)

private theorem le_inf_of {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {f : ℕ → α} {y : α}
    (h : ∀ a < n, p a → y ≤ f a) :
    y ≤ Finset.univ.inf fun x : Fin n => if p x.val then f x.val else ⊤ :=
  Finset.le_inf fun x _ => by
    split_ifs with hx
    · exact h x.val x.isLt hx
    · exact le_top

private theorem add_inf_fin (x : α) {n : ℕ} {p : ℕ → Prop} [DecidablePred p] (f : ℕ → α) :
    x + (Finset.univ.inf fun a : Fin n => if p a.val then f a.val else ⊤) =
      Finset.univ.inf fun a : Fin n => if p a.val then x + f a.val else ⊤ := by
  refine le_antisymm ?_ ?_
  · exact le_inf_of (p := p) (f := fun a => x + f a) fun a ha hp =>
      add_le_add le_rfl (inf_le_of (p := p) a ha hp)
  · rw [Finset.apply_inf_eq_inf_comp (fun y => x + y)
      (fun y z => (min_add_add_left x y z).symm) (add_top x)]
    refine Finset.inf_mono_fun fun a _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp

/-! ### The exterior table -/

variable (V : ℕ → ℕ → α)

/-- **Partitioned exterior recursion.** On intervals of length at least `2` the exterior table is
`W = min (W^p, V)`, and on shorter intervals it is `0`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursions for `W` and `W^p`). -/
theorem extW_eq (i len : ℕ) :
    extW V i len = if len ≤ 1 then 0 else min (extWp V i len) (V i len) := by
  rw [extW]
  split_ifs with h
  · rfl
  · rw [extWp, ite_eq_right h]

private theorem extW_le_extWp {i len : ℕ} (h : 2 ≤ len) : extW V i len ≤ extWp V i len := by
  rw [extW_eq, ite_eq_right (by omega)]
  exact min_le_left _ _

private theorem extW_le_V {i len : ℕ} (h : 2 ≤ len) : extW V i len ≤ V i len := by
  rw [extW_eq, ite_eq_right (by omega)]
  exact min_le_right _ _

private theorem extW_le_pred {i len : ℕ} (h : 2 ≤ len) : extW V i len ≤ extW V i (len - 1) := by
  refine (extW_le_extWp V h).trans ?_
  rw [extWp, ite_eq_right (by omega)]
  exact min_le_left _ _

private theorem extW_one (i : ℕ) : extW V i 1 = 0 := by
  rw [extW_eq, ite_eq_left le_rfl]

/-- **Triangle inequality for the exterior table.** `W(i, j) ≤ W(i, k - 1) + W(k, j)` for
`i < k ≤ j`: the parts of two independent structures combine.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Time and space efficient
bp-based folding" (the triangle inequality behind sparsification), and Results, proof of Lemma 1. -/
theorem extW_le_add (i a l : ℕ) (ha : 1 ≤ a) (hl : 1 ≤ l) :
    extW V i (a + l) ≤ extW V i a + extW V (i + a) l := by
  rcases Nat.lt_or_ge l 2 with h | h
  · obtain rfl : l = 1 := by omega
    rw [extW_one, add_zero]
    simpa using extW_le_pred V (i := i) (len := a + 1) (by omega)
  · refine (extW_le_extWp V (by omega)).trans ?_
    rw [extWp, ite_eq_right (by omega)]
    refine (min_le_right _ _).trans ?_
    refine (inf_le_of (p := fun x => 1 ≤ x ∧ x + 1 < a + l)
      (f := fun x => extW V i x + extW V (i + x) (a + l - x)) a (by omega) ⟨ha, by omega⟩).trans ?_
    simp only [Nat.add_sub_cancel_left, le_refl]

private theorem extW_eq_V_of_isWCandidate {k len : ℕ} (hc : IsWCandidate V k len)
    (h : 2 ≤ len) : extW V k len = V k len := by
  rw [extW_eq, ite_eq_right (by omega)]
  exact min_eq_right hc.le

private theorem extW_eq_extWp_of_not {k len : ℕ} (hc : ¬ IsWCandidate V k len) (h : 2 ≤ len) :
    extW V k len = extWp V k len := by
  rw [extW_eq, ite_eq_right (by omega)]
  exact min_eq_left (not_lt.mp hc)

/-- **Sparsification of the exterior recursion.** Restricting the partitions in `W^p(i, j)` to right
parts `[k, j]` that are W-candidates, closed by `k · j`, gives the same value:
`Ŵ^p(i, j) = W^p(i, j)` for every table `V`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 1 (recurrence for `W^p`). -/
theorem sparseWp_eq_extWp (i len : ℕ) : sparseWp V i len = extWp V i len := by
  unfold sparseWp extWp
  split_ifs with h0
  · rfl
  set S := min (extW V i (len - 1))
    (Finset.univ.inf fun a : Fin len =>
      if 1 ≤ a.val ∧ a.val + 1 < len ∧ IsWCandidate V (i + a.val) (len - a.val) then
        extW V i a.val + V (i + a.val) (len - a.val)
      else ⊤) with hS
  have key : ∀ d a, len - a = d → 1 ≤ a → a + 1 < len →
      S ≤ extW V i a + extW V (i + a) (len - a) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro a hd h1 h2
    by_cases hc : IsWCandidate V (i + a) (len - a)
    · rw [extW_eq_V_of_isWCandidate V hc (by omega)]
      exact (min_le_right _ _).trans (inf_le_of
        (p := fun x => 1 ≤ x ∧ x + 1 < len ∧ IsWCandidate V (i + x) (len - x))
        (f := fun x => extW V i x + V (i + x) (len - x)) a (by omega) ⟨h1, h2, hc⟩)
    · rw [extW_eq_extWp_of_not V hc (by omega), extWp, ite_eq_right (by omega),
        ← min_add_add_left]
      refine le_min ?_ ?_
      · refine (min_le_left _ _).trans ?_
        have := extW_le_add V i a (len - a - 1) h1 (by omega)
        rwa [show a + (len - a - 1) = len - 1 by omega] at this
      · rw [add_inf_fin (p := fun x => 1 ≤ x ∧ x + 1 < len - a)
          (f := fun x => extW V (i + a) x + extW V (i + a + x) (len - a - x))]
        refine le_inf_of (p := fun x => 1 ≤ x ∧ x + 1 < len - a)
          (f := fun x => extW V i a + (extW V (i + a) x + extW V (i + a + x) (len - a - x)))
          fun e he hp => ?_
        refine (ih (len - (a + e)) (by omega) (a + e) rfl (by omega) (by omega)).trans ?_
        rw [show len - (a + e) = len - a - e by omega]
        exact (add_le_add (extW_le_add V i a e h1 hp.1) le_rfl).trans_eq
          (by rw [add_assoc, Nat.add_assoc])
  refine le_antisymm ?_ ?_
  · refine le_min (min_le_left _ _) ?_
    exact le_inf_of (p := fun x => 1 ≤ x ∧ x + 1 < len) fun a _ hp =>
      key _ a rfl hp.1 hp.2
  · refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    refine le_inf_of (p := fun x => 1 ≤ x ∧ x + 1 < len ∧ IsWCandidate V (i + x) (len - x))
      (f := fun x => extW V i x + V (i + x) (len - x)) fun a ha hp => ?_
    exact (inf_le_of (p := fun x => 1 ≤ x ∧ x + 1 < len)
      (f := fun x => extW V i x + extW V (i + x) (len - x)) a ha ⟨hp.1, hp.2.1⟩).trans
      (add_le_add le_rfl (extW_le_V V (by omega)))

/-- **W-candidate criterion through the sparsified recursion.** `[k, j]` is a W-candidate exactly
when `V(k, j) < Ŵ^p(k, j)`, the criterion as it is evaluated by the sparsified recursion.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (candidate criteria) and Lemma 1. -/
theorem isWCandidate_iff_lt_sparseWp (k len : ℕ) :
    IsWCandidate V k len ↔ V k len < sparseWp V k len := by
  rw [sparseWp_eq_extWp]
  rfl

/-! ### Multiloop fragments -/

variable (b c : α)

/-- **Partitioned fragment recursion.** On intervals of length at least `2` the fragment table is
`WM = min (V + b, WM^p)`, and on shorter intervals it is `⊤`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursions for `WM` and `WM^p`). -/
theorem fragWM_eq (i len : ℕ) :
    fragWM V b c i len = if len ≤ 1 then ⊤ else min (V i len + b) (fragWMp V b c i len) := by
  rw [fragWM]
  split_ifs with h
  · rfl
  · rw [fragWMp, ite_eq_right h, fragWM2]

private theorem fragWM_of_le {i len : ℕ} (h : len ≤ 1) : fragWM V b c i len = ⊤ := by
  rw [fragWM_eq, ite_eq_left h]

private theorem fragWM_le_V {i len : ℕ} (h : 2 ≤ len) : fragWM V b c i len ≤ V i len + b := by
  rw [fragWM_eq, ite_eq_right (by omega)]
  exact min_le_left _ _

private theorem fragWM_le_fragWMp {i len : ℕ} (h : 2 ≤ len) :
    fragWM V b c i len ≤ fragWMp V b c i len := by
  rw [fragWM_eq, ite_eq_right (by omega)]
  exact min_le_right _ _

private theorem fragWM_le_pred {i len : ℕ} (h : 2 ≤ len) :
    fragWM V b c i len ≤ fragWM V b c i (len - 1) + c := by
  refine (fragWM_le_fragWMp V b c h).trans ?_
  rw [fragWMp, ite_eq_right (by omega)]
  exact (min_le_right _ _).trans (min_le_left _ _)

private theorem fragWM_le_fragWM2 {i len : ℕ} (h : 2 ≤ len) :
    fragWM V b c i len ≤ fragWM2 V b c i len := by
  refine (fragWM_le_fragWMp V b c h).trans ?_
  rw [fragWMp, ite_eq_right (by omega)]
  exact (min_le_right _ _).trans (min_le_right _ _)

private theorem fragWM2_le {i len : ℕ} (a : ℕ) (ha : 1 ≤ a) (h : a < len) :
    fragWM2 V b c i len ≤ fragWM V b c i a + fragWM V b c (i + a) (len - a) :=
  inf_le_of (p := fun x => 1 ≤ x)
    (f := fun x => fragWM V b c i x + fragWM V b c (i + x) (len - x)) a h ha

/-- **Triangle inequality for multiloop fragments.** `WM(i, j) ≤ WM(i, k - 1) + WM(k, j)` for
`i < k ≤ j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", proof of Lemma 1. -/
theorem fragWM_le_add (i a l : ℕ) (ha : 1 ≤ a) (hl : 1 ≤ l) :
    fragWM V b c i (a + l) ≤ fragWM V b c i a + fragWM V b c (i + a) l := by
  rcases Nat.lt_or_ge l 2 with h | h
  · rw [fragWM_of_le V b c (by omega : l ≤ 1), add_top]
    exact le_top
  · refine (fragWM_le_fragWM2 V b c (by omega)).trans ?_
    refine (fragWM2_le V b c a ha (by omega)).trans ?_
    simp only [Nat.add_sub_cancel_left, le_refl]

private theorem fragWM_eq_V_of_isWMCandidate {k len : ℕ} (hc : IsWMCandidate V b c k len)
    (h : 2 ≤ len) : fragWM V b c k len = V k len + b := by
  rw [fragWM_eq, ite_eq_right (by omega)]
  exact min_eq_left hc.le

private theorem fragWM_eq_fragWMp_of_not {k len : ℕ} (hc : ¬ IsWMCandidate V b c k len)
    (h : 2 ≤ len) : fragWM V b c k len = fragWMp V b c k len := by
  rw [fragWM_eq, ite_eq_right (by omega)]
  exact min_eq_right (not_lt.mp hc)

/-- **Sparsification of the multiloop recursion.** `WM²(i, j)` equals the least of
`WM²(i, j - 1) + c` and `WM(i, k - 1) + V(k, j) + b` over the WM-candidates `[k, j]` with
`i < k < j`: `ŴM²(i, j) = WM²(i, j)` for every table `V`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 1 (recurrence for `WM²`). -/
theorem sparseWM2_eq_fragWM2 (i len : ℕ) : sparseWM2 V b c i len = fragWM2 V b c i len := by
  set S := sparseWM2 V b c i len with hS
  have key : ∀ d a, len - a = d → 1 ≤ a → a + 1 < len →
      S ≤ fragWM V b c i a + fragWM V b c (i + a) (len - a) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro a hd h1 h2
    by_cases hc : IsWMCandidate V b c (i + a) (len - a)
    · rw [fragWM_eq_V_of_isWMCandidate V b c hc (by omega)]
      exact (min_le_right _ _).trans (inf_le_of
        (p := fun x => 1 ≤ x ∧ x + 1 < len ∧ IsWMCandidate V b c (i + x) (len - x))
        (f := fun x => fragWM V b c i x + (V (i + x) (len - x) + b)) a (by omega) ⟨h1, h2, hc⟩)
    · rw [fragWM_eq_fragWMp_of_not V b c hc (by omega), fragWMp, ite_eq_right (by omega),
        ← min_add_add_left, ← min_add_add_left]
      refine le_min ?_ (le_min ?_ ?_)
      · -- base `i + a` unpaired
        rcases Nat.lt_or_ge (a + 2) len with h3 | h3
        · refine (ih (len - (a + 1)) (by omega) (a + 1) rfl (by omega) (by omega)).trans ?_
          rw [show len - (a + 1) = len - a - 1 by omega, show i + (a + 1) = i + a + 1 by omega]
          calc fragWM V b c i (a + 1) + fragWM V b c (i + a + 1) (len - a - 1)
              ≤ fragWM V b c i a + c + fragWM V b c (i + a + 1) (len - a - 1) :=
                add_le_add (fragWM_le_pred V b c (i := i) (len := a + 1) (by omega)) le_rfl
            _ = fragWM V b c i a + (fragWM V b c (i + a + 1) (len - a - 1) + c) := by
                rw [add_assoc, add_comm c, add_assoc]
        · rw [fragWM_of_le V b c (by omega : len - a - 1 ≤ 1), top_add, add_top]
          exact le_top
      · -- base `j` unpaired
        rcases Nat.lt_or_ge (a + 2) len with h3 | h3
        · refine (min_le_left _ _).trans ?_
          calc fragWM2 V b c i (len - 1) + c
              ≤ fragWM V b c i a + fragWM V b c (i + a) (len - 1 - a) + c :=
                add_le_add (fragWM2_le V b c a h1 (by omega)) le_rfl
            _ = fragWM V b c i a + (fragWM V b c (i + a) (len - a - 1) + c) := by
                rw [add_assoc, show len - 1 - a = len - a - 1 by omega]
        · rw [fragWM_of_le V b c (by omega : len - a - 1 ≤ 1), top_add, add_top]
          exact le_top
      · -- a further split
        rw [fragWM2, add_inf_fin (p := fun x => 1 ≤ x)
          (f := fun x => fragWM V b c (i + a) x + fragWM V b c (i + a + x) (len - a - x))]
        refine le_inf_of (p := fun x => 1 ≤ x)
          (f := fun x => fragWM V b c i a +
            (fragWM V b c (i + a) x + fragWM V b c (i + a + x) (len - a - x)))
          fun e he hp => ?_
        rcases Nat.lt_or_ge (a + e + 1) len with h3 | h3
        · refine (ih (len - (a + e)) (by omega) (a + e) rfl (by omega) (by omega)).trans ?_
          rw [show len - (a + e) = len - a - e by omega]
          exact (add_le_add (fragWM_le_add V b c i a e h1 hp) le_rfl).trans_eq
            (by rw [add_assoc, Nat.add_assoc])
        · rw [fragWM_of_le V b c (by omega : len - a - e ≤ 1), add_top, add_top]
          exact le_top
  refine le_antisymm ?_ ?_
  · refine le_inf_of (p := fun x => 1 ≤ x)
      (f := fun x => fragWM V b c i x + fragWM V b c (i + x) (len - x)) fun a ha h1 => ?_
    rcases Nat.lt_or_ge (a + 1) len with h2 | h2
    · exact key _ a rfl h1 h2
    · rw [fragWM_of_le V b c (by omega : len - a ≤ 1), add_top]
      exact le_top
  · refine le_min ?_ ?_
    · rw [add_comm]
      conv_rhs => rw [fragWM2, add_inf_fin (p := fun x => 1 ≤ x)
        (f := fun x => fragWM V b c i x + fragWM V b c (i + x) (len - 1 - x))]
      refine le_inf_of (p := fun x => 1 ≤ x)
        (f := fun x => c + (fragWM V b c i x + fragWM V b c (i + x) (len - 1 - x)))
        fun a ha h1 => ?_
      refine (fragWM2_le V b c a h1 (by omega)).trans ?_
      calc fragWM V b c i a + fragWM V b c (i + a) (len - a)
          ≤ fragWM V b c i a + (fragWM V b c (i + a) (len - a - 1) + c) :=
            add_le_add le_rfl (fragWM_le_pred V b c (by omega))
        _ = c + (fragWM V b c i a + fragWM V b c (i + a) (len - 1 - a)) := by
            rw [show len - 1 - a = len - a - 1 by omega, add_comm c, add_assoc]
    · refine le_inf_of (p := fun x => 1 ≤ x ∧ x + 1 < len ∧ IsWMCandidate V b c (i + x) (len - x))
        (f := fun x => fragWM V b c i x + (V (i + x) (len - x) + b)) fun a ha hp => ?_
      exact (fragWM2_le V b c a hp.1 ha).trans
        (add_le_add le_rfl (fragWM_le_V V b c (by omega)))

/-- **WM-candidate criterion through the sparsified recursion.** On intervals of length at least
`2`, `[k, j]` is a WM-candidate exactly when `V(k, j) + b` is below the least of `WM(k + 1, j) + c`,
`WM(k, j - 1) + c` and `ŴM²(k, j)`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (candidate criteria) and Lemma 1. -/
theorem isWMCandidate_iff (k len : ℕ) (h : 2 ≤ len) :
    IsWMCandidate V b c k len ↔
      V k len + b < min (fragWM V b c (k + 1) (len - 1) + c)
        (min (fragWM V b c k (len - 1) + c) (sparseWM2 V b c k len)) := by
  rw [sparseWM2_eq_fragWM2, IsWMCandidate, fragWMp, ite_eq_right (by omega)]

/-! ### Counting the terms of the minimizations -/

/-- **W-candidates of a sequence.** The W-candidates `(k, len)`, intervals `[k, k + len)` with
`len ≥ 2`, inside a sequence of length `n`; their number is `Z_W`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 2 (the number `Z` of candidates). -/
def wCandidates (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range (n + 1)).filter
    fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ n ∧ IsWCandidate V p.1 p.2

/-- **WM-candidates of a sequence.** The WM-candidates `(k, len)`, intervals `[k, k + len)` with
`len ≥ 2`, inside a sequence of length `n`; their number is `Z_WM`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 2 (the number `Z` of candidates). -/
def wmCandidates (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range (n + 1)).filter
    fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ n ∧ IsWMCandidate V b c p.1 p.2

/-- **Terms of one sparsified exterior minimization.** The number of terms minimized in `Ŵ^p(i, j)`
on `[i, i + len)`: the term `W(i, j - 1)` and one term per W-candidate `[k, j]` with `i < k < j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", proof of Lemma 2 (time). -/
def sparseWpTerms (i len : ℕ) : ℕ :=
  1 + ((Finset.range len).filter
    fun a => 1 ≤ a ∧ a + 1 < len ∧ IsWCandidate V (i + a) (len - a)).card

/-- **Terms of one sparsified multiloop minimization.** The number of terms minimized in `ŴM²(i, j)`
on `[i, i + len)`: the term `WM²(i, j - 1) + c` and one term per WM-candidate `[k, j]` with
`i < k < j`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", proof of Lemma 2 (time). -/
def sparseWM2Terms (i len : ℕ) : ℕ :=
  1 + ((Finset.range len).filter
    fun a => 1 ≤ a ∧ a + 1 < len ∧ IsWMCandidate V b c (i + a) (len - a)).card

omit [LinearOrderedAddCommMonoidWithTop α] in
private theorem sum_terms_le (P : ℕ → ℕ → Prop) [DecidableRel P] (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ len ∈ Finset.Icc 2 (n - i),
      (1 + ((Finset.range len).filter fun a => 1 ≤ a ∧ a + 1 < len ∧ P (i + a) (len - a)).card)
      ≤ n ^ 2 + n * ((Finset.range n ×ˢ Finset.range (n + 1)).filter
        fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ n ∧ P p.1 p.2).card := by
  set Z := ((Finset.range n ×ˢ Finset.range (n + 1)).filter
    fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ n ∧ P p.1 p.2).card with hZ
  have hi : ∀ i ∈ Finset.range n, ∑ len ∈ Finset.Icc 2 (n - i),
      (1 + ((Finset.range len).filter fun a => 1 ≤ a ∧ a + 1 < len ∧ P (i + a) (len - a)).card)
      ≤ n + Z := by
    intro i hi
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    · rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun x => (i + x.2, x.1 - x.2)) ?_ ?_
      · intro x hx
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_⟩
        exact hx.2.2.2.2
      · intro x hx y hy hxy
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_range] at hx hy
        simp only [Prod.mk.injEq] at hxy
        have h1 : x.2 = y.2 := by omega
        have h2 : x.1 = y.1 := by omega
        exact Sigma.ext h2 (heq_of_eq h1)
  calc _ ≤ ∑ _i ∈ Finset.range n, (n + Z) := Finset.sum_le_sum hi
    _ = n ^ 2 + n * Z := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring

/-- **Term count of the sparsified exterior recursion.** Over all intervals `[i, i + len)` with
`len ≥ 2` of a sequence of length `n`, the minimizations `Ŵ^p` read at most `n² + n · Z_W` terms,
where `Z_W` is the number of W-candidates.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 2 (time). -/
theorem sum_sparseWpTerms_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ len ∈ Finset.Icc 2 (n - i), sparseWpTerms V i len ≤
      n ^ 2 + n * (wCandidates V n).card :=
  sum_terms_le (fun k l => IsWCandidate V k l) n

/-- **Term count of the sparsified multiloop recursion.** Over all intervals `[i, i + len)` with
`len ≥ 2` of a sequence of length `n`, the minimizations `ŴM²` read at most `n² + n · Z_WM` terms,
where `Z_WM` is the number of WM-candidates.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemma 2 (time). -/
theorem sum_sparseWM2Terms_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ len ∈ Finset.Icc 2 (n - i), sparseWM2Terms V b c i len ≤
      n ^ 2 + n * (wmCandidates V b c n).card :=
  sum_terms_le (fun k l => IsWMCandidate V b c k l) n

omit [LinearOrderedAddCommMonoidWithTop α] in
private theorem sum_Icc_sub_one (L : ℕ) : ∑ len ∈ Finset.Icc 2 L, (len - 1) = L.choose 2 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rcases Nat.lt_or_ge L 1 with h | h
    · obtain rfl : L = 0 := by omega
      rfl
    · rw [Finset.sum_Icc_succ_top (by omega), ih]
      have h2 := Nat.choose_succ_succ' L 1
      rw [Nat.choose_one_right] at h2
      rw [show (2 : ℕ) = 1 + 1 from rfl, h2]
      omega

omit [LinearOrderedAddCommMonoidWithTop α] in
/-- **Term count of the unsparsified exterior recursion.** `W^p` on `[i, i + len)` minimizes
`len - 1` terms (`W(i, j - 1)` and the `len - 2` partitions), so over all intervals `[i, i + len)`
with `len ≥ 2` of a sequence of length `n` it reads `C(n + 1, 3)` terms, a cubic number.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Time and space efficient
bp-based folding" (the `O(n³)` time of the non-sparsified version). -/
theorem sum_extWpTerms (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ len ∈ Finset.Icc 2 (n - i), (len - 1) = (n + 1).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.choose_succ_succ' (n + 1), ← ih]
    simp only [sum_Icc_sub_one]
    rw [Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - (i + 1) = n - i by omega]

/-! ### Candidate-restricted interior loops -/

/-- **Interior loops restricted to candidates.** `V^{il-cand}(i, j)` on `[i, i + len)`: the least of
`I(i, j, k, l) + V(k, l)` over the inner intervals `[k, l]`, `i < k < l < j`, that are W- or
WM-candidates.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, "Avoiding trace arrows", Eq. (1), and
Lemma 4. -/
def candInterior (I : ℕ → ℕ → ℕ → ℕ → α) (i len : ℕ) : α :=
  Finset.univ.inf fun a : Fin len => Finset.univ.inf fun d : Fin len =>
    if 1 ≤ a.val ∧ a.val + d.val < len ∧ 2 ≤ d.val ∧
        (IsWCandidate V (i + a.val) d.val ∨ IsWMCandidate V b c (i + a.val) d.val) then
      I i (i + len - 1) (i + a.val) (i + a.val + d.val - 1) + V (i + a.val) d.val
    else ⊤

private theorem inf_fin_eq {n n' : ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {f g : ℕ → α} (h : ∀ a, (a < n ∧ p a) ↔ (a < n' ∧ q a))
    (hfg : ∀ a, a < n → p a → f a = g a) :
    (Finset.univ.inf fun x : Fin n => if p x.val then f x.val else ⊤) =
      Finset.univ.inf fun x : Fin n' => if q x.val then g x.val else ⊤ := by
  refine le_antisymm (le_inf_of fun a ha hq => ?_) (le_inf_of fun a ha hp => ?_)
  · obtain ⟨h1, h2⟩ := (h a).2 ⟨ha, hq⟩
    exact (inf_le_of a h1 h2).trans_eq (hfg a h1 h2)
  · obtain ⟨h1, h2⟩ := (h a).1 ⟨ha, hp⟩
    exact (inf_le_of a h1 h2).trans_eq (hfg a ha hp).symm

/-- The exterior table on prefixes agrees with any prefix recursion
`X(0) = 0`, `X(n + 1) = min (X(n), min_{i ≤ n} X(i) + V(i, n + 1 - i))` when one-base
intervals cannot be closed. -/
private theorem extW_zero_eq_of (X : ℕ → α) (hV1 : ∀ i, V i 1 = ⊤) (h0 : X 0 = 0)
    (hs : ∀ n, X (n + 1) = min (X n)
      (Finset.univ.inf fun i : Fin (n + 1) => X i.val + V i.val (n + 1 - i.val))) (n : ℕ) :
    extW V 0 n = X n := by
  have hanti : ∀ n, X (n + 1) ≤ X n := fun n => (hs n).trans_le (min_le_left _ _)
  have hV : ∀ a l, 1 ≤ l → X (a + l) ≤ X a + V a l := by
    intro a l hl
    have h := hs (a + l - 1)
    rw [show a + l - 1 + 1 = a + l by omega] at h
    rw [h]
    refine (min_le_right _ _).trans ?_
    refine (Finset.inf_le (Finset.mem_univ (⟨a, by omega⟩ : Fin (a + l)))).trans_eq ?_
    simp only [Nat.add_sub_cancel_left]
  have hP : ∀ l a, X (a + l) ≤ X a + extW V a l := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    intro a
    rcases Nat.lt_or_ge l 2 with hl | hl
    · rw [extW_eq, ite_eq_left (by omega), add_zero]
      rcases Nat.lt_or_ge l 1 with h1 | h1
      · obtain rfl : l = 0 := by omega
        exact le_rfl
      · obtain rfl : l = 1 := by omega
        exact hanti a
    · rw [extW, ite_eq_right (by omega), ← min_add_add_left, ← min_add_add_left]
      refine le_min (le_min ?_ ?_) (hV a l (by omega))
      · refine (hanti (a + (l - 1))).trans_eq' ?_ |>.trans (ih (l - 1) (by omega) a)
        rw [show a + (l - 1) + 1 = a + l by omega]
      · rw [add_inf_fin (p := fun x => 1 ≤ x ∧ x + 1 < l)
          (f := fun x => extW V a x + extW V (a + x) (l - x))]
        refine le_inf_of (p := fun x => 1 ≤ x ∧ x + 1 < l)
          (f := fun x => X a + (extW V a x + extW V (a + x) (l - x))) fun e he hp => ?_
        have h1 := ih (l - e) (by omega) (a + e)
        rw [show a + e + (l - e) = a + l by omega] at h1
        refine h1.trans ?_
        rw [← add_assoc]
        exact add_le_add (ih e he a) le_rfl
  refine le_antisymm ?_ ?_
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [extW_eq, ite_eq_left (by omega)]
      rcases Nat.lt_or_ge n 1 with h1 | h1
      · obtain rfl : n = 0 := by omega
        exact h0.ge
      · obtain rfl : n = 1 := by omega
        rw [hs 0, h0]
        refine le_min le_rfl (Finset.le_inf fun i _ => ?_)
        rw [show i.val = 0 by omega, hV1, add_top]
        exact le_top
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hs k]
      refine le_min ((extW_le_pred V hn).trans (ih k (by omega))) ?_
      refine Finset.le_inf fun i _ => ?_
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [h, h0, zero_add, Nat.sub_zero]
        exact extW_le_V V hn
      · rcases Nat.lt_or_ge (i.val + 1) (k + 1) with h' | h'
        · have h1 := extW_le_add V 0 i.val (k + 1 - i.val) h (by omega)
          rw [show i.val + (k + 1 - i.val) = k + 1 by omega, zero_add] at h1
          refine h1.trans (add_le_add (ih i.val (by omega)) (extW_le_V V (by omega)))
        · rw [show k + 1 - i.val = 1 by omega, hV1, add_top]
          exact le_top
  · simpa [h0] using hP n 0

private theorem extW_nonpos (i len : ℕ) : extW V i len ≤ 0 := by
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  rcases Nat.lt_or_ge len 2 with h | h
  · rw [extW_eq, ite_eq_left (by omega)]
  · exact (extW_le_pred V h).trans (ih (len - 1) (by omega))

private theorem fragWM_nonneg (hb : 0 ≤ b) (hc : 0 ≤ c) (i len : ℕ)
    (hV : ∀ k l, i ≤ k → 0 ≤ V k l) : 0 ≤ fragWM V b c i len := by
  induction len using Nat.strong_induction_on generalizing i with
  | _ len ih =>
  rw [fragWM]
  split_ifs with h
  · exact le_top
  · refine le_min (add_nonneg (hV i len le_rfl) hb) (le_min ?_ (le_min ?_ ?_))
    · exact add_nonneg (ih (len - 1) (by omega) (i + 1) fun k l hk => hV k l (by omega)) hc
    · exact add_nonneg (ih (len - 1) (by omega) i hV) hc
    · refine le_inf_of (p := fun x => 1 ≤ x)
        (f := fun x => fragWM V b c i x + fragWM V b c (i + x) (len - x)) fun a ha _ => ?_
      exact add_nonneg (ih a ha i hV)
        (ih (len - a) (by omega) (i + a) fun k l hk => hV k l (by omega))

end Generic

section Zuker

variable {B : Type*} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) (s : List B)
  (E : LoopEnergy)

/-- **Zuker's closed-structure table.** Zuker's table `V` of `CSLibExt.Bioinformatics.RNA.Zuker` as
a function of the interval `[i, i + len)`: the minimum energy of a structure on the interval closed
by `(i, i + len - 1)`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (recursion for `V`). -/
noncomputable def zukerV (i len : ℕ) : WithTop ℝ :=
  (zukerVW pair m s E i len).1

variable {pair m s}

private theorem zukerVW_fst' (E : LoopEnergy) (i len : ℕ) :
    (zukerVW pair m s E i len).1 =
      if i + m < i + len - 1 ∧ CanPair pair s i (i + len - 1) then
        min (E.hairpin i (i + len - 1) : WithTop ℝ)
          (min
            (Finset.univ.inf fun a : Fin len => Finset.univ.inf fun b : Fin len =>
              if 1 ≤ a.val ∧ a.val + b.val < len ∧ 1 ≤ b.val then
                (E.interior i (i + len - 1) (i + a.val) (i + a.val + b.val - 1) : WithTop ℝ) +
                  (zukerVW pair m s E (i + a.val) b.val).1
              else ⊤)
            (Finset.univ.inf fun a : Fin len =>
              if 1 ≤ a.val ∧ a.val + 2 < len then
                (E.multiA : WithTop ℝ) + (zukerVW pair m s E (i + 1) a.val).2 +
                  (zukerVW pair m s E (i + a.val + 1) (len - a.val - 2)).2
              else ⊤))
      else ⊤ := by
  rw [zukerVW]


private theorem zukerVW_snd' (E : LoopEnergy) (i len : ℕ) :
    (zukerVW pair m s E i len).2 =
      if len = 0 then ⊤
      else
        min ((zukerVW pair m s E i len).1 + (E.multiB : WithTop ℝ))
          (min ((zukerVW pair m s E (i + 1) (len - 1)).2 + (E.multiC : WithTop ℝ))
            (min ((zukerVW pair m s E i (len - 1)).2 + (E.multiC : WithTop ℝ))
              (Finset.univ.inf fun a : Fin len =>
                if 1 ≤ a.val then
                  (zukerVW pair m s E i a.val).2 + (zukerVW pair m s E (i + a.val) (len - a.val)).2
                else ⊤))) := by
  conv_lhs => rw [zukerVW]
  conv_rhs => rw [zukerVW]

private theorem zukerExterior_zero (E : LoopEnergy) : zukerExterior pair m s E 0 = 0 := by
  rw [zukerExterior]

private theorem zukerExterior_succ' (E : LoopEnergy) (len : ℕ) :
    zukerExterior pair m s E (len + 1) =
      min (zukerExterior pair m s E len)
        (Finset.univ.inf fun i : Fin (len + 1) =>
          zukerExterior pair m s E i.val + (zukerVW pair m s E i.val (len + 1 - i.val)).1) := by
  rw [zukerExterior]


variable (pair m s)

/-- **One-base intervals are not closed.** No pair closes the interval `[i, i + 1)`: `V(i, i) = ⊤`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (`V(i, j) = +∞` unless `i < j - m`). -/
theorem zukerV_one (i : ℕ) : zukerV pair m s E i 1 = ⊤ := by
  rw [zukerV, zukerVW_fst', ite_eq_right (by omega)]

/-- **Zuker's fragment table.** Zuker's multiloop-fragment table `WM` is the fragment table `fragWM`
of its `V`, with branch penalty `b` and unpaired-base penalty `c`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (recursion for `WM`). -/
theorem zukerVW_snd_eq_fragWM (i len : ℕ) :
    (zukerVW pair m s E i len).2 = fragWM (zukerV pair m s E) E.multiB E.multiC i len := by
  induction len using Nat.strong_induction_on generalizing i with
  | _ len ih =>
  rcases Nat.lt_or_ge len 2 with h | h
  · rw [fragWM_eq, ite_eq_left (by omega), zukerVW_snd']
    split_ifs with h0
    · rfl
    · obtain rfl : len = 1 := by omega
      have hV := zukerV_one pair m s E i
      rw [zukerV] at hV
      rw [hV, top_add]
      refine eq_top_iff.mpr (le_min le_rfl (le_min ?_ (le_min ?_ (Finset.le_inf fun a _ => ?_))))
      · rw [ih 0 (by omega), fragWM_eq, ite_eq_left (by omega), top_add]
      · rw [ih 0 (by omega), fragWM_eq, ite_eq_left (by omega), top_add]
      · rw [ite_eq_right (by omega)]
  · rw [zukerVW_snd', ite_eq_right (by omega), fragWM, ite_eq_right (by omega),
      ih (len - 1) (by omega), ih (len - 1) (by omega), ← zukerV]
    congr 3
    refine Finset.inf_congr rfl fun a _ => ?_
    split_ifs
    · rw [ih a.val a.isLt, ih (len - a.val) (by omega)]
    · rfl

/-- **Zuker's recursion with sparsified multiloops.** `V(i, j)` is the least of the hairpin energy,
the interior-loop energies `I(i, j, k, l) + V(k, l)` over all inner pairs and the multiloop energy
`a + ŴM²(i + 1, j - 1)` when `(i, j)` can close a loop, and `⊤` otherwise. The branch penalty of the
closing pair is part of `a` in `LoopEnergy`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE" (recursion for `V`) and Lemma 1. -/
theorem zukerV_eq_sparseWM2 (i len : ℕ) :
    zukerV pair m s E i len =
      if i + m < i + len - 1 ∧ CanPair pair s i (i + len - 1) then
        min (E.hairpin i (i + len - 1) : WithTop ℝ)
          (min
            (Finset.univ.inf fun a : Fin len => Finset.univ.inf fun d : Fin len =>
              if 1 ≤ a.val ∧ a.val + d.val < len ∧ 1 ≤ d.val then
                (E.interior i (i + len - 1) (i + a.val) (i + a.val + d.val - 1) : WithTop ℝ) +
                  zukerV pair m s E (i + a.val) d.val
              else ⊤)
            ((E.multiA : WithTop ℝ) +
              sparseWM2 (zukerV pair m s E) E.multiB E.multiC (i + 1) (len - 2)))
      else ⊤ := by
  rw [zukerV, zukerVW_fst']
  split_ifs with hc
  · congr 2
    rw [sparseWM2_eq_fragWM2, fragWM2, add_inf_fin (p := fun x => 1 ≤ x)
      (f := fun x => fragWM (zukerV pair m s E) E.multiB E.multiC (i + 1) x +
        fragWM (zukerV pair m s E) E.multiB E.multiC (i + 1 + x) (len - 2 - x))]
    refine inf_fin_eq (p := fun x => 1 ≤ x ∧ x + 2 < len) (q := fun x => 1 ≤ x)
      (f := fun x => (E.multiA : WithTop ℝ) + (zukerVW pair m s E (i + 1) x).2 +
        (zukerVW pair m s E (i + x + 1) (len - x - 2)).2)
      (g := fun x => (E.multiA : WithTop ℝ) +
        (fragWM (zukerV pair m s E) E.multiB E.multiC (i + 1) x +
          fragWM (zukerV pair m s E) E.multiB E.multiC (i + 1 + x) (len - 2 - x)))
      (fun a => by constructor <;> intro h <;> omega) fun a _ _ => ?_
    rw [zukerVW_snd_eq_fragWM, zukerVW_snd_eq_fragWM, add_assoc,
      show i + a + 1 = i + 1 + a by omega, show len - a - 2 = len - 2 - a by omega]
  · rfl

/-- **Exterior table on prefixes.** `W(0, n)` on the interval `[0, n)` equals Zuker's exterior
recursion `zukerExterior` on the prefix of length `n`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (recursion for `W`). -/
theorem extW_zero_eq_zukerExterior (n : ℕ) :
    extW (zukerV pair m s E) 0 n = zukerExterior pair m s E n :=
  extW_zero_eq_of _ _ (zukerV_one pair m s E) (by rw [zukerExterior])
    (fun n => zukerExterior_succ' E n) n

/-- **The exterior table computes the minimum free energy.** `W(0, |s|)` is Zuker's minimum free
energy, the least free energy of a secondary structure on `s` with minimum hairpin `m`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA
folding" (`W(1, n)`). -/
theorem extW_length_eq_inf :
    extW (zukerV pair m s E) 0 s.length =
      (structures pair m s).inf fun P => ((freeEnergy E P : ℝ) : WithTop ℝ) := by
  rw [extW_zero_eq_zukerExterior, ← zukerMFE, zukerMFE_eq_inf]

/-- **Sparse minimum free energy folding.** For a sequence of length `n ≥ 2`, Zuker's minimum free
energy is `min (Ŵ^p(0, n), V(0, n))`, with the partitions of `Ŵ^p` restricted to W-candidates.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient
calculation of the MFE", Lemmas 1 and 2 (`W(1, n)`). -/
theorem zukerMFE_eq_min_sparseWp (h : 2 ≤ s.length) :
    zukerMFE pair m s E = min (sparseWp (zukerV pair m s E) 0 s.length)
      (zukerV pair m s E 0 s.length) := by
  rw [zukerMFE, ← extW_zero_eq_zukerExterior, extW_eq, ite_eq_right (by omega),
    sparseWp_eq_extWp]

/-- **Interior loops cannot be restricted to candidates.** For some sequence, complementarity
relation and loop energy model, `V(i, j)` is strictly below the value of its recursion with the
interior loops restricted to inner W- or WM-candidates,
`min (H(i, j), V^{il-cand}(i, j), a + WM²(i + 1, j - 1))`.

Source: S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy
structure prediction", Algorithms Mol. Biol. 11 (2016), 7, "The difficulty of MFE fold
reconstruction compared to bp-based folding", Lemma 4. -/
theorem exists_zukerV_lt_candInterior :
    ∃ (s : List ℕ) (pair : ℕ → ℕ → Prop) (_ : DecidableRel pair) (m : ℕ) (E : LoopEnergy)
      (i len : ℕ),
      zukerV pair m s E i len <
        min (E.hairpin i (i + len - 1) : WithTop ℝ)
          (min (candInterior (zukerV pair m s E) E.multiB E.multiC
              (fun i j k l => (E.interior i j k l : WithTop ℝ)) i len)
            ((E.multiA : WithTop ℝ) +
              fragWM2 (zukerV pair m s E) E.multiB E.multiC (i + 1) (len - 2))) := by
  let pr : ℕ → ℕ → Prop := fun x y => (x = 0 ∧ y = 5) ∨ (x = 1 ∧ y = 4) ∨ (x = 1 ∧ y = 3)
  let E₀ : LoopEnergy :=
    { hairpin := fun i j => if i = 1 ∧ j = 4 then 5 else if i = 1 ∧ j = 3 then 1 else 0
      interior := fun i j k l => if i = 0 ∧ j = 5 ∧ k = 1 ∧ l = 4 then -10 else 0
      multiA := 0, multiB := 0, multiC := 0 }
  refine ⟨List.range 6, pr, inferInstance, 0, E₀, 0, 6, ?_⟩
  set V := zukerV pr 0 (List.range 6) E₀ with hVdef
  have hcan : ∀ k l, CanPair pr (List.range 6) k l → k ≤ 1 := by
    rintro k l ⟨x, y, hx, -, hp⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.getElem_range] at h2
    subst h2
    rcases hp with h | h | h <;> omega
  have htop : ∀ k l, 2 ≤ k → V k l = ⊤ := by
    intro k l hk
    rw [hVdef, zukerV, zukerVW_fst', ite_eq_right]
    rintro ⟨-, hc⟩
    exact absurd (hcan _ _ hc) (by omega)
  have hWM2 : ∀ i l, 2 ≤ i → 0 ≤ fragWM2 V (E₀.multiB : WithTop ℝ) E₀.multiC i l := by
    intro i l hi
    refine le_inf_of (p := fun x => 1 ≤ x)
      (f := fun x => fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC i x +
        fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC (i + x) (l - x)) fun a _ _ => ?_
    have hV : ∀ j, 2 ≤ j → ∀ k l, j ≤ k → 0 ≤ V k l := fun j hj k l hk => by
      rw [htop k l (by omega)]; exact le_top
    exact add_nonneg (fragWM_nonneg V _ _ (by simp [E₀]) (by simp [E₀]) i a (hV i hi))
      (fragWM_nonneg V _ _ (by simp [E₀]) (by simp [E₀]) (i + a) (l - a) (hV (i + a) (by omega)))
  have hpos : ∀ k l, 1 ≤ k → 0 ≤ V k l := by
    intro k l hk
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      rw [hVdef, zukerV_eq_sparseWM2]
      split_ifs
      · refine le_min ?_ (le_min ?_ ?_)
        · simp only [E₀]
          split_ifs <;> norm_num
        · refine Finset.le_inf fun a _ => Finset.le_inf fun d _ => ?_
          split_ifs with hc
          · rw [← hVdef, htop _ _ (by omega), add_top]
            exact le_top
          · exact le_top
        · rw [sparseWM2_eq_fragWM2]
          simpa [E₀] using hWM2 2 (l - 2) le_rfl
      · exact le_top
    · rw [htop k l h]
      exact le_top
  have hV13 : V 1 3 ≤ ((1 : ℝ) : WithTop ℝ) := by
    rw [hVdef, zukerV, zukerVW_fst', ite_eq_left (by decide)]
    exact (min_le_left _ _).trans_eq (by simp [E₀])
  have hV14 : V 1 4 = ((5 : ℝ) : WithTop ℝ) := by
    rw [hVdef, zukerV_eq_sparseWM2, ite_eq_left (by decide)]
    refine min_eq_left (le_min ?_ ?_)
    · refine Finset.le_inf fun a _ => Finset.le_inf fun d _ => ?_
      split_ifs with hc
      · rw [← hVdef, htop _ _ (by omega), add_top]
        exact le_top
      · exact le_top
    · rw [sparseWM2_eq_fragWM2]
      refine le_trans le_top (le_of_eq ?_)
      symm
      refine eq_top_iff.mpr (le_add_of_nonneg_of_le (by simp [E₀]) ?_)
      refine le_inf_of (p := fun x => 1 ≤ x)
        (f := fun x => fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC (1 + 1) x +
          fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC (1 + 1 + x) (4 - 2 - x)) fun a ha h1 => ?_
      rw [fragWM_eq V _ _ (1 + 1 + a), ite_eq_left (by omega), add_top]
  have hnotW : ¬ IsWCandidate V 1 4 := by
    intro h
    have h1 : extWp V 1 4 ≤ 0 := by
      rw [extWp, ite_eq_right (by omega)]
      exact (min_le_left _ _).trans (extW_nonpos V 1 3)
    exact absurd (h.trans_le h1) (not_lt.mpr (hpos 1 4 le_rfl))
  have hnotWM : ¬ IsWMCandidate V (E₀.multiB : WithTop ℝ) E₀.multiC 1 4 := by
    intro h
    have h1 : fragWMp V (E₀.multiB : WithTop ℝ) E₀.multiC 1 4 ≤ ((1 : ℝ) : WithTop ℝ) := by
      rw [fragWMp, ite_eq_right (by omega)]
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      refine (add_le_add (fragWM_le_V V _ _ (by omega)) le_rfl).trans ?_
      simpa [E₀] using hV13
    have h2 := h.trans_le h1
    rw [hV14] at h2
    simp [E₀] at h2
  have hupper : V 0 6 ≤ (((-5 : ℝ)) : WithTop ℝ) := by
    rw [hVdef, zukerV, zukerVW_fst', ite_eq_left (by decide)]
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    refine (Finset.inf_le (Finset.mem_univ (⟨1, by omega⟩ : Fin 6))).trans ?_
    refine (Finset.inf_le (Finset.mem_univ (⟨4, by omega⟩ : Fin 6))).trans ?_
    rw [ite_eq_left (by decide)]
    have h4 : (zukerVW pr 0 (List.range 6) E₀ 1 4).1 = ((5 : ℝ) : WithTop ℝ) := hV14
    simp only [Nat.zero_add] at h4 ⊢
    rw [h4, ← WithTop.coe_add, WithTop.coe_le_coe]
    simp only [E₀]
    norm_num
  refine hupper.trans_lt ((WithTop.coe_lt_coe.mpr (by norm_num : (-5 : ℝ) < 0)).trans_le ?_)
  rw [WithTop.coe_zero]
  refine le_min ?_ (le_min ?_ ?_)
  · simp [E₀]
  · refine Finset.le_inf fun a _ => Finset.le_inf fun d _ => ?_
    split_ifs with hc
    · have hk : 1 ≤ 0 + a.val := by omega
      by_cases h14 : a.val = 1 ∧ d.val = 4
      · obtain ⟨ha, hd⟩ := h14
        rw [ha, hd] at hc
        exact absurd hc.2.2.2 (not_or.mpr ⟨hnotW, hnotWM⟩)
      · refine add_nonneg ?_ (hpos _ _ hk)
        simp only [E₀]
        split_ifs with hI
        · exact absurd ⟨by omega, by omega⟩ h14
        · exact le_rfl
    · exact le_top
  · exact add_nonneg (by simp) (by
      refine le_inf_of (p := fun x => 1 ≤ x)
        (f := fun x => fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC (0 + 1) x +
          fragWM V (E₀.multiB : WithTop ℝ) E₀.multiC (0 + 1 + x) (6 - 2 - x)) fun a _ _ => ?_
      exact add_nonneg (fragWM_nonneg V _ _ (by simp [E₀]) (by simp [E₀]) _ _
          fun k l hk => hpos k l (by omega))
        (fragWM_nonneg V _ _ (by simp [E₀]) (by simp [E₀]) _ _ fun k l hk => hpos k l (by omega)))

end Zuker

end Cslib.Bioinformatics.RNA.SparseZuker
