/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.SelectionScan.SAFE
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The iSAFE score aggregated over windows

A region is a binary matrix `R : Fin n → Fin S → Bool` of `n` sampled phased haplotypes (rows)
and `S` biallelic sites (columns, in their order along the region), as in
`Domains.Biology.PopulationGenetics.SelectionScan.SAFE`. A window is a set of sites. Akbari et al.
compute the SAFE score of each mutation in windows of the region, insert a mutation into other
windows to see whether it shares their genealogy, weight the windows by how strongly the selected
mutations score in them, and sum the weighted scores into the iSAFE score of every mutation of
the region.

## Main definitions

* `insertedScore R w e`: the SAFE score `SAFE_w(e)` of the site `e` in the haplotypes of the
  window `w` with `e` inserted, if it has one.
* `psi R w e`: `Ψ_{e,w} = max(SAFE_w(e), 0)`, with no score read as `0`.
* `IsTopScoring R w e`, `IsTopSiteSet R W S₁`: `e` is a top-scoring mutation of `w`, and `S₁`
  consists of one top-scoring mutation chosen from each window of `W`.
* `windowWeight R W S₁ w`: the window weight `α(w)`.
* `isafe R W S₁ e`: the iSAFE score `∑_{w ∈ W} Ψ_{e,w} α(w)`.
* `mddaf`, `UsesOutgroup`, `IsOutgroupSupplement`: the maximum difference in derived allele
  frequency, the condition under which outgroup haplotypes are added, and their share of the
  sample.

## Main results

* `insertedScore_of_mem`: for a site of the window, inserting it changes nothing: `SAFE_w(e)` is
  the SAFE score of `e` in the haplotypes of `w`.
* `sum_windowWeight`: the window weights sum to `1` when some selected mutation scores positively
  in some window.
* `isafe_nonneg_and_le`: the window weights and iSAFE scores are nonnegative, and the iSAFE score
  of a mutation is at most any upper bound of its `Ψ` over the windows.

## Implementation notes

Inserting a site into a window adds its column to the window's columns, all in increasing site
order; for a site of the window this changes nothing (`insertedScore_of_mem`). The windows are any
sets of sites: the source uses windows of `300` SNPs overlapping by half. SAFE returns no score
for a site that does not segregate in the sample (`SAFE.score?_eq_none_iff`); `Ψ` reads it as `0`,
which the source does not need, as it takes only segregating sites. The source picks the
mutation of highest SAFE score in each window without saying how ties are broken, so `S₁` is any
set of one top-scoring mutation per window (`IsTopSiteSet`), and the weights and scores are
defined for any set `S₁`. The weight `α(w)` is a quotient whose denominator vanishes when no
selected mutation scores positively in any window; it is then read as `0`. Mutations are ranked by
their iSAFE scores, which this module defines; the ranking itself is not defined here.

The outgroup step is a rule of the source: when the derived allele frequency `D_T` in the target
population exceeds `0.9` and its maximum difference `MDDAF = D_T - min D_NT` over the non-target
populations exceeds a calibrated cutoff (`0.78` for the source's simulations of human
demography), outgroup haplotypes are added so that they make up `10%` of the sample. The cutoff
is a parameter here.

## References

* A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna,
  *Identifying the favored mutation in a positive selective sweep*, Nature Methods 15 (2018)
  279–282, read in the version on PubMed Central (PMC6231406): Online Methods, sections "iSAFE:
  integrated Selection of Allele Favored by Evolution" (equations (4) and (5)) and "Adding outgroup
  samples" (equation (6)).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.SelectionScan.ISAFE

open Finset
open Domains.Biology.PopulationGenetics.SelectionScan.SAFE

variable {n S : ℕ}

-- The haplotypes restricted to a set `T` of sites: the matrix whose columns are the columns of
-- `R` at the sites of `T`, in increasing site order.
def windowMatrix (R : Fin n → Fin S → Bool) (T : Finset (Fin S)) : Fin n → Fin T.card → Bool :=
  fun r j => R r (T.orderEmbOfFin rfl j)

-- The column of a site `e` of `T` in `windowMatrix R T`.
def focalIndex (T : Finset (Fin S)) {e : Fin S} (he : e ∈ T) : Fin T.card :=
  (T.orderIsoOfFin rfl).symm ⟨e, he⟩

/-- **SAFE score of a mutation inserted into a window.** Let $R$ be a binary matrix of $n$ sampled
haplotypes (rows) at the sites $1, \dots, S$ of a region (columns), where an entry is $1$ when the
haplotype carries the derived allele at the site, and let $w$ be a window, a set of sites. For a
site $e$, $\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in the haplotypes restricted to the sites
of $w \cup \{e\}$, taken in increasing order; there is no score when $e$ does not segregate in the
sample, that is, when none or all of the haplotypes carry its derived allele.

Source: introduced here, for the SAFE score of a mutation inserted into a window of A. Akbari,
J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the
favored mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the
version on PubMed Central (PMC6231406) (Online Methods, section "iSAFE: integrated Selection of
Allele Favored by Evolution"), which is stated there for the segregating sites of windows of 300
SNPs overlapping by half (same section). -/
noncomputable def insertedScore (R : Fin n → Fin S → Bool) (w : Finset (Fin S)) (e : Fin S) :
    Option ℝ :=
  score? (windowMatrix R (insert e w)) (focalIndex (insert e w) (mem_insert_self e w))

/-- **The positive part Ψ of an inserted SAFE score.** Let $R$ be a binary matrix of $n$ sampled
haplotypes at the sites $1, \dots, S$ of a region, $w$ a window (a set of sites) and $e$ a site.
Then $\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$, where $\mathrm{SAFE}_w(e)$ is the SAFE score of
$e$ in the haplotypes restricted to the sites of $w \cup \{e\}$, read as $0$ when there is none.

Source: introduced here, for $\Psi_{e,w}$ of A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari,
P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored mutation in a positive selective
sweep*, Nature Methods 15 (2018) 279–282, read in the version on PubMed Central (PMC6231406)
(Online Methods, section "iSAFE: integrated Selection of Allele Favored by Evolution"), which is
stated there for segregating sites, which have SAFE scores (same section). -/
noncomputable def psi (R : Fin n → Fin S → Bool) (w : Finset (Fin S)) (e : Fin S) : ℝ :=
  max ((insertedScore R w e).getD 0) 0

/-- **Top-scoring mutation of a window.** Let $R$ be a binary matrix of $n$ sampled haplotypes at
the sites $1, \dots, S$ of a region and $w$ a window, a set of sites. A site $e$ is a top-scoring
mutation of $w$ if $e \in w$, $e$ has a SAFE score in the haplotypes restricted to the sites of $w$,
and no site of $w$ has a higher SAFE score there.

Source: introduced here, for the mutation with the highest SAFE score in a window of A. Akbari,
J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the
favored mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the
version on PubMed Central (PMC6231406) (Online Methods, section "iSAFE: integrated Selection of
Allele Favored by Evolution"), which is stated there for windows of 300 SNPs overlapping by half
(same section). -/
def IsTopScoring (R : Fin n → Fin S → Bool) (w : Finset (Fin S)) (e : Fin S) : Prop :=
  e ∈ w ∧ ∃ x, insertedScore R w e = some x ∧
    ∀ e' ∈ w, ∀ y, insertedScore R w e' = some y → y ≤ x

/-- **The set of selected mutations.** Let $R$ be a binary matrix of $n$ sampled haplotypes at the
sites $1, \dots, S$ of a region and $W$ a set of windows, each a set of sites. A set $S_1$ of sites
is a set of selected mutations of $W$ if $S_1 = \{e_w : w \in W\}$ for a choice of a top-scoring
mutation $e_w$ of each window $w \in W$: a site of $w$ that has a SAFE score in the haplotypes
restricted to the sites of $w$, at least that of every other site of $w$.

Source: introduced here, for the set $S_1$ of selected mutations of A. Akbari, J. J. Vitti,
A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored
mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on
PubMed Central (PMC6231406) (Online Methods, section "iSAFE: integrated Selection of Allele
Favored by Evolution"), which is stated there for windows of 300 SNPs overlapping by half (same
section). -/
def IsTopSiteSet (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S))) (S₁ : Finset (Fin S)) :
    Prop :=
  ∃ top : Finset (Fin S) → Fin S, (∀ w ∈ W, IsTopScoring R w (top w)) ∧ S₁ = W.image top

/-- **Window weight.** Let $R$ be a binary matrix of $n$ sampled haplotypes at the sites
$1, \dots, S$ of a region, $W$ a set of windows (sets of sites) and $S_1$ a set of sites. The
weight of a window $w$ is

$$\alpha(w) = \frac{\sum_{e \in S_1} \Psi_{e,w}}{\sum_{w' \in W} \sum_{e \in S_1} \Psi_{e,w'}},$$

with $0/0$ read as $0$, where $\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$ and
$\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in the haplotypes restricted to the sites of
$w \cup \{e\}$, read as $0$ when there is none.

Source: introduced here, for the weight $\alpha(w)$ of a window of A. Akbari, J. J. Vitti,
A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored
mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on
PubMed Central (PMC6231406) (Online Methods, equation (4)), which is stated there for $S_1$ the set
of the mutations of highest SAFE score in the windows of $W$, of 300 SNPs overlapping by half
(section "iSAFE: integrated Selection of Allele Favored by Evolution"). -/
noncomputable def windowWeight (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S)))
    (S₁ : Finset (Fin S)) (w : Finset (Fin S)) : ℝ :=
  (∑ e ∈ S₁, psi R w e) / ∑ w' ∈ W, ∑ e ∈ S₁, psi R w' e

/-- **The iSAFE score.** Let $R$ be a binary matrix of $n$ sampled haplotypes at the sites
$1, \dots, S$ of a region, $W$ a set of windows (sets of sites) and $S_1$ a set of sites. The iSAFE
score of a site $e$ is

$$\mathrm{iSAFE}(e) = \sum_{w \in W} \Psi_{e,w}\, \alpha(w), \qquad
\alpha(w) = \frac{\sum_{e' \in S_1} \Psi_{e',w}}{\sum_{w' \in W} \sum_{e' \in S_1} \Psi_{e',w'}},$$

with $0/0$ read as $0$, where $\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$ and
$\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in the haplotypes restricted to the sites of
$w \cup \{e\}$, read as $0$ when there is none.

Source: introduced here, for the iSAFE score of A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari,
P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored mutation in a positive selective
sweep*, Nature Methods 15 (2018) 279–282, read in the version on PubMed Central (PMC6231406)
(Online Methods, equation (5)), which is stated there for every mutation of the region and for
$S_1$ the set of the mutations of highest SAFE score in the windows of $W$, of 300 SNPs
overlapping by half (section "iSAFE: integrated Selection of Allele Favored by Evolution"). -/
noncomputable def isafe (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S)))
    (S₁ : Finset (Fin S)) (e : Fin S) : ℝ :=
  ∑ w ∈ W, psi R w e * windowWeight R W S₁ w

/-- **Maximum difference in derived allele frequency.** Let $D_T$ be the derived allele frequency
of a mutation in a target population and $D_{NT}(k)$ its derived allele frequencies in finitely
many non-target populations $k$, at least one. Then
$\mathrm{MDDAF} = D_T - \min_k D_{NT}(k)$.

Source: A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna,
*Identifying the favored mutation in a positive selective sweep*, Nature Methods 15 (2018)
279–282, read in the version on PubMed Central (PMC6231406) (Online Methods, section "Adding
outgroup samples", equation (6)). -/
noncomputable def mddaf {ι : Type*} [Fintype ι] [Nonempty ι] (dT : ℝ) (dNT : ι → ℝ) : ℝ :=
  dT - univ.inf' univ_nonempty dNT

/-- **When outgroup haplotypes are added.** Let $c$ be a cutoff, $D_T$ the derived allele frequency
of a mutation in a target population and $D_{NT}(k)$ its derived allele frequencies in finitely
many non-target populations $k$, at least one. Outgroup haplotypes are added when $D_T > 0.9$ and
$\mathrm{MDDAF} = D_T - \min_k D_{NT}(k) > c$.

Source: introduced here, for the rule for adding outgroup samples of A. Akbari, J. J. Vitti,
A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored
mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on
PubMed Central (PMC6231406) (Online Methods, section "Adding outgroup samples"), which is stated
there with the cutoff $c = 0.78$, calibrated by simulations of human demography (same section). -/
def UsesOutgroup {ι : Type*} [Fintype ι] [Nonempty ι] (c dT : ℝ) (dNT : ι → ℝ) : Prop :=
  9 / 10 < dT ∧ c < mddaf dT dNT

/-- **Outgroup haplotypes making up a tenth of the sample.** For $n_T$ haplotypes of the target
sample and $n_O$ added outgroup haplotypes, the outgroup haplotypes make up $10\%$ of the sample
if $n_O / (n_T + n_O) = 1/10$.

Source: introduced here, for the outgroup samples added to constitute $10\%$ of the data of
A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna,
*Identifying the favored mutation in a positive selective sweep*, Nature Methods 15 (2018)
279–282, read in the version on PubMed Central (PMC6231406) (Online Methods, section "Adding
outgroup samples"), which are stated there as random samples from non-target populations (same
section). -/
def IsOutgroupSupplement (nT nO : ℕ) : Prop :=
  (nO : ℝ) / (nT + nO) = 1 / 10

private theorem score?_windowMatrix_congr (R : Fin n → Fin S → Bool) {T T' : Finset (Fin S)}
    (hT : T = T') {e : Fin S} (h : e ∈ T) (h' : e ∈ T') :
    score? (windowMatrix R T) (focalIndex T h) = score? (windowMatrix R T') (focalIndex T' h') := by
  subst hT
  rfl

/-- **Inserting a site of the window changes nothing.** Let $R$ be a binary matrix of $n$ sampled
haplotypes at the sites $1, \dots, S$ of a region, $w$ a window (a set of sites) and $e \in w$.
Then $\mathrm{SAFE}_w(e)$, the SAFE score of $e$ in the haplotypes restricted to the sites of
$w \cup \{e\}$ in increasing order, is the SAFE score of $e$ in the haplotypes restricted to the
sites of $w$, in increasing order (and each is absent exactly when the other is).

Source: derived here, for the SAFE scores of the mutations of a window of A. Akbari, J. J. Vitti,
A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored
mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on
PubMed Central (PMC6231406) (Online Methods, section "iSAFE: integrated Selection of Allele
Favored by Evolution"). -/
theorem insertedScore_of_mem (R : Fin n → Fin S → Bool) {w : Finset (Fin S)} {e : Fin S}
    (he : e ∈ w) : insertedScore R w e = score? (windowMatrix R w) (focalIndex w he) :=
  score?_windowMatrix_congr R (insert_eq_of_mem he) _ he

private theorem psi_nonneg (R : Fin n → Fin S → Bool) (w : Finset (Fin S)) (e : Fin S) :
    0 ≤ psi R w e := le_max_right _ _

private theorem windowWeight_nonneg (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S)))
    (S₁ : Finset (Fin S)) (w : Finset (Fin S)) : 0 ≤ windowWeight R W S₁ w :=
  div_nonneg (sum_nonneg fun e _ => psi_nonneg R w e)
    (sum_nonneg fun w' _ => sum_nonneg fun e _ => psi_nonneg R w' e)

/-- **The window weights sum to one.** Let $R$ be a binary matrix of $n$ sampled haplotypes at the
sites $1, \dots, S$ of a region, $W$ a set of windows (sets of sites) and $S_1$ a set of sites, and
suppose that $\sum_{w \in W} \sum_{e \in S_1} \Psi_{e,w} > 0$, where
$\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$ and $\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in
the haplotypes restricted to the sites of $w \cup \{e\}$, read as $0$ when there is none. Then the
window weights $\alpha(w) = \sum_{e \in S_1} \Psi_{e,w} / \sum_{w' \in W} \sum_{e \in S_1}
\Psi_{e,w'}$ satisfy $\sum_{w \in W} \alpha(w) = 1$.

Source: derived here, for the window weights of A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari,
P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored mutation in a positive selective
sweep*, Nature Methods 15 (2018) 279–282, read in the version on PubMed Central (PMC6231406)
(Online Methods, equation (4)). -/
theorem sum_windowWeight (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S)))
    (S₁ : Finset (Fin S)) (h : 0 < ∑ w ∈ W, ∑ e ∈ S₁, psi R w e) :
    ∑ w ∈ W, windowWeight R W S₁ w = 1 := by
  unfold windowWeight
  rw [← Finset.sum_div, div_self h.ne']

/-- **Bounds on window weights and iSAFE scores.** Let $R$ be a binary matrix of $n$ sampled
haplotypes at the sites $1, \dots, S$ of a region, $W$ a set of windows (sets of sites) and $S_1$
a set of sites. Then every window weight $\alpha(w)$ and every iSAFE score is nonnegative, and if
$\Psi_{e,w} \le M$ for every $w \in W$, with $M \ge 0$, then $\mathrm{iSAFE}(e) \le M$. Here
$\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$, $\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in the
haplotypes restricted to the sites of $w \cup \{e\}$, read as $0$ when there is none,
$\alpha(w) = \sum_{e' \in S_1} \Psi_{e',w} / \sum_{w' \in W} \sum_{e' \in S_1} \Psi_{e',w'}$ with
$0/0$ read as $0$, and $\mathrm{iSAFE}(e) = \sum_{w \in W} \Psi_{e,w}\, \alpha(w)$.

Source: derived here, for the window weights and iSAFE scores of A. Akbari, J. J. Vitti,
A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored
mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on
PubMed Central (PMC6231406) (Online Methods, equations (4) and (5)). -/
theorem isafe_nonneg_and_le (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S)))
    (S₁ : Finset (Fin S)) :
    (∀ w, 0 ≤ windowWeight R W S₁ w) ∧ (∀ e, 0 ≤ isafe R W S₁ e) ∧
      ∀ e (M : ℝ), 0 ≤ M → (∀ w ∈ W, psi R w e ≤ M) → isafe R W S₁ e ≤ M := by
  refine ⟨windowWeight_nonneg R W S₁, fun e => sum_nonneg fun w _ =>
    mul_nonneg (psi_nonneg R w e) (windowWeight_nonneg R W S₁ w), fun e M hM0 hM => ?_⟩
  by_cases h : 0 < ∑ w ∈ W, ∑ e ∈ S₁, psi R w e
  · calc isafe R W S₁ e ≤ ∑ w ∈ W, M * windowWeight R W S₁ w :=
          sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (hM w hw) (windowWeight_nonneg _ _ _ _)
      _ = M := by rw [← mul_sum, sum_windowWeight R W S₁ h, mul_one]
  · have h0 : ∑ w ∈ W, ∑ e ∈ S₁, psi R w e = 0 :=
      le_antisymm (not_lt.mp h) (sum_nonneg fun w' _ => sum_nonneg fun e _ => psi_nonneg R w' e)
    have hz : ∀ w ∈ W, psi R w e * windowWeight R W S₁ w = 0 := fun w _ => by
      rw [windowWeight, h0, div_zero, mul_zero]
    rw [isafe, sum_congr rfl hz, sum_const_zero]
    exact hM0

end Domains.Biology.PopulationGenetics.SelectionScan.ISAFE
