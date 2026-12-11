/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-rate Poisson tree process

On a rooted, binary gene tree, a delimitation either retains both daughter branches as
speciation branches or stops and assigns the entire remaining clade to one species. PTP pools
within-species branches; mPTP fits a separate exponential density to each species. A multiset
records branch *occurrences*, so equal lengths are not collapsed. Empty blocks (singleton
species, or the speciation block of a root stop) contribute likelihood one and identify no rate.

The likelihoods are densities for positive branch lengths in expected substitutions per site.
The optimization below is exact **for a fixed delimitation**: it does not assert that a greedy
search finds the best cut. Model comparison counts fitted rates on nonempty blocks; the
small-sample correction is defined only when the branch count exceeds the parameter count plus one.

## References

* P. Kapli, S. Lutteropp, J. Zhang, K. Kobert, P. Pavlidis, A. Stamatakis and T. Flouri,
  “Multi-rate Poisson tree processes for single-locus species delimitation under maximum
  likelihood and Markov chain Monte Carlo”, *Bioinformatics* 33 (2017), 1630–1638,
  §§2.1–2.2, https://doi.org/10.1093/bioinformatics/btx025.
* K. P. Burnham and D. R. Anderson, *Model Selection and Multimodel Inference*, 2nd ed.
  (2002), ch. 2 (AIC, AICc, and Akaike weights).
-/

@[expose] public section

namespace Phylogenetics.PoissonTreeProcess

open Cslib.Bioinformatics.Phylogenetics
open scoped BigOperators

variable {α : Type*} {T : BranchLengthTree α}

/-- **Rooted delimitation.** On a rooted binary tree, `stop` marks a maximal within-species
subtree (possibly a single tip); `split` retains both outgoing branches in the connected
root-containing speciation tree, with independent cuts below the two children.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
inductive Delimitation : BranchLengthTree α → Type _ where
  /-- Stop at the root of one species.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
  | stop (t : BranchLengthTree α) : Delimitation t
  /-- Split both daughter branches into the speciation process.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
  | split {a b : ℝ} {l r : BranchLengthTree α} :
      Delimitation l → Delimitation r → Delimitation (.node a l b r)

/-- The multiset of all branch lengths of a rooted binary tree, one entry per branch:
a leaf contributes none; a fork contributes both daughter lengths and both subtrees.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
def branchLengths : BranchLengthTree α → Multiset ℝ
  | .leaf _ => 0
  | .node a l b r => {a, b} + (branchLengths l + branchLengths r)

namespace Delimitation

/-- The speciation branch lengths of a cut: none at a stop, or both outgoing lengths and
both children's speciation lengths at a split.
Sources: Kapli et al. (2017), §2.1, Eq. (1), doi:10.1093/bioinformatics/btx025. -/
def speciation : {t : BranchLengthTree α} → Delimitation t → Multiset ℝ
  | _, .stop _ => 0
  | _, @split _ a b _ _ l r => {a, b} + (l.speciation + r.speciation)

/-- The maximal coalescent subtrees, in left-to-right order: a stop returns its whole
subtree, and a split concatenates its children's lists. Distinct occurrences remain distinct.
Sources: Kapli et al. (2017), §2.1, Eq. (2), doi:10.1093/bioinformatics/btx025. -/
def species : {t : BranchLengthTree α} → Delimitation t → List (BranchLengthTree α)
  | _, .stop t => [t]
  | _, .split l r => l.species ++ r.species

/-- Speciation branches together with all branches of the species subtrees account for
exactly the branch lengths of the original rooted binary tree, with multiplicities.
Sources: Kapli et al. (2017), §2.1, branch partition preceding Eq. (2); derived here. -/
theorem branch_partition (d : Delimitation T) :
    d.speciation + (d.species.map branchLengths).sum = branchLengths T := by
  induction d with
  | stop => simp [speciation, species]
  | split l r hl hr =>
    simp only [speciation, species, branchLengths, List.map_append, List.sum_append]
    rw [← hl, ← hr]
    ac_rfl

end Delimitation

/-- **Coalescent rate model.** `single` pools all coalescent branches; `multi` assigns a
separate block to each delimited species. Both retain a separate speciation block.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2), doi:10.1093/bioinformatics/btx025. -/
inductive RateModel where
  /-- A common within-species rate.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
  | single
  /-- A separate within-species rate for each species.
Sources: Kapli et al. (2017), §2.1, doi:10.1093/bioinformatics/btx025. -/
  | multi

/-- **Exponential likelihood blocks.** The first block consists of speciation branch lengths.
In PTP the second pools all coalescent branches; in mPTP each maximal species subtree gives
its own subsequent block, including an empty block for a tip.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2), doi:10.1093/bioinformatics/btx025. -/
def Delimitation.blocks (d : Delimitation T) (m : RateModel) : List (Multiset ℝ) :=
  let bs := d.species.map branchLengths
  d.speciation :: match m with
    | .single => [bs.sum]
    | .multi => bs

private theorem blocks_sum (d : Delimitation T) (m : RateModel) :
    (d.blocks m).sum = branchLengths T := by
  cases m <;> simpa [Delimitation.blocks] using d.branch_partition

private theorem mem_blocks_sum {B : Multiset ℝ} {bs : List (Multiset ℝ)} {x : ℝ}
    (hB : B ∈ bs) (hx : x ∈ B) : x ∈ bs.sum := by
  induction bs with
  | nil => simp at hB
  | cons b bs ih =>
    rcases List.mem_cons.mp hB with rfl | h
    · exact Multiset.mem_add.mpr (Or.inl hx)
    · exact Multiset.mem_add.mpr (Or.inr (ih h))

private theorem lengths_pos (t : BranchLengthTree α) (ht : t.LengthsPos) :
    ∀ x ∈ branchLengths t, 0 < x := by
  induction t with
  | leaf => simp [branchLengths]
  | node a l b r hl hr =>
    obtain ⟨ha, h₁, hb, h₂⟩ := ht
    simpa [branchLengths, or_imp, forall_and] using
      And.intro ha (And.intro hb (And.intro (hl h₁) (hr h₂)))

private theorem block_pos (d : Delimitation T) (hT : T.LengthsPos) (m : RateModel)
    {B : Multiset ℝ} (hB : B ∈ d.blocks m) : ∀ x ∈ B, 0 < x := by
  intro x hx
  apply lengths_pos T hT x
  rw [← blocks_sum d m]
  exact mem_blocks_sum hB hx

/-- The density product on a block of branch lengths is the product of `r exp(-r x)` over
its occurrences. It is an exponential likelihood for positive rate and positive lengths;
an empty block contributes one.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2), doi:10.1093/bioinformatics/btx025. -/
noncomputable def blockLikelihood (B : Multiset ℝ) (r : ℝ) : ℝ :=
  (B.map fun x => r * Real.exp (-(r * x))).prod

private theorem likelihood_pos (B : Multiset ℝ) {r : ℝ} (hr : 0 < r) :
    0 < blockLikelihood B r := by
  induction B using Multiset.induction_on with
  | empty => simp [blockLikelihood]
  | cons a B ih =>
    simpa only [blockLikelihood, Multiset.map_cons, Multiset.prod_cons] using
      mul_pos (mul_pos hr (Real.exp_pos (-(r * a)))) ih

/-- The log of a block’s density product is `n log r − r S`, where `n` is its
cardinality and `S` the sum of its lengths.
Hypothesis: The trial rate `r` is strictly positive.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); logarithmic form derived here. -/
theorem log_blockLikelihood (B : Multiset ℝ) {r : ℝ} (hr : 0 < r) :
    Real.log (blockLikelihood B r) = B.card * Real.log r - r * B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp [blockLikelihood]
  | cons a B ih =>
    have hcons : blockLikelihood (a ::ₘ B) r = r * Real.exp (-(r * a)) * blockLikelihood B r := by
      simp only [blockLikelihood, Multiset.map_cons, Multiset.prod_cons]
    rw [hcons, Real.log_mul (mul_pos hr (Real.exp_pos _)).ne' (likelihood_pos B hr).ne',
      Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp, ih]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons]
    ring

/-- **Fitted exponential rate.** A nonempty block of positive lengths has fitted rate
`n / S`, the reciprocal of the sample mean. For an empty block choose `1` as a representative:
all positive rates give the same likelihood there. Division in `ℝ` is totalized outside this domain.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); empty-block convention specified here. -/
noncomputable def fittedRate (B : Multiset ℝ) : ℝ :=
  if B.card = 0 then 1 else B.card / B.sum

/-- A block's profile log-likelihood in closed form: `n (log n − log S − 1)` for positive
branch lengths, where `n` is the count and `S` the sum. The empty block contributes zero.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); profile formula derived here. -/
noncomputable def blockProfile (B : Multiset ℝ) : ℝ :=
  B.card * (Real.log B.card - Real.log B.sum - 1)

private theorem block_sum_pos {B : Multiset ℝ} (h : ∀ x ∈ B, 0 < x) (hn : B ≠ 0) :
    0 < B.sum := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
  exact (h x hx).trans_le (Multiset.single_le_sum (fun y hy => (h y hy).le) x hx)

private theorem fit_pos {B : Multiset ℝ} (h : ∀ x ∈ B, 0 < x) : 0 < fittedRate B := by
  by_cases hn : B = 0
  · simp [hn, fittedRate]
  · have hc := Multiset.card_pos.mpr hn
    simpa [fittedRate, hc.ne'] using div_pos (Nat.cast_pos.mpr hc) (block_sum_pos h hn)

private theorem log_fit {B : Multiset ℝ} (h : ∀ x ∈ B, 0 < x) :
    Real.log (blockLikelihood B (fittedRate B)) = blockProfile B := by
  rw [log_blockLikelihood _ (fit_pos h)]
  by_cases hn : B = 0
  · simp [hn, blockProfile]
  · have hc := Multiset.card_pos.mpr hn
    have hs := block_sum_pos h hn
    rw [fittedRate, ite_eq_right hc.ne', Real.log_div (Nat.cast_pos.mpr hc).ne' hs.ne',
      div_mul_cancel₀ _ hs.ne', blockProfile]
    ring

private theorem log_lt_fit {B : Multiset ℝ} {r : ℝ} (h : ∀ x ∈ B, 0 < x) (hn : B ≠ 0)
    (hr : 0 < r) (hne : r ≠ fittedRate B) : Real.log (blockLikelihood B r) < blockProfile B := by
  have hc := Multiset.card_pos.mpr hn
  have hN : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hc
  have hs := block_sum_pos h hn
  have hf := fit_pos h
  have hratio := Real.log_lt_sub_one_of_pos (div_pos hr hf)
    (fun e => hne (by simpa using (div_eq_iff hf.ne').mp e))
  rw [Real.log_div hr.ne' hf.ne'] at hratio
  have hp : (B.card : ℝ) * (r / fittedRate B) = r * B.sum := by
    rw [fittedRate, ite_eq_right hc.ne']
    field_simp
  have hprod : fittedRate B * B.sum = B.card := by
    rw [fittedRate, ite_eq_right hc.ne', div_mul_cancel₀ _ hs.ne']
  rw [← log_fit h, log_blockLikelihood _ hr, log_blockLikelihood _ hf]
  linarith only [mul_lt_mul_of_pos_left hratio hN, hp, hprod]

/-- The block log-likelihood is at most its profile, with equality exactly at `n / S`
on a nonempty block, and at every positive rate on the empty block.
Hypothesis: Every length in the block is strictly positive.
Hypothesis: The trial rate is strictly positive.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); uniqueness and empty cases derived here. -/
theorem block_mle {B : Multiset ℝ} (h : ∀ x ∈ B, 0 < x) {r : ℝ} (hr : 0 < r) :
    Real.log (blockLikelihood B r) ≤ blockProfile B ∧
      (Real.log (blockLikelihood B r) = blockProfile B ↔ B = 0 ∨ r = fittedRate B) := by
  by_cases hb : B = 0
  · simp [hb, blockLikelihood, blockProfile]
  by_cases he : r = fittedRate B
  · simp [he, log_fit h]
  have hlt := log_lt_fit h hb hr he
  exact ⟨hlt.le, by simp [hlt.ne, hb, he]⟩

namespace Delimitation

/-- **Multi-rate Poisson tree process.** For a rooted binary tree, its delimitation, a rate
model, and one rate for each ordered block, multiply the exponential density products.
These are likelihoods for positive rates and positive branch lengths; the speciation block
comes first and in the multi-rate model each frontier species has its own coalescent block.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2), doi:10.1093/bioinformatics/btx025. -/
noncomputable def likelihood (d : Delimitation T) (m : RateModel)
    (r : Fin (d.blocks m).length → ℝ) : ℝ :=
  ∏ i, blockLikelihood ((d.blocks m)[i.val]) (r i)

/-- The profile score of a fixed delimitation is the sum of `n (log n − log S − 1)` over
its PTP or mPTP blocks, with `n` and `S` the block count and length sum. This is the maximum
log-likelihood for positive tree lengths, with zero contribution from empty blocks.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); closed form derived here. -/
noncomputable def profile (d : Delimitation T) (m : RateModel) : ℝ :=
  ((d.blocks m).map blockProfile).sum

private theorem profile_eq_sum (d : Delimitation T) (m : RateModel) :
    d.profile m = ∑ i : Fin (d.blocks m).length, blockProfile ((d.blocks m)[i.val]) := by
  rw [profile, ← Fin.sum_ofFn, List.ofFn_getElem_eq_map]

/-- **Fixed-delimitation maximum.** For either rate model, the log-likelihood is at most
the profile score. Equality holds exactly when every nonempty block’s rate equals its count
divided by its length sum; rates on empty blocks are unrestricted among positive values.
Hypothesis: Every branch of the rooted binary tree has positive length.
Hypothesis: Every entry of the trial rate vector is strictly positive.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); joint optimality and equality derived here. -/
theorem log_likelihood_mle (d : Delimitation T) (hT : T.LengthsPos) (m : RateModel)
    (r : Fin (d.blocks m).length → ℝ) (hr : ∀ i, 0 < r i) :
    Real.log (d.likelihood m r) ≤ d.profile m ∧
      (Real.log (d.likelihood m r) = d.profile m ↔
        ∀ i, (d.blocks m)[i.val] ≠ 0 → r i = fittedRate ((d.blocks m)[i.val])) := by
  have h (i : Fin (d.blocks m).length) := block_mle
    (block_pos d hT m (List.getElem_mem (l := d.blocks m) i.isLt)) (hr i)
  rw [likelihood, Real.log_prod (fun i _ => (likelihood_pos _ (hr i)).ne'), profile_eq_sum]
  refine ⟨Finset.sum_le_sum (fun i _ => (h i).1), ?_⟩
  constructor
  · intro he i hb
    by_contra hne
    exact (Finset.sum_lt_sum (fun j _ => (h j).1) ⟨i, Finset.mem_univ _,
      lt_of_le_of_ne (h i).1 (fun eq => hne ((h i).2.mp eq |>.resolve_left hb))⟩).ne he
  · intro he
    apply Finset.sum_congr rfl
    intro i _
    exact (h i).2.mpr (or_iff_not_imp_left.mpr (he i))

/-- In either model choosing the fitted rates attains the profile log-likelihood, even
if some blocks have no branches.
Hypothesis: Every branch of the rooted binary tree has positive length.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); evaluation derived here. -/
theorem log_likelihood_fitted (d : Delimitation T) (hT : T.LengthsPos) (m : RateModel) :
    Real.log (d.likelihood m (fun i => fittedRate ((d.blocks m)[i.val]))) = d.profile m := by
  apply (d.log_likelihood_mle hT m _ (fun i => fit_pos (block_pos d hT m
    (List.getElem_mem (l := d.blocks m) i.isLt)))).2.mpr
  exact fun _ _ => rfl

/-- **Maximum likelihood on a fixed delimitation.** The blockwise fitted rates are feasible
and their product likelihood is greatest among the products at all positive rate vectors,
under either the pooled or per-species model.
Hypothesis: Every branch of the rooted binary tree has positive length.
Sources: Kapli et al. (2017), §2.1, Eqs. (1)–(2); attainment on the rate domain derived here. -/
theorem isGreatest_likelihood (d : Delimitation T) (hT : T.LengthsPos) (m : RateModel) :
    IsGreatest (d.likelihood m '' {r | ∀ i, 0 < r i})
      (d.likelihood m (fun i => fittedRate ((d.blocks m)[i.val]))) := by
  let f (i : Fin (d.blocks m).length) := fittedRate ((d.blocks m)[i.val])
  have hf (i) : 0 < f i := fit_pos (block_pos d hT m (List.getElem_mem (l := d.blocks m) i.isLt))
  refine ⟨⟨f, hf, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have pos (v : Fin (d.blocks m).length → ℝ) (hv : ∀ i, 0 < v i) : 0 < d.likelihood m v :=
    Finset.prod_pos (fun i _ => likelihood_pos _ (hv i))
  apply (Real.log_le_log_iff (pos r hr) (pos f hf)).mp
  rw [d.log_likelihood_fitted hT m]
  exact (d.log_likelihood_mle hT m r hr).1

/-- With no speciation branches (the root stop), the profiled model is a single exponential
on all the tree's branches in either rate model, including the zero profile for a single tip.
Sources: Kapli et al. (2017), §2.1, entry zero (null model); equality derived here. -/
theorem profile_stop (t : BranchLengthTree α) (m : RateModel) :
    (stop t).profile m = blockProfile (branchLengths t) := by
  cases m <;> simp [profile, blocks, speciation, species, blockProfile]

private theorem pooled_le {bs : List (Multiset ℝ)} (h : ∀ B ∈ bs, ∀ x ∈ B, 0 < x) :
    blockProfile bs.sum ≤ (bs.map blockProfile).sum := by
  have hp : ∀ x ∈ bs.sum, 0 < x := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simpa [or_imp, forall_and] using
        And.intro (h b (by simp)) (ih (fun B hB => h B (by simp [hB])))
  let r := fittedRate bs.sum
  have hr : 0 < r := fit_pos hp
  have bound (as : List (Multiset ℝ)) (ha : ∀ B ∈ as, ∀ x ∈ B, 0 < x) :
      Real.log (blockLikelihood as.sum r) ≤ (as.map blockProfile).sum := by
    induction as with
    | nil => simp [blockLikelihood]
    | cons a as ih =>
      have h₁ := (block_mle (ha a (by simp)) hr).1
      have h₂ := ih (fun B hB => ha B (by simp [hB]))
      rw [log_blockLikelihood _ hr] at h₁ h₂ ⊢
      simp only [List.sum_cons, List.map_cons, Multiset.card_add, Nat.cast_add, Multiset.sum_add]
      linarith only [h₁, h₂]
  exact (log_fit hp) ▸ bound bs h

/-- On the **same delimitation**, the maximized single-rate log-likelihood is no greater
than the maximized multi-rate log-likelihood. The comparison need not hold for unrelated cuts.
Hypothesis: Every branch of the rooted binary tree has positive length.
Sources: Kapli et al. (2017), §§2.1, 3–4, nested PTP models; inequality derived here. -/
theorem single_profile_le_multi (d : Delimitation T) (hT : T.LengthsPos) :
    d.profile .single ≤ d.profile .multi := by
  have h := pooled_le (bs := d.species.map branchLengths) (fun B hB =>
    block_pos d hT .multi (List.mem_cons_of_mem _ hB))
  simpa [profile, blocks] using add_le_add_left h (blockProfile d.speciation)

/-- Number of estimable rates: count the nonempty likelihood blocks and no others.
A singleton species and an empty speciation process do not supply a parameter estimate.
Sources: Kapli et al. (2017), §2.1; nonempty-block parameter-count convention made explicit. -/
def rateCount (d : Delimitation T) (m : RateModel) : ℕ :=
  ((d.blocks m).filter (fun B => 0 < B.card)).length

/-- Akaike's criterion for a fixed cut and rate model is `2 K − 2 ℓ`, with `K` the number
of estimable rates and `ℓ` the profile log-likelihood for positive tree lengths.
Sources: Burnham and Anderson (2002), ch. 2; Kapli et al. (2017), §2.1. -/
noncomputable def aic (d : Delimitation T) (m : RateModel) : ℝ :=
  2 * (d.rateCount m : ℝ) - 2 * d.profile m

/-- mPTP has strictly smaller AIC than PTP on a fixed cut exactly when its gain in profile
log-likelihood exceeds the increase in the number of estimable rate parameters.
Sources: Kapli et al. (2017), §2.1 and Burnham and Anderson (2002), ch. 2; derived here. -/
theorem aic_multi_lt_single_iff (d : Delimitation T) : d.aic .multi < d.aic .single ↔
    (d.rateCount .multi : ℝ) - d.rateCount .single < d.profile .multi - d.profile .single := by
  unfold aic
  constructor <;> intro h <;> linarith

/-- Half the small-sample correction to AIC: `K (K+1) / (n−K−1)` for `n` branch
observations and `K` estimable rates. Only `K+1 < n` is its statistical domain; outside
that domain this expression uses real, totalized division and `aicc` returns no score.
Sources: Burnham and Anderson (2002), ch. 2, small-sample AIC; Kapli et al. (2017), §2.1. -/
noncomputable def correction (d : Delimitation T) (m : RateModel) : ℝ :=
  let k : ℝ := d.rateCount m
  k * (k + 1) / ((branchLengths T).card - k - 1)

/-- At the same cut and branch count, adding estimable rates strictly increases the
small-sample correction while the larger model's score remains admissible.
Hypothesis: The second model estimates strictly more rate parameters than the first.
Hypothesis: The number of branches exceeds the larger parameter count plus one.
Sources: Burnham and Anderson (2002), ch. 2; strict monotonicity of the correction derived here. -/
theorem correction_lt (d : Delimitation T) {i j : RateModel}
    (hk : d.rateCount i < d.rateCount j) (hn : d.rateCount j + 1 < (branchLengths T).card) :
    d.correction i < d.correction j := by
  let x : ℝ := d.rateCount i
  let y : ℝ := d.rateCount j
  let n : ℝ := (branchLengths T).card
  have hxy : x < y := Nat.cast_lt.mpr hk
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hn' : y + 1 < n := by
    change (d.rateCount j : ℝ) + 1 < ((branchLengths T).card : ℝ)
    exact_mod_cast hn
  change x * (x + 1) / (n - x - 1) < y * (y + 1) / (n - y - 1)
  have hp : 0 < n - y - 1 := by linarith
  calc
    _ ≤ x * (x + 1) / (n - y - 1) :=
      div_le_div_of_nonneg_left (mul_nonneg hx (by linarith)) hp (by linarith)
    _ < _ := div_lt_div_of_pos_right (calc
      x * (x + 1) < y * (x + 1) := mul_lt_mul_of_pos_right hxy (by linarith)
      _ ≤ y * (y + 1) := mul_le_mul_of_nonneg_left (by linarith) hy) hp

/-- Small-sample AIC for `n` observed branches and `K` fitted rates: when `n > K+1`,
return `AIC + 2 K (K+1)/(n−K−1)`; otherwise there is no finite, admissible score.
Lower admissible scores are preferred.
Sources: Burnham and Anderson (2002), ch. 2; Kapli et al. (2017), §2.1, root-entry selection. -/
noncomputable def aicc (d : Delimitation T) (m : RateModel) : Option ℝ :=
  if d.rateCount m + 1 < (branchLengths T).card then some (d.aic m + 2 * d.correction m) else none

/-- On one cut, mPTP has lower AICc exactly when its gain in maximized log-likelihood
exceeds the extra parameter count plus the difference of the half-corrections.
Hypothesis: The single-rate corrected score is defined and equals `s`.
Hypothesis: The multi-rate corrected score is defined and equals `m`.
Sources: Kapli et al. (2017), §2.1; Burnham and Anderson (2002), ch. 2; derived here. -/
theorem aicc_multi_lt_single_iff (d : Delimitation T) {s m : ℝ}
    (hs : d.aicc .single = some s) (hm : d.aicc .multi = some m) : m < s ↔
    (d.rateCount .multi : ℝ) - d.rateCount .single + (d.correction .multi - d.correction .single) <
      d.profile .multi - d.profile .single := by
  unfold aicc at hs hm
  split at hs <;> simp_all only [Option.some.injEq, reduceCtorEq]
  split at hm <;> simp_all only [Option.some.injEq, reduceCtorEq]
  unfold aic at *
  constructor <;> intro h <;> linarith

/-- **Best corrected delimitation.** Among the supplied candidates on one tree, a cut is
selected if it belongs to the set, has a defined multi-rate AICc score, and that score is
no larger than any other defined candidate score. Ties are allowed.
Sources: Kapli et al. (2017), §2.1, selection among root entries by smallest AICc. -/
def IsBest (candidates : Set (Delimitation T)) (d : Delimitation T) : Prop :=
  d ∈ candidates ∧ ∃ s, d.aicc .multi = some s ∧
    ∀ e ∈ candidates, ∀ s', e.aicc .multi = some s' → s ≤ s'

/-- A node address is a list of child choices from the root (`false` left, `true` right).
A cut assigns a *branching event* there to speciation exactly when it splits there; no node
beneath a stop and no terminal tip contributes a speciation event.
Sources: Kapli et al. (2017), §§2.1–2.2, speciation branching events and split moves. -/
def splitsAt : {t : BranchLengthTree α} → Delimitation t → List Bool → Bool
  | _, .stop _, _ => false
  | _, .split _ _, [] => true
  | _, .split l _, false :: p => l.splitsAt p
  | _, .split _ r, true :: p => r.splitsAt p

/-- A directed split replaces a stopped internal clade by a split with two stopped daughters,
at the root or below already split ancestors, without changing the other daughter. The reverse
relation is a merge of two sister coalescent roots.
Sources: Kapli et al. (2017), §2.2, split and merge proposals. -/
inductive SplitMove : {t : BranchLengthTree α} → Delimitation t → Delimitation t → Prop where
  /-- Split one coalescent root into its daughters.
Sources: Kapli et al. (2017), §2.2, doi:10.1093/bioinformatics/btx025. -/
  | root {a b : ℝ} {l r : BranchLengthTree α} :
      SplitMove (.stop (.node a l b r)) (.split (.stop l) (.stop r))
  /-- Keep the right-hand delimitation fixed.
Sources: Kapli et al. (2017), §2.2, doi:10.1093/bioinformatics/btx025. -/
  | left {a b : ℝ} {l r : BranchLengthTree α} {u v : Delimitation l} (w : Delimitation r) :
      SplitMove u v → SplitMove (split (a := a) (b := b) u w) (.split v w)
  /-- Keep the left-hand delimitation fixed.
Sources: Kapli et al. (2017), §2.2, doi:10.1093/bioinformatics/btx025. -/
  | right {a b : ℝ} {l r : BranchLengthTree α} (w : Delimitation l) {u v : Delimitation r} :
      SplitMove u v → SplitMove (split (a := a) (b := b) w u) (.split w v)

/-- Unnormalized corrected likelihood `exp(−AICc/2)` for an admissible multi-rate cut.
Set the weight to zero when the small-sample score is undefined. A common positive factor
in these weights cancels on normalization and in ratios.
Sources: Kapli et al. (2017), §2.2; Burnham and Anderson (2002), ch. 2, Akaike weights. -/
noncomputable def correctedWeight (d : Delimitation T) : ℝ :=
  (d.aicc .multi).elim 0 fun s => Real.exp (-s / 2)

/-- On a finite candidate set with positive total corrected weight, support for a speciation
branching event at an address is the sum of weights of the cuts that split there divided by
the sum over all candidates. With zero total weight, real division gives zero by convention.
Sources: Kapli et al. (2017), §2.2, sum of Akaike weights for node support. -/
noncomputable def nodeSupport (candidates : Finset (Delimitation T)) (p : List Bool) : ℝ :=
  (∑ d ∈ candidates.filter (fun d => d.splitsAt p), d.correctedWeight) /
    ∑ d ∈ candidates, d.correctedWeight

/-- The support for an addressed speciation event is in `[0,1]` for every finite candidate
set, including the zero-total convention (in particular the empty set).
Sources: Kapli et al. (2017), §2.2, normalized Akaike support; bounds derived here. -/
theorem nodeSupport_mem_unitInterval (candidates : Finset (Delimitation T)) (p : List Bool) :
    nodeSupport candidates p ∈ Set.Icc 0 1 := by
  have h (d : Delimitation T) : 0 ≤ d.correctedWeight := by
    unfold correctedWeight
    cases d.aicc .multi with
    | none => exact le_rfl
    | some s => exact (Real.exp_pos _).le
  have hn := Finset.sum_nonneg (s := candidates.filter (fun d => d.splitsAt p)) (fun d _ => h d)
  have hd := Finset.sum_nonneg (s := candidates) (fun d _ => h d)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun d => d.splitsAt p)
    candidates) (fun d _ _ => h d)
  exact ⟨div_nonneg hn hd, div_le_one_of_le₀ hle hd⟩

/-- For a proposed split or reverse merge from `d` to `e`, under the uniform prior and
positive current weight and forward proposal probability, acceptance is the lesser of one
and `(w(e)/w(d)) (g(e,d)/g(d,e))`, where `w` is the AICc-corrected likelihood. The function
expects a proposal kernel; outside these conditions it is just a totalized real expression.
Sources: Kapli et al. (2017), §2.2, displayed Metropolis–Hastings acceptance ratio. -/
noncomputable def acceptance (g : Delimitation T → Delimitation T → ℝ)
    (d e : Delimitation T) : ℝ :=
  min 1 (e.correctedWeight / d.correctedWeight * (g e d / g d e))

end Delimitation
end Phylogenetics.PoissonTreeProcess
