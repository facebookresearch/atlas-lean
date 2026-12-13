/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Random markets and regular sequences

A random market of Kojima and Pathak (`RandomMarket`) takes the colleges' side of a
college-admissions market with responsive preferences, a length `k` of students' lists and a
distribution `𝒟` on the colleges with positive weights. Each student lists `k` colleges, drawing
from `𝒟` until a college not yet listed appears, independently across students; the drawn lists
give the induced market. A sequence of random markets with `n` colleges in the `n`-th market is
regular when the length of lists is fixed, the quotas are bounded, the number of students grows at
most linearly and every student is acceptable to every college (`randomMarkets`).

## Implementation notes

* **The law of a student's list.** The first `t` colleges listed have the law `listLaw t`: the
  point mass at the empty list for `t = 0`, and for `t + 1` the law of `l ++ [c]`, with `l` drawn
  from `listLaw t` and `c` from the law `nextCollege l` of the first draw outside `l`, which is `𝒟`
  conditioned on the colleges outside `l`. Its probability of `c` is the sum over `m` of the
  probability that `m` draws fall in `l` and the next one is `c`, a geometric series.
* **The induced market.** A student with the list `l` ranks the colleges of `l` by their positions
  in `l`, then remaining unmatched, then the other colleges in a fixed order (`listPrefs`).
* **The profile of lists.** Its law is the product of the students' laws (`profileLaw`); the
  students' lists lie in the finite set of lists of length `k`, over which the products sum to one.
* **Regular sequences.** The `n`-th market of a sequence is indexed by `n : ℕ+`, and regularity
  includes `|C^n| = n` (`RandomMarket.IsRegular`).

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Section II.A (the random market, p. 615, and
  Definition 2 with its footnote 21, p. 616).
-/

@[expose] public noncomputable section

universe u v

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order Finset
open scoped ENNReal

-- A random market `(C, S, ≻_C, k, 𝒟)`: the colleges' lists, quotas and responsive orders on sets
-- of a college-admissions market (its students' lists are replaced by the drawn ones), the length
-- `k` of students' lists, with `1 ≤ k ≤ |C|`, and a distribution `𝒟` on the colleges with
-- positive weights.
@[nolint docBlame]
structure RandomMarket (S C : Type*) [DecidableEq S] [Fintype C] where
  /-- The colleges' side of the market. -/
  market : ResponsiveMarket S C
  /-- The length of students' lists. -/
  k : ℕ
  one_le_k : 1 ≤ k
  k_le_card : k ≤ Fintype.card C
  /-- The distribution from which students draw colleges. -/
  dist : PMF C
  dist_ne_zero : ∀ c, dist c ≠ 0

namespace RandomMarket

variable {S C : Type*} [DecidableEq S] [Fintype C] [DecidableEq C]

-- The law of the next college a student lists after the colleges `l`: colleges are drawn from
-- `𝒟` until one outside `l` appears (the law `𝒟` itself if `l` lists every college).
@[nolint docBlame]
def nextCollege (R : RandomMarket S C) (l : List C) : PMF C :=
  if h : ∃ c, c ∉ l then
    R.dist.filter {c | c ∉ l}
      (h.elim fun c hc => ⟨c, hc, (PMF.mem_support_iff _ _).2 (R.dist_ne_zero c)⟩)
  else R.dist

-- The law of the first `t` colleges a student lists.
@[nolint docBlame]
def listLaw (R : RandomMarket S C) : ℕ → PMF (List C)
  | 0 => PMF.pure []
  | t + 1 => (listLaw R t).bind fun l => (R.nextCollege l).map fun c => l ++ [c]

private theorem sum_compl_eq (R : RandomMarket S C) (l : List C) :
    ∑' c, ({c | c ∉ l} : Set C).indicator R.dist c = 1 - ∑ d ∈ l.toFinset, R.dist d := by
  have h1 : ∑ c, R.dist c = 1 := by
    rw [← R.dist.tsum_coe, tsum_fintype]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ l)
    (fun c => R.dist c)
  have hA : ∑ c ∈ Finset.univ.filter (fun c => c ∈ l), R.dist c = ∑ d ∈ l.toFinset, R.dist d := by
    congr 1
    ext c
    simp
  have hB : ∑' c, ({c | c ∉ l} : Set C).indicator R.dist c =
      ∑ c ∈ Finset.univ.filter (fun c => c ∉ l), R.dist c := by
    rw [tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ l <;> simp [hc]
  rw [hB]
  rw [hA, h1] at hsplit
  have hfin : ∑ d ∈ l.toFinset, R.dist d ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun d _ => PMF.apply_ne_top _ _
  exact ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact hsplit)

-- The law of the next college: the probability that the first draw outside `l` is `c`.
private theorem nextCollege_apply (R : RandomMarket S C) (l : List C) (h : ∃ c, c ∉ l) (c : C) :
    R.nextCollege l c = if c ∈ l then 0 else
      ∑' m : ℕ, (∑ d ∈ l.toFinset, R.dist d) ^ m * R.dist c := by
  simp only [nextCollege, h, ↓reduceDIte]
  rw [PMF.filter_apply, sum_compl_eq, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  split_ifs with hc
  · simp [hc]
  · rw [Set.indicator_of_mem (by simpa using hc), mul_comm]

-- The list law at `t + 1` in terms of the list law at `t` and the next college.
private theorem listLaw_succ_apply (R : RandomMarket S C) (t : ℕ) (l : List C) (hl : l ≠ []) :
    R.listLaw (t + 1) l = R.listLaw t l.dropLast * R.nextCollege l.dropLast (l.getLast hl) := by
  have hdec : l = l.dropLast ++ [l.getLast hl] := (List.dropLast_append_getLast hl).symm
  rw [listLaw, PMF.bind_apply]
  rw [tsum_eq_single l.dropLast]
  · rw [PMF.map_apply, tsum_eq_single (l.getLast hl)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdec)]
    · intro c hc
      refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ?_)
      have := (List.append_inj' (hdec.symm.trans h) rfl).2
      simpa using this.symm
  · intro l' hl'
    rw [PMF.map_apply]
    have : ∀ c, ¬ l = l' ++ [c] := by
      intro c h
      apply hl'
      rw [h, List.dropLast_concat]
    simp [this]

private theorem listLaw_zero (R : RandomMarket S C) : R.listLaw 0 = PMF.pure [] := rfl

private theorem listLaw_succ_nil (R : RandomMarket S C) (t : ℕ) : R.listLaw (t + 1) [] = 0 := by
  rw [listLaw, PMF.bind_apply]
  simp [PMF.map_apply]

omit [DecidableEq C] in
-- A list without repetitions shorter than the number of colleges misses some college.
private theorem exists_notMem_of_length_lt {l : List C} (hl : l.Nodup)
    (hlt : l.length < Fintype.card C) : ∃ c, c ∉ l := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset C) ⊆ l.toFinset := fun c _ => List.mem_toFinset.2 (h c)
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, List.toFinset_card_of_nodup hl] at this
  omega

-- The first `t ≤ |C|` colleges listed are `t` distinct colleges.
private theorem nodup_of_listLaw_ne_zero (R : RandomMarket S C) :
    ∀ t, t ≤ Fintype.card C → ∀ l : List C, R.listLaw t l ≠ 0 → l.Nodup ∧ l.length = t
  | 0, _, l, hl => by
    rw [listLaw_zero, PMF.pure_apply] at hl
    by_cases h : l = []
    · subst h
      exact ⟨List.nodup_nil, rfl⟩
    · exact absurd (by simp [h]) hl
  | t + 1, ht, l, hl => by
    by_cases hnil : l = []
    · subst hnil
      exact absurd (listLaw_succ_nil R t) hl
    rw [listLaw_succ_apply R t l hnil] at hl
    have h1 : R.listLaw t l.dropLast ≠ 0 := left_ne_zero_of_mul hl
    have h2 : R.nextCollege l.dropLast (l.getLast hnil) ≠ 0 := right_ne_zero_of_mul hl
    obtain ⟨hnd, hlen⟩ := nodup_of_listLaw_ne_zero R t (by omega) l.dropLast h1
    have hex := exists_notMem_of_length_lt hnd (by omega)
    rw [nextCollege_apply R _ hex] at h2
    have hlast : l.getLast hnil ∉ l.dropLast := by
      intro hm
      exact h2 (by simp [hm])
    have hdec : l = l.dropLast ++ [l.getLast hnil] := (List.dropLast_append_getLast hnil).symm
    refine ⟨?_, ?_⟩
    · rw [hdec, List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro hab
      exact hlast (hab ▸ ha)
    · have := congrArg List.length hdec
      rw [List.length_append, hlen, List.length_singleton] at this
      exact this

omit [Fintype C] [DecidableEq C] in
-- The last college of a list without repetitions is not among the others.
private theorem getLast_notMem_dropLast {l : List C} (hl : l.Nodup) (h : l ≠ []) :
    l.getLast h ∉ l.dropLast := by
  have hdec : l = l.dropLast ++ [l.getLast h] := (List.dropLast_append_getLast h).symm
  rw [hdec, List.nodup_append] at hl
  intro hm
  exact hl.2.2 _ hm _ (List.mem_singleton_self _) rfl

-- Under the uniform distribution, any `t ≤ |C|` distinct colleges are equally likely to be the
-- first `t` listed.
private theorem listLaw_eq_of_uniform (R : RandomMarket S C)
    (hu : ∀ c, R.dist c = (Fintype.card C : ℝ≥0∞)⁻¹) :
    ∀ t, t ≤ Fintype.card C → ∀ l l' : List C, l.Nodup → l.length = t → l'.Nodup →
      l'.length = t → R.listLaw t l = R.listLaw t l'
  | 0, _, l, l', _, hl, _, hl' => by
    rw [List.length_eq_zero_iff.1 hl, List.length_eq_zero_iff.1 hl']
  | t + 1, ht, l, l', hnd, hl, hnd', hl' => by
    have hnil : l ≠ [] := by
      rintro rfl
      simp at hl
    have hnil' : l' ≠ [] := by
      rintro rfl
      simp at hl'
    rw [listLaw_succ_apply R t l hnil, listLaw_succ_apply R t l' hnil']
    have hd := hnd.sublist (List.dropLast_sublist l)
    have hd' := hnd'.sublist (List.dropLast_sublist l')
    have hdl : l.dropLast.length = t := by
      rw [List.length_dropLast, hl]
      rfl
    have hdl' : l'.dropLast.length = t := by
      rw [List.length_dropLast, hl']
      rfl
    rw [listLaw_eq_of_uniform R hu t (by omega) l.dropLast l'.dropLast hd hdl hd' hdl']
    congr 1
    rw [nextCollege_apply R _ (exists_notMem_of_length_lt hd (by omega)),
      nextCollege_apply R _ (exists_notMem_of_length_lt hd' (by omega))]
    simp only [getLast_notMem_dropLast hnd hnil, getLast_notMem_dropLast hnd' hnil', ↓reduceIte, hu,
      Finset.sum_const, List.toFinset_card_of_nodup hd, List.toFinset_card_of_nodup hd', hdl,
      hdl']

-- The first `t` colleges listed form a list of length `t`.
private theorem length_of_listLaw_ne_zero (R : RandomMarket S C) :
    ∀ t (l : List C), R.listLaw t l ≠ 0 → l.length = t
  | 0, l, hl => by
    rw [listLaw_zero, PMF.pure_apply] at hl
    by_cases h : l = []
    · subst h
      rfl
    · exact absurd (by simp [h]) hl
  | t + 1, l, hl => by
    by_cases hnil : l = []
    · subst hnil
      exact absurd (listLaw_succ_nil R t) hl
    rw [listLaw_succ_apply R t l hnil] at hl
    have hlen := length_of_listLaw_ne_zero R t l.dropLast (left_ne_zero_of_mul hl)
    rw [List.length_dropLast] at hlen
    have : l.length ≠ 0 := fun h0 => hnil (List.length_eq_zero_iff.1 h0)
    omega

-- The lists of length `t`.
@[nolint docBlame]
def lengthLists (t : ℕ) : Finset (List C) :=
  Finset.univ.image (List.ofFn : (Fin t → C) → List C)

private theorem mem_lengthLists {t : ℕ} {l : List C} (h : l.length = t) : l ∈ lengthLists t := by
  subst h
  exact Finset.mem_image.2 ⟨fun i => l[i], Finset.mem_univ _, List.ofFn_getElem⟩

private theorem sum_listLaw (R : RandomMarket S C) (t : ℕ) :
    ∑ l ∈ lengthLists t, R.listLaw t l = 1 := by
  have hf : ∀ l ∉ lengthLists t, R.listLaw t l = 0 := by
    intro l hl
    by_contra h
    exact hl (mem_lengthLists (length_of_listLaw_ne_zero R t l h))
  have h : ∑' l, R.listLaw t l = ∑ l ∈ lengthLists t, R.listLaw t l := tsum_eq_sum hf
  rw [← h, (R.listLaw t).tsum_coe]

-- The law of the profile of students' lists, drawn independently across students.
@[nolint docBlame]
def profileLaw [Fintype S] (R : RandomMarket S C) : PMF (S → List C) :=
  ⟨fun f => ∏ s, R.listLaw R.k (f s), by
    have hfin : ∀ f ∉ Fintype.piFinset (fun _ : S => lengthLists (C := C) R.k),
        ∏ s, R.listLaw R.k (f s) = 0 := by
      intro f hf
      rw [Fintype.mem_piFinset] at hf
      simp only [not_forall] at hf
      obtain ⟨s, hs⟩ := hf
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      by_contra h
      exact hs (mem_lengthLists (length_of_listLaw_ne_zero R _ _ h))
    have h : HasSum (fun f : S → List C => ∏ s, R.listLaw R.k (f s))
        (∑ f ∈ Fintype.piFinset (fun _ : S => lengthLists (C := C) R.k),
          ∏ s, R.listLaw R.k (f s)) := hasSum_sum_of_ne_finset_zero hfin
    rwa [← Finset.prod_univ_sum, Finset.prod_eq_one fun s _ => sum_listLaw R R.k] at h⟩

-- The rank of an option for a student with the list `l`: the colleges of `l` by their positions
-- in `l`, then remaining unmatched, then the other colleges in a fixed order.
@[nolint docBlame]
def listRank (l : List C) : Option C → ℕ
  | none => l.length
  | some c => if c ∈ l then l.idxOf c else l.length + 1 + Fintype.equivFin C c

-- Different options have different ranks.
theorem listRank_injective (l : List C) : Function.Injective (listRank l) := by
  intro a b h
  have hlt : ∀ c, c ∈ l → l.idxOf c < l.length := fun c hc => List.idxOf_lt_length_of_mem hc
  have hsome : ∀ c, listRank l (some c) =
      if c ∈ l then l.idxOf c else l.length + 1 + Fintype.equivFin C c := fun c => rfl
  have hnone : listRank l none = l.length := rfl
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some c =>
      rw [hnone, hsome] at h
      by_cases hc : c ∈ l
      · simp only [hc, ↓reduceIte] at h
        exact absurd h (ne_of_gt (hlt c hc))
      · simp only [hc, ↓reduceIte] at h
        omega
  | some c =>
    cases b with
    | none =>
      rw [hnone, hsome] at h
      by_cases hc : c ∈ l
      · simp only [hc, ↓reduceIte] at h
        exact absurd h (ne_of_lt (hlt c hc))
      · simp only [hc, ↓reduceIte] at h
        omega
    | some c' =>
      rw [hsome, hsome] at h
      by_cases hc : c ∈ l <;> by_cases hc' : c' ∈ l
      · simp only [hc, hc', ↓reduceIte] at h
        rw [(List.idxOf_inj hc).1 h]
      · simp only [hc, hc', ↓reduceIte] at h
        have := hlt c hc
        omega
      · simp only [hc, hc', ↓reduceIte] at h
        have := hlt c' hc'
        omega
      · simp only [hc, hc', ↓reduceIte] at h
        have h' : (Fintype.equivFin C c : ℕ) = Fintype.equivFin C c' := by omega
        rw [(Fintype.equivFin C).injective (Fin.ext h')]

-- The strict order of a student with the list `l`.
@[nolint docBlame]
def listPrefs (l : List C) : StrictTotalOrder (Option C) where
  lt a b := listRank l a < listRank l b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := lt_or_gt_of_ne fun e => h (listRank_injective l e)

private theorem listPrefs_lt_none_iff (l : List C) (c : C) :
    (listPrefs l).lt (some c) none ↔ c ∈ l := by
  change listRank l (some c) < listRank l none ↔ c ∈ l
  simp only [listRank]
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => List.idxOf_lt_length_of_mem hc⟩
  · exact ⟨fun h => by omega, fun h => absurd h hc⟩

private theorem listPrefs_lt_iff (l : List C) {c c' : C} (hc : c ∈ l) (hc' : c' ∈ l) :
    (listPrefs l).lt (some c) (some c') ↔ l.idxOf c < l.idxOf c' := by
  change listRank l (some c) < listRank l (some c') ↔ _
  simp only [listRank, hc, hc', ↓reduceIte]

-- The market induced by a profile `f` of students' lists: the colleges' side of the random
-- market, and each student `s` with the order of the list `f s`.
@[nolint docBlame]
def inducedMarket (R : RandomMarket S C) (f : S → List C) : ResponsiveMarket S C :=
  { R.market with studentPrefs := fun s => listPrefs (f s) }

end RandomMarket

-- A sequence `(Γ^n)_{n ≥ 1}` of random markets with `|C^n| = n` that satisfies conditions (1)–(4)
-- of regularity.
@[nolint docBlame]
def RandomMarket.IsRegular (S C : ℕ+ → Type*) [∀ n, DecidableEq (S n)] [∀ n, Fintype (S n)]
    [∀ n, Fintype (C n)] (Γ : (n : ℕ+) → RandomMarket (S n) (C n)) : Prop :=
  (∀ n, Fintype.card (C n) = n) ∧ ∃ k qbar : ℕ, 1 ≤ k ∧ 1 ≤ qbar ∧ ∀ n, (Γ n).k = k ∧
    (∀ c, (Γ n).market.quota c ≤ qbar) ∧ Fintype.card (S n) ≤ qbar * n ∧
    ∀ c s, ((Γ n).market.collegePrefs c).lt (some s) none


open RandomMarket in
/-- **Random markets and regular sequences.** A *random market*
$\tilde\Gamma = (C, S, \succ_C, k, \mathcal D)$ consists of finite sets $C$ of colleges and $S$ of
students; the colleges' side $\succ_C$ of a college-admissions market with responsive preferences
on $S$ and $C$, that is, each college's list ranking the students and an empty seat, its quota
$q_c \ge 1$ and its responsive preference over sets of students; a positive integer $k \le |C|$;
and a probability distribution $\mathcal D = (p_c)_{c \in C}$ on $C$ with every $p_c > 0$. It
induces a market by drawing each student's preference list, independently across students:

* step 1: draw a college from $\mathcal D$ and rank it first;
* step $t \le k$: draw colleges independently from $\mathcal D$ until one appears that was not drawn
  in steps $1, \dots, t - 1$, and rank it $t$-th.

The student finds these $k$ colleges acceptable, ranks them in the order drawn, and finds every
other college unacceptable: for lists $(L_s)_{s \in S}$, the induced market keeps the colleges' side
and gives each student $s$ the list $L_s$, ranking the colleges of $L_s$ by their positions in
$L_s$, above remaining unmatched, and every other college below it.

The law of a student's first $t$ colleges is the point mass at the empty list for $t = 0$, and for
$t + 1$ the law of the first $t$ colleges $c_1, \dots, c_t$ followed by a college drawn with the
law of step $t + 1$: as long as some college is not among $c_1, \dots, c_t$, the probability that
this step ranks $c$ is $0$ if $c$ is among them, and otherwise
$\sum_{m \ge 0} \bigl(\sum_{d \in \{c_1, \dots, c_t\}} p_d\bigr)^m p_c$, the probability that $m$
draws give earlier colleges and the next draw gives $c$. Each student's list consists of $k$
distinct colleges, and when $\mathcal D$ is uniform, every list of $k$ distinct colleges has the
same probability: the list is uniform over all lists of length $k$. The profile of lists has the
product law: the probability of lists $(L_s)_{s \in S}$ is the product of the probabilities of the
$L_s$.

A sequence of random markets $(\tilde\Gamma^1, \tilde\Gamma^2, \dots)$ with
$\tilde\Gamma^n = (C^n, S^n, \succ_{C^n}, k^n, \mathcal D^n)$ and $|C^n| = n$ is *regular* if there
are positive integers $k$ and $\bar q$ such that, for all $n$:

1. $k^n = k$;
2. $q_c \le \bar q$ for every $c \in C^n$;
3. $|S^n| \le \bar q\, n$;
4. every student in $S^n$ is acceptable to every college in $C^n$.

Here the value is the quadruple of the law of a student's first $t$ colleges, the law of the
profile of lists, the market induced by a profile, and regularity, which includes $|C^n| = n$, with
the properties above.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics), Section II.A: the random market, its two steps and the uniform case (p. 615), and
Definition 2 (p. 616). The laws of the steps, of a student's list and of the profile are derived
here from the steps and the independence across students. -/
def randomMarkets :
    {X : (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype C] [DecidableEq C],
          RandomMarket S C → ℕ → PMF (List C)) ×
        (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype S] [Fintype C] [DecidableEq C],
          RandomMarket S C → PMF (S → List C)) ×
        (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype C] [DecidableEq C],
          RandomMarket S C → (S → List C) → ResponsiveMarket S C) ×
        (∀ (S : ℕ+ → Type u) (C : ℕ+ → Type v) [∀ n, DecidableEq (S n)] [∀ n, Fintype (S n)]
          [∀ n, Fintype (C n)], ((n : ℕ+) → RandomMarket (S n) (C n)) → Prop) //
      (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype C] [DecidableEq C]
        (R : RandomMarket S C),
        X.1 R 0 = PMF.pure [] ∧
        (∀ t, X.1 R (t + 1) = (X.1 R t).bind fun l => (R.nextCollege l).map fun c => l ++ [c]) ∧
        (∀ l : List C, (∃ c, c ∉ l) → ∀ c, R.nextCollege l c =
          if c ∈ l then 0 else ∑' m : ℕ, (∑ d ∈ l.toFinset, R.dist d) ^ m * R.dist c) ∧
        (∀ l, X.1 R R.k l ≠ 0 → l.Nodup ∧ l.length = R.k) ∧
        ((∀ c, R.dist c = (Fintype.card C : ℝ≥0∞)⁻¹) → ∀ l l' : List C, l.Nodup →
          l.length = R.k → l'.Nodup → l'.length = R.k → X.1 R R.k l = X.1 R R.k l')) ∧
      (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype S] [Fintype C] [DecidableEq C]
        (R : RandomMarket S C) (f : S → List C), X.2.1 R f = ∏ s, X.1 R R.k (f s)) ∧
      (∀ {S : Type u} {C : Type v} [DecidableEq S] [Fintype C] [DecidableEq C]
        (R : RandomMarket S C) (f : S → List C),
        (X.2.2.1 R f).collegePrefs = R.market.collegePrefs ∧
        (X.2.2.1 R f).quota = R.market.quota ∧ (X.2.2.1 R f).setPrefs = R.market.setPrefs ∧
        (∀ s c, ((X.2.2.1 R f).studentPrefs s).lt (some c) none ↔ c ∈ f s) ∧
        ∀ s c c', c ∈ f s → c' ∈ f s →
          (((X.2.2.1 R f).studentPrefs s).lt (some c) (some c') ↔
            (f s).idxOf c < (f s).idxOf c')) ∧
      ∀ (S : ℕ+ → Type u) (C : ℕ+ → Type v) [∀ n, DecidableEq (S n)] [∀ n, Fintype (S n)]
        [∀ n, Fintype (C n)] (Γ : (n : ℕ+) → RandomMarket (S n) (C n)),
        X.2.2.2 S C Γ ↔ (∀ n, Fintype.card (C n) = n) ∧ ∃ k qbar : ℕ, 1 ≤ k ∧ 1 ≤ qbar ∧
          ∀ n, (Γ n).k = k ∧ (∀ c, (Γ n).market.quota c ≤ qbar) ∧
            Fintype.card (S n) ≤ qbar * n ∧
            ∀ c s, ((Γ n).market.collegePrefs c).lt (some s) none} :=
  ⟨(fun R => R.listLaw, fun R => R.profileLaw, fun R => R.inducedMarket,
      fun S C _ _ _ Γ => IsRegular S C Γ), by
    refine ⟨fun R => ⟨rfl, fun _ => rfl, fun l hl c => nextCollege_apply R l hl c,
      fun l hl => nodup_of_listLaw_ne_zero R R.k R.k_le_card l hl,
      fun hu l l' hl hlen hl' hlen' =>
        listLaw_eq_of_uniform R hu R.k R.k_le_card l l' hl hlen hl' hlen'⟩,
      fun _ _ => rfl, fun R f => ⟨rfl, rfl, rfl, fun s c => listPrefs_lt_none_iff (f s) c,
        fun s _ _ hc hc' => listPrefs_lt_iff (f s) hc hc'⟩, fun _ _ _ _ _ _ => Iff.rfl⟩⟩

end MathlibExt.GameTheory.Matching.CollegeAdmissions
