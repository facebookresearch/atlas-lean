/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Set.Card

/-!
# Records of attachments in a recursive Kingman tree

Keep the label of the older edge at every binary merger. Edge 1 persists forever;
edge `j ≥ 2` persists from height zero to its own attachment. A new edge runs a fresh
rate-one clock against each older edge. It attaches at the first clock to ring while its
edge is still present. Thus a realized finite tree determines the next attachment using
only a fresh row of clocks, not any information about future records.

See Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, ALEA 21 (2024), 725–739, doi:10.30757/ALEA.v21-28;
arXiv:2310.14882v3, (2.1), (3.2) and Theorems 1–2. Labels and ranks below are the paper's
actual integers; the sequence of lengths starts at label 2 and the sequence of records at
record 1. Both sequence arguments are indexed from zero in Lean.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords

/-- The coordinates `(n, j)` are clocks for the new label `n` against the older label `j`. -/
abbrev Clocks := ℕ × ℕ → ℝ

/-- The clock rate is the Kingman binary merger rate of a specified pair. -/
def pairRate : ℝ :=
  MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate
    (Measure.dirac 0) 2 2

theorem pairRate_eq_one : pairRate = 1 := by
  simp [pairRate,
    MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate_dirac_zero]

instance : IsProbabilityMeasure (expMeasure pairRate) :=
  isProbabilityMeasure_expMeasure (pairRate_eq_one ▸ zero_lt_one)

/-- The product law of independent exponential clocks of rate `pairRate = 1`.
Coordinate $(n,j)$ times the clock for new label $n$ against older label $j$;
only coordinates with $1\le j<n$ are used by the recursive tree. -/
def treeMeasure : Measure Clocks := Measure.infinitePi fun _ => expMeasure pairRate

instance : IsProbabilityMeasure treeMeasure := by unfold treeMeasure; infer_instance

/-- Compete the permanent edge (label 1) with the finite edges `(label, height)`.
A clock which rings at or above the top of a finite edge cannot attach to it. The
output is the older edge chosen and the height of the attachment, in that order. -/
def chooseEdge (clock : ℕ → ℝ) : List (ℕ × ℝ) → ℕ × ℝ
  | [] => (1, clock 1)
  | (j, h) :: es =>
    let best := chooseEdge clock es
    if clock j < h ∧ clock j < best.2 then (j, clock j) else best

/-- For fixed older edges the new length exceeds or equals `t` precisely when every clock
survives the part of its edge below `t`. This includes the permanent edge. -/
theorem le_chooseEdge_iff (clock : ℕ → ℝ) (es : List (ℕ × ℝ)) (t : ℝ) :
    t ≤ (chooseEdge clock es).2 ↔ t ≤ clock 1 ∧ ∀ e ∈ es, min t e.2 ≤ clock e.1 := by
  induction es with
  | nil => simp [chooseEdge]
  | cons e es ih =>
    obtain ⟨j, h⟩ := e
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← and_left_comm, ← ih, min_le_iff]
    simp only [chooseEdge]
    split_ifs with hc
    · exact ⟨fun ht => ⟨Or.inl ht, ht.trans hc.2.le⟩, fun h' => h'.1.resolve_right hc.1.not_ge⟩
    · constructor
      · intro ht
        exact ⟨or_iff_not_imp_right.mpr (fun hh => ht.trans (not_lt.mp (fun hb =>
          hc ⟨lt_of_not_ge hh, hb⟩))), ht⟩
      · exact And.right

/-- The finite edges after `n` insertions, newest first. The list contains the actual
labels `n + 1, …, 2`; the infinite edge at label 1 is implicit. -/
def olderEdges (ω : Clocks) : ℕ → List (ℕ × ℝ)
  | 0 => []
  | n + 1 =>
    let es := olderEdges ω n
    (n + 2, (chooseEdge (fun j => ω (n + 2, j)) es).2) :: es

/-- Attachment of label `n+2` to the tree on the preceding labels. Its second component
is `L_{n+2}`, not the external branch length after subsequent insertions. -/
def attachment (ω : Clocks) (n : ℕ) : ℕ × ℝ :=
  chooseEdge (fun j => ω (n + 2, j)) (olderEdges ω n)

/-- In the finite prefix the edges have precisely the labels `n+1, …, 2`. -/
theorem olderEdges_labels (ω : Clocks) (n : ℕ) :
    (olderEdges ω n).map Prod.fst = ((List.range n).map (· + 2)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp [olderEdges, List.range_succ, ih]

/-- The least index of a maximum on `k, k+1, …`, with default `k` on a tail without a
maximum. For the random lengths, `provisional_lengths_regular` states almost-sure attainment. -/
def suffixPeak (L : ℕ → ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, k ≤ m ∧ ∀ j, k ≤ j → L j ≤ L m then Nat.find h else k

theorem suffixPeak_spec {L : ℕ → ℝ} {k m : ℕ} (hm : k ≤ m)
    (hmax : ∀ j, k ≤ j → L j ≤ L m) :
    k ≤ suffixPeak L k ∧ ∀ j, k ≤ j → L j ≤ L (suffixPeak L k) := by
  classical
  have h : ∃ a, k ≤ a ∧ ∀ j, k ≤ j → L j ≤ L a := ⟨m, hm, hmax⟩
  simpa only [suffixPeak, dite_eq_left h] using Nat.find_spec h

theorem suffixPeak_eq_of_unique {L : ℕ → ℝ} {k m : ℕ} (hm : k ≤ m)
    (hmax : ∀ j, k ≤ j → j ≠ m → L j < L m) : suffixPeak L k = m := by
  have h := suffixPeak_spec hm (fun j hj => by
    by_cases e : j = m
    · simp [e]
    · exact (hmax j hj e).le)
  exact by_contra fun e => (hmax _ h.1 e).not_ge (h.2 m hm)

/-- `peakIndex L i` is the zero-based position of record $i+1$; position $p$ represents
label $p+2$. Start the first search at position $0$. After selecting position $p$, start
the next search at $p+1$. On each such suffix choose the least position attaining its
maximum (the first in a tie). If no position attains a maximum, return the starting
position of that search instead.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, the successive maxima in (3.2). -/
def peakIndex (L : ℕ → ℝ) : ℕ → ℕ
  | 0 => suffixPeak L 0
  | i + 1 => suffixPeak L (peakIndex L i + 1)

/-- For lengths `L j` indexed from zero (label $j+2$), `recordOf L i` is the pair
$(R_{i+1},A_{i+1})$. Find the least maximizer on the whole sequence, then repeatedly
on the suffix strictly after the previous choice; if a maximum is not attained, choose
the first index of that suffix instead. For the $(i+1)$st selected index $p$, the pair is

$$
\left(1+\#\{j<p:L(j)>L(p)\},\ p+2\right).
$$

Only strictly longer earlier entries contribute, not ties. When the suffix maximum is
attained, no later length is larger, so this prefix count plus one is the global rank.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, record labels and global ranks in (3.2). -/
def recordOf (L : ℕ → ℝ) (i : ℕ) : ℕ × ℕ :=
  let p := peakIndex L i
  (1 + ((Finset.range p).filter (fun j => L p < L j)).card, p + 2)

/-- Even before applying a probabilistic law, there are at most `p` strictly longer
entries before zero-based index `p`. Thus every record lies strictly above the diagonal
in the arrival coordinate. -/
theorem rank_lt_arrival (L : ℕ → ℝ) (i : ℕ) : (recordOf L i).1 < (recordOf L i).2 := by
  let p := peakIndex L i
  have h := Finset.card_filter_le (s := Finset.range p) (fun j => L p < L j)
  simp only [Finset.card_range] at h
  change 1 + ((Finset.range p).filter (fun j => L p < L j)).card < p + 2
  omega

/-- `record i ω` is $(R_{i+1},A_{i+1})$ for the lengths of the recursively attached edges:
$L_{n+2}$ is `(attachment ω n).2`. First search all labels starting at $2$, then search
strictly after the previous record label. At each step choose the least label attaining
the largest length on that suffix; if there is no maximum, use the suffix's first label
as a fallback. The second component is the chosen label. The first is one plus the number
of earlier labels with strictly longer lengths; for an attained maximum this is the rank
among all provisional lengths.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
Definition 1 and (3.2). -/
def record (i : ℕ) (ω : Clocks) : ℕ × ℕ := recordOf (fun n => (attachment ω n).2) i

/-- If the record is an attained suffix maximum, its prefix count is its rank among
*all* lengths, not just among the labels examined so far. -/
theorem record_rank_eq_global (L : ℕ → ℝ) (i : ℕ)
    (h : ∀ j, peakIndex L i ≤ j → L j ≤ L (peakIndex L i)) :
    (recordOf L i).1 = 1 + {j | L (peakIndex L i) < L j}.ncard := by
  let p := peakIndex L i
  have he : {j | L p < L j} = ↑((Finset.range p).filter fun j => L p < L j) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hj => ⟨lt_of_not_ge (fun hp => (h j hp).not_gt hj), hj⟩, And.right⟩
  change 1 + _ = 1 + {j | L p < L j}.ncard
  rw [he, Set.ncard_coe_finset]

/-- At a record state $1\le r<a$, the rank-increment survival at threshold $x$
is $1$ at $x=0$, zero for $x>a-r$, and for $1\le x\le a-r$ it is the binomial ratio

$$
\binom{2a-1}{a-r-x}\big/\binom{2a-1}{a-r-1}.
$$

Here a survival value is the probability of an increment *at least* $x$, not exactly $x$. -/
def rankTail (r a x : ℕ) : ℝ :=
  if x = 0 then 1 else if a - r < x then 0 else
    (((2 * a - 1).choose (a - r - x) : ℕ) : ℝ) / (2 * a - 1).choose (a - r - 1)

/-- Arrival-increment survival at threshold $y$, given the old arrival $a$ and the **new**
rank $r'$. It is $1$ at $y=0$ and $(a+r')/(a+r'+y-1)$ for $y\ge 1$. -/
def arrivalTail (a r' y : ℕ) : ℝ :=
  if y = 0 then 1 else (a + (r' : ℝ)) / (a + (r' : ℝ) + y - 1)

/-- For natural $a,r',y$ with $a\ge 1$ and $y\ge 1$, the difference
`arrivalTail a r' y - arrivalTail a r' (y + 1)` is

$$
\frac{a+r'}{(a+r'+y-1)(a+r'+y)}.
$$

This is an algebraic identity for adjacent tail values; it does not identify a kernel. -/
theorem arrivalTail_sub_succ {a r' y : ℕ} (ha : 0 < a) (hy : 0 < y) :
    arrivalTail a r' y - arrivalTail a r' (y + 1) =
      (a + (r' : ℝ)) / ((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hr : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have h₁ : 0 < a + (r' : ℝ) + y - 1 := by linarith
  have h₂ : 0 < a + (r' : ℝ) + y := by positivity
  simp only [arrivalTail, Nat.ne_of_gt hy, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add,
    Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  field_simp [h₁.ne', h₂.ne']
  ring

/-- If `z k` is source record $(R_{k+1},A_{k+1})$, then at window $n$ and zero-based
coordinate $j$, put $i=j+1$. The rescaled pair of Theorem 2 is

$$
\left(R_{n+1+i}^{\,2}/A_{n+1+i},\ A_{n+i}/A_{n+1+i}\right).
$$

Both fractions use the later arrival as their denominator.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, definition of the rescaled process preceding Theorem 2. -/
def rescale (z : ℕ → ℕ × ℕ) (n j : ℕ) : ℝ × ℝ :=
  let later := z (n + j + 1)
  ((later.1 : ℝ) ^ 2 / later.2, ((z (n + j)).2 : ℝ) / later.2)

/-- Law of the independent input coordinates for the limit recursion. On the left,
coordinate zero is the initial exponential and the remaining coordinates are the fresh
exponential innovations. On the right are the uniform multipliers, starting with `η₁`. -/
def inputLaw : ℕ ⊕ ℕ → Measure ℝ
  | .inl _ => expMeasure 1
  | .inr _ => volume.restrict (Set.Ioo 0 1)

instance (j : ℕ ⊕ ℕ) : IsProbabilityMeasure (inputLaw j) := by
  cases j with
  | inl => exact isProbabilityMeasure_expMeasure zero_lt_one
  | inr => exact ⟨by simp [inputLaw, Real.volume_Ioo]⟩

/-- Product law of the input coordinates (not of the two output coordinates). -/
def limitMeasure : Measure ((ℕ ⊕ ℕ) → ℝ) := Measure.infinitePi inputLaw

instance : IsProbabilityMeasure limitMeasure := by unfold limitMeasure; infer_instance

theorem input_hasLaw (i : ℕ ⊕ ℕ) : HasLaw (fun ω => ω i) (inputLaw i) limitMeasure :=
  (measurePreserving_eval_infinitePi inputLaw i).hasLaw

theorem inputs_independent : iIndepFun (fun i (ω : (ℕ ⊕ ℕ) → ℝ) => ω i) limitMeasure :=
  iIndepFun_infinitePi (P := inputLaw) (X := fun _ x => x) (fun _ => measurable_id)

/-- `xi u k` is $\xi_k$. Start with $\xi_0$ equal to `u (.inl 0)`. For $k\ge 0$ set

$$
\xi_{k+1}=(\xi_k+X_{k+1})\eta_{k+1},
$$

where $X_{k+1}$ is `u (.inl (k + 1))` and $\eta_{k+1}$ is `u (.inr k)`. Under
`limitMeasure` these inputs and the initial value are jointly independent: $\xi_0$ and
the innovations $X_{k+1}$ have rate-one exponential law, and the multipliers $\eta_{k+1}$
are uniform on $(0,1)$. The multiplier in this update is also the second component of
the output pair $(\xi_{k+1},\eta_{k+1})$.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, (3.6) with the initial law of Theorem 2. -/
def xi (u : (ℕ ⊕ ℕ) → ℝ) : ℕ → ℝ
  | 0 => u (.inl 0)
  | k + 1 => (xi u k + u (.inl (k + 1))) * u (.inr k)

/-- Coordinate `j` is the pair `(ξ_{j+1}, η_{j+1})`. -/
def limitPair (j : ℕ) (u : (ℕ ⊕ ℕ) → ℝ) : ℝ × ℝ := (xi u (j + 1), u (.inr j))

/-- The joint Lebesgue density at $(s,t)$ of the stationary output pair is
$(s/t^2)\exp(-s/t)$ for $s\ge 0$ and $0<t<1$, and zero elsewhere. -/
def pairDensity (p : ℝ × ℝ) : ENNReal :=
  if 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 then
    ENNReal.ofReal (p.1 / p.2 ^ 2 * Real.exp (-p.1 / p.2)) else 0

/-- The total length of the part of the older tree below `t ≥ 0`, given its finite edges.
The permanent edge contributes `t`. This is the integral of the block count up to `t`. -/
def exposure (es : List (ℕ × ℝ)) (t : ℝ) : ℝ := t + (es.map fun e => min t e.2).sum

/-- Edge `j` is live at `t` if it is the permanent edge (label 1) or the list contains
`(j, h)` with `t < h`. A finite edge is no longer available at its own height. -/
def IsLive (es : List (ℕ × ℝ)) (j : ℕ) (t : ℝ) : Prop :=
  j = 1 ∨ ∃ h, (j, h) ∈ es ∧ t < h

/-- The density for hitting one specified label at time $t$ is
$\exp(-\operatorname{exposure}(es,t))$ if $t\ge 0$ and the edge is live, and zero otherwise.
This is a per-edge density: it has no factor counting the other live edges. -/
def edgeDensity (es : List (ℕ × ℝ)) (j : ℕ) (t : ℝ) : ENNReal := by
  classical
  exact if 0 ≤ t ∧ IsLive es j t then ENNReal.ofReal (Real.exp (-exposure es t)) else 0

/-- If the permanent edge's clock rings no later than any finite-edge clock, it is
selected regardless of the older heights. This includes ties in the totalized model. -/
theorem chooseEdge_permanent (clock : ℕ → ℝ) (es : List (ℕ × ℝ))
    (h : ∀ e ∈ es, clock 1 ≤ clock e.1) : chooseEdge clock es = (1, clock 1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, a⟩ := e
    have hj := h (j, a) (List.mem_cons_self ..)
    simp [chooseEdge, ih (fun e he => h e (List.mem_cons_of_mem _ he)), not_lt.mpr hj]

private theorem clock_tail (ij : ℕ × ℕ) {t : ℝ} (ht : 0 ≤ t) :
    treeMeasure.real {ω | t ≤ ω ij} = Real.exp (-t) := by
  have law : HasLaw (fun ω : Clocks => ω ij) (expMeasure 1) treeMeasure := by
    rw [← pairRate_eq_one]
    exact (measurePreserving_eval_infinitePi (fun _ => expMeasure pairRate) ij).hasLaw
  have := isProbabilityMeasure_expMeasure (zero_lt_one : (0 : ℝ) < 1)
  have hnull : (expMeasure 1) {t} = 0 := by
    simp [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton _)]
  rw [law.measureReal_eq (p := fun x => t ≤ x) measurableSet_Ici]
  change (expMeasure 1).real (Set.Ici t) = _
  rw [← measureReal_congr (Ioi_ae_eq_Ici' hnull), ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
  simp [ht]

private theorem row_survival (n : ℕ) (bs : List (ℕ × ℝ)) (hd : (bs.map Prod.fst).Nodup)
    (hp : ∀ b ∈ bs, 0 ≤ b.2) :
    treeMeasure.real {ω | ∀ b ∈ bs, b.2 ≤ ω (n, b.1)} = Real.exp (-(bs.map Prod.snd).sum) := by
  classical
  let label (i : Fin bs.length) := bs[i.val].1
  let t (i : Fin bs.length) := bs[i.val].2
  have inj : Function.Injective (fun i : Fin bs.length => (n, label i)) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg Prod.snd hij
    apply (hd.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa [label] using h
  have hind : iIndepFun (fun (ij : ℕ × ℕ) (ω : Clocks) => ω ij) treeMeasure :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hprod := (hind.precomp inj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => Set.Ici (t i)) (fun _ _ => measurableSet_Ici)
  have he : {ω : Clocks | ∀ b ∈ bs, b.2 ≤ ω (n, b.1)} =
      ⋂ i : Fin bs.length, {ω | t i ≤ ω (n, label i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · exact fun h i => h _ (List.getElem_mem _)
    · intro h b hb
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact h i
  rw [he, measureReal_def]
  simp only [Finset.mem_univ, Set.iInter_true] at hprod
  change treeMeasure (⋂ i, {ω | t i ≤ ω (n, label i)}) =
    ∏ i, treeMeasure {ω | t i ≤ ω (n, label i)} at hprod
  rw [hprod, ENNReal.toReal_prod]
  change (∏ i : Fin bs.length, treeMeasure.real {ω | t i ≤ ω (n, label i)}) = _
  have heval (i : Fin bs.length) : treeMeasure.real {ω | t i ≤ ω (n, label i)} =
      Real.exp (-t i) := clock_tail _ (hp _ (List.getElem_mem _))
  simp_rw [heval]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  simp [t]

/-- Fix an older tree with distinct finite edge labels at least $2$ and nonnegative heights.
For $t\ge 0$ the probability that a fresh clock row attaches at height at least $t$ is
$\exp(-\operatorname{exposure}(es,t))$, the fixed-tree form of the conditional survival law.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§2, (2.1). -/
theorem attachment_survival (es : List (ℕ × ℝ)) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hd : (es.map Prod.fst).Nodup) (hv : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 ≤ e.2) :
    treeMeasure.real {ω | t ≤ (chooseEdge (fun j => ω (n, j)) es).2} =
      Real.exp (-exposure es t) := by
  let bs := (1, t) :: es.map (fun e => (e.1, min t e.2))
  have hd' : (bs.map Prod.fst).Nodup := by
    suffices ∀ x : ℝ, (1, x) ∉ es by simpa [bs, List.map_map, Function.comp_def, hd]
    intro x hx
    have := (hv (1, x) hx).1
    omega
  have hp : ∀ b ∈ bs, 0 ≤ b.2 := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact le_min ht (hv e he).2
  have eq : {ω : Clocks | t ≤ (chooseEdge (fun j => ω (n, j)) es).2} =
      {ω | ∀ b ∈ bs, b.2 ≤ ω (n, b.1)} := by
    ext ω
    rw [Set.mem_ofPred_eq, le_chooseEdge_iff]
    constructor
    · intro h b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
        exact h.2 e he
    · exact fun h => ⟨h _ (List.mem_cons_self ..), fun e he =>
        h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he))⟩
  rw [eq, row_survival _ _ hd' hp]
  simp [exposure, bs, List.map_map, Function.comp_def]

/-- Number of blocks as a real-valued rate: one permanent edge and a unit for each
finite edge still present strictly below its attachment. -/
def blockCount : List (ℕ × ℝ) → ℝ → ℝ
  | [], _ => 1
  | e :: es, s => (Set.Iio e.2).indicator (fun _ => (1 : ℝ)) s + blockCount es s

private theorem blockCount_integrable (es : List (ℕ × ℝ)) (t : ℝ) :
    IntegrableOn (blockCount es) (Set.Ioc 0 t) := by
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 t) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  induction es with
  | nil => exact hc
  | cons e es ih => exact (hc.indicator measurableSet_Iio).add ih

/-- For $t\ge 0$ and any list of finite edges of nonnegative heights, the integral of
`blockCount es` from $0$ to $t$ equals `exposure es t`. Each entry contributes the minimum
of $t$ and its height; the permanent edge contributes $t$. No label conditions are needed. -/
theorem integral_blockCount (es : List (ℕ × ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ e ∈ es, 0 ≤ e.2) : ∫ s in (0 : ℝ)..t, blockCount es s = exposure es t := by
  rw [intervalIntegral.integral_of_le ht]
  induction es with
  | nil => simp [blockCount, exposure, Real.volume_real_Ioc_of_le ht]
  | cons e es ih =>
    have hh' := hh e (List.mem_cons_self ..)
    have ih' := ih (fun _ he => hh _ (List.mem_cons_of_mem _ he))
    change ∫ s in Set.Ioc 0 t, ((Set.Iio e.2).indicator (fun _ => (1 : ℝ)) s + blockCount es s) = _
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 t) := blockCount_integrable [] t
    rw [integral_add (hc.indicator measurableSet_Iio) (blockCount_integrable es t),
      setIntegral_indicator measurableSet_Iio, setIntegral_const, ih']
    have heq : (volume : Measure ℝ).real (Set.Ioc 0 t ∩ Set.Iio e.2) = min t e.2 := by
      rcases lt_or_ge t e.2 with h | h
      · have hs : Set.Ioc 0 t ⊆ Set.Iio e.2 := fun _ hx => lt_of_le_of_lt hx.2 h
        simp [Set.inter_eq_left.mpr hs, Real.volume_real_Ioc_of_le ht, min_eq_left h.le]
      · have hs : Set.Ioc 0 t ∩ Set.Iio e.2 = Set.Ioo 0 e.2 := by
          ext x
          exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.le.trans h⟩, hx.2⟩⟩
        simp [hs, Real.volume_real_Ioo_of_le hh', min_eq_right h]
    rw [heq]
    simp [exposure, add_left_comm]

end Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords
