/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact bits from the order of binary Markov excursions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1 and Definition 6.1, pp. 167–168; §2.4.2, Definition 2.48, p. 35. Vadhan presents the pair
rule for independent flips with a common bias and defines deterministic extraction; the
hitting-time definition uses a probability threshold. The regenerative order rule, tie probability
and chain-specific calculations are proved here.
-/

@[expose] public section

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

namespace MathlibExt.Probability.ExcursionOrderExtraction

open Filter Topology

/-- **Finite Markov cylinder mass.** Given a current binary state and the sequence of next
states, multiply the time-homogeneous transition factors. The flip probabilities out of zero
and one are respectively $a$ and $b$; the empty path has unit mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, concerns visits of graph walks, not this arbitrary two-state
transition matrix or its path probabilities. -/
noncomputable def path (a b : ℝ) : Bool → List Bool → ℝ
  | _, [] => 1
  | s, t :: rest => (if s then (if t then 1-b else b) else (if t then a else 1-a)) * path a b t rest

/-- **Encode completed returns.** A nonnegative integer $k$ records the word of $k$ ones
followed by the first zero. Concatenate these words for any finite list of excursion lengths;
the initial zero is not counted as a transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 35, discusses graph walks. This return encoding is local. -/
def encode (ks : List ℕ) : List Bool := ks.flatMap fun k ↦ List.replicate k true ++ [false]

/-- **Decode complete excursions.** Count consecutive ones from the supplied initial counter,
emitting the count at each zero. A trailing incomplete run has not returned and is not emitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 35, gives random-walk context only. This parser is local. -/
def decode (s : ℕ) : List Bool → List ℕ
  | [] => []
  | false :: xs => s :: decode 0 xs
  | true :: xs => decode (s+1) xs

/-- **First-return weights.** With start state zero, $k=0$ means one self-loop, whereas $k+1$
ones require an entry transition, $k$ further ones and an exit. The number of actual transitions
for an excursion with $k$ ones is $k+1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, draws independent coin pairs, not the return lengths of a Markov chain. These
weights are verified from finite cylinders below. -/
noncomputable def weight (a b : ℝ) : ℕ → ℝ
  | 0 => 1-a
  | k+1 => a*b*(1-b)^k

/-- **Regeneration from actual paths.** For any finite excursion list and any binary suffix,
decoding recovers all prescribed counts, and the cylinder mass factors into the product of
the return weights and the mass of the suffix *started at zero*. Thus the product law comes
from the Markov transitions, not an iid assumption on the observed states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 35, gives graph-walk context. This return factorization and the extraction procedure
using it are proved here. -/
theorem regenerate (a b : ℝ) (ks : List ℕ) (z : List Bool) :
    decode 0 (encode ks ++ z) = ks ++ decode 0 z ∧
      path a b false (encode ks ++ z) = (ks.map (weight a b)).prod * path a b false z := by
  have parse (k s : ℕ) (u : List Bool) : decode s (List.replicate k true ++ false :: u) =
      (s+k) :: decode 0 u := by
    induction k generalizing s with
    | zero => simp [decode]
    | succ k ih => simp [List.replicate_succ,decode,ih,Nat.add_right_comm,Nat.add_assoc]
  have run (k : ℕ) (u : List Bool) : path a b true (List.replicate k true ++ false :: u) =
      (1-b)^k * b * path a b false u := by
    induction k with
    | zero => simp [path]
    | succ k ih => simp [List.replicate_succ,path,ih,pow_succ]; ring
  induction ks with
  | nil => simp [encode]
  | cons k l ih =>
    change decode 0 (_ ++ _) = _ ∧ path a b false (_ ++ _) = _
    simp only [encode,List.flatMap_cons,List.append_assoc,List.nil_append,List.cons_append] at ih ⊢
    rw [parse,zero_add,ih.1]; refine ⟨rfl,?_⟩
    cases k <;> simp [List.replicate_succ,path,weight,run,ih.2] <;> ring

private lemma nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    ∀ k, 0 ≤ weight a b k
  | 0 => sub_nonneg.mpr ha.2
  | k+1 => mul_nonneg (mul_nonneg ha.1 hb.1.le) (pow_nonneg (sub_nonneg.mpr hb.2) k)

/-- **Normalized law, mean excursion duration and tie mass.** For $0\le a\le1$ and $0<b\le1$,
each excursion completes almost surely. The range of $a$ ensures probabilistic meaning, not
the algebraic summation. Its mean duration in transitions is $1+a/b$. The sum
of squared masses (the probability of two equal completed lengths) is $(1-a)^2+a^2b/(2-b)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, gives a mean number of pairs for an iid coin. These normalization, duration and
collision formulas concern Markov excursions instead. -/
theorem law (a b : ℝ) (_ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    let w := weight a b
    HasSum w 1 ∧ HasSum (fun k : ℕ ↦ (k+1)*w k) (1+a/b) ∧
      HasSum (fun k ↦ w k ^ 2) ((1-a)^2+a^2*b/(2-b)) := by
  intro w; obtain ⟨hp,hb⟩ := hb
  have h0 : 0 ≤ 1-b := by linarith
  have h1 : 1-b < 1 := by linarith
  have hn : ‖1-b‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  have G := hasSum_geometric_of_lt_one h0 h1
  have G2 := hasSum_geometric_of_lt_one (sq_nonneg (1-b)) (show (1-b)^2 < 1 by nlinarith)
  have F := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have hden : 0 < 2-b := by linarith
  refine ⟨(hasSum_nat_add_iff' 1).mp ?_,(hasSum_nat_add_iff' 1).mp ?_,(hasSum_nat_add_iff' 1).mp ?_⟩
  · convert G.mul_left (a*b) using 1 <;> simp [w,weight]; field_simp
  · convert ((F.add (G.mul_left 2)).mul_left (a*b)) using 1
    · funext k; simp [w,weight]; ring
    · simp [w,weight]; field_simp; ring
  · convert G2.mul_left ((a*b)^2) using 1
    · funext k; simp [w,weight,mul_pow,← pow_mul, Nat.mul_comm k 2]
    · rw [show 1-(1-b)^2 = b*(2-b) by ring]; simp [w,weight]; field_simp

/-- **One pair's output.** Compare the two counts of ones (ordering them is equivalent to
ordering durations). A strict increase emits true, a decrease emits false, and equality retries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, skips equal pairs of iid bits. Comparing regenerated integer lengths rather than
raw bits is the new rule here. -/
def report (z : ℕ × ℕ) : Option Bool := if z.1 = z.2 then none else some (decide (z.1 < z.2))

/-- **Pair score.** For a real function $f$ of two return counts, the sum
$\sum_{(i,j)} w(i)\,w(j)\,f(i,j)$ over all pairs of nonnegative integers, with $w$ the
first-return weights `weight a b`. It is an expectation, namely the mean of $f$ over two
consecutive completed excursions started at zero (via the factorization `regenerate`), when
$0\le a\le1$ and $0<b\le1$ (so that $w$ sums to one, by `law`) and the family
$w(i)\,w(j)\,f(i,j)$ is summable. For a nonsummable family the value is $0$ (the convention of
Lean's `tsum`) and carries no expectation meaning. Indicators of a report and the sum of the two
durations are the instances evaluated in `pair`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, discusses independent bits. This average uses the integer-valued excursion law of
the binary Markov chain. -/
noncomputable def score (a b : ℝ) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∑' z : ℕ × ℕ, weight a b z.1 * weight a b z.2 * f z

private lemma pair_sum {f g : ℕ → ℝ} {c d : ℝ} (hf : HasSum f c) (hg : HasSum g d)
    (hn : 0 ≤ f) (hm : 0 ≤ g) : HasSum (fun z : ℕ × ℕ ↦ f z.1 * g z.2) (c*d) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hn hm)

/-- **Both orders, ties and pair cost.** Start a pair at zero with $0\le a\le1$, $0<b\le1$.
Each strict order has mass $(1-T)/2$, ties have mass $T$, and the mean number of transitions
for the two completed excursions is $2(1+a/b)$. The symmetry exchanges whole excursions,
not adjacent bits of the unrestarted chain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, gives equal probabilities to 01 and 10 for iid bits. The countable swap argument
and its Markov cost are derived here. -/
theorem pair (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    let T := (1-a)^2 + a^2*b/(2-b)
    let event := fun o ↦ score a b (fun z ↦ if report z = o then 1 else 0)
    event none = T ∧ (∀ bit, event (some bit) = (1-T)/2) ∧
      score a b (fun z ↦ (z.1+1 : ℝ)+(z.2+1)) = 2*(1+a/b) := by
  intro T event; let w := weight a b; let P (z : ℕ × ℕ) := w z.1 * w z.2
  obtain ⟨hw,hm,ht⟩ := law a b ha hb; have hn := nonneg ha hb
  have hP : HasSum P 1 := by simpa [P,w] using pair_sum hw hw hn hn
  let E (o : Option Bool) (z : ℕ × ℕ) := if report z = o then P z else 0
  have hE o : Summable (E o) := hP.summable.of_nonneg_of_le
    (fun z ↦ by dsimp [E,P,w]; split_ifs <;> first | exact mul_nonneg (hn _) (hn _) | rfl)
    (fun z ↦ by dsimp [E,P,w]; split_ifs <;> first | rfl | exact mul_nonneg (hn _) (hn _))
  have ev o : event o = ∑' z, E o z := by simp [event,score,E,P,w,mul_ite]
  have diag : event none = T := by
    rw [ev,(hE none).tsum_prod' (hE none).prod_factor]; apply Eq.trans _ ht.tsum_eq
    apply tsum_congr; intro i
    have he j : E none (i,j) = if j = i then w i ^ 2 else 0 := by
      by_cases h : j = i <;> simp_all [E,report,P,sq,eq_comm]
    simp_rw [he]; simp [w]
  have swap : event (some true) = event (some false) := by
    rw [ev,ev,← (Equiv.prodComm ℕ ℕ).tsum_eq (E (some false))]; apply tsum_congr; rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · simp [E,P,report,h,h.ne,h.ne',h.le,mul_comm]
    · simp [E,report]
    · simp [E,P,report,h,h.ne,h.ne',h.not_gt]
  have H : event none + event (some true) + event (some false) = 1 := by
    simp only [ev,← (hE _).tsum_add (hE _),← ((hE _).add (hE _)).tsum_add (hE _)]
    apply Eq.trans _ hP.tsum_eq; apply tsum_congr; intro z
    cases hz : report z with
    | none => simp [E,hz]
    | some v => cases v <;> simp [E,hz]
  refine ⟨diag, fun bit ↦ by cases bit <;> linarith, ?_⟩
  have hpos k : 0 ≤ ((k : ℕ)+1 : ℝ)*w k := mul_nonneg (by positivity) (hn k)
  have hc := (pair_sum hm hw hpos hn).add (pair_sum hw hm hn hpos)
  rw [score]; convert hc.tsum_eq using 1
  · apply tsum_congr; intro z; ring
  · ring

/-- **Stopped cylinder sum at a specified attempt.** After a prescribed list of completed
excursions, sum over exactly $j$ further tied pairs and then one scored pair. The pairs are
fresh: the first new pair is made of the two completed excursions right after the past, and no
excursion of the past is paired with a new one. Each summand is $f$ of the scored pair times the
actual Markov mass, started at zero, of the whole encoded path, including the prescribed past.
Each sum is a `tsum`, hence $0$ for a nonsummable family.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, skips iid equal pairs. This stopped cylinder sum is for excursions of a two-state
chain and retains the transition costs of all reached pairs. -/
noncomputable def reached (a b : ℝ) (f : ℕ × ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, past => ∑' z : ℕ × ℕ, path a b false (encode (past ++ [z.1,z.2])) * f z
  | j+1, past => ∑' k : ℕ, reached a b f j (past ++ [k,k])

private lemma factor (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Ioc 0 1)
    (f : ℕ × ℕ → ℝ) (j : ℕ) (past : List ℕ) : reached a b f j past =
      (past.map (weight a b)).prod * ((1-a)^2+a^2*b/(2-b))^j * score a b f := by
  induction j generalizing past with
  | zero =>
    simp only [reached,pow_zero,mul_one,score,← tsum_mul_left]; apply tsum_congr; intro z
    have H := (regenerate a b (past ++ [z.1,z.2]) []).2
    simp only [List.append_nil,path,mul_one,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil] at H; rw [H]; ring
  | succ j ih =>
    simp only [reached,ih,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,
      List.prod_nil,mul_one,← sq,tsum_mul_right,tsum_mul_left,(law a b ha hb).2.2.tsum_eq]; ring

/-- **Retry until a strict order: fairness, termination and transition cost.** Suppose
$0<a\le1$, $0<b\le1$, and $a+b<2$ (so the deterministic alternating chain is excluded), and
let $T=(1-a)^2+a^2b/(2-b)$; then $0\le T<1$. The statements below are about the cylinder sums
`reached`, in which pairing restarts with a fresh pair right after a finite past of completed
returns; they say nothing about an extractor that pairs an unpaired excursion of the past with
a later one. For every such past of mass $m$ (its path mass started at zero), the mass of paths
that reach fresh trial $j$ (numbered from zero) is $mT^j$, which tends to zero, and the
first-success cylinders for each bit sum over $j$ to $m/2$. With the empty past, the durations
of both excursions of each reached pair, summed over $j$, give $2(1+a/b)/(1-T)$ transitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 167–168, gives an iid-bit pairing example and a definition of deterministic
extraction. The recurrent-chain termination, fairness and cost here are local. -/
theorem retry (a b : ℝ) (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) (hnd : a + b < 2) :
    let T := (1-a)^2+a^2*b/(2-b)
    0 ≤ T ∧ T < 1 ∧ (∀ past, let m := path a b false (encode past)
      (∀ j, reached a b (fun _ ↦ 1) j past = m*T^j) ∧
      Tendsto (fun j ↦ reached a b (fun _ ↦ 1) j past) atTop (𝓝 0) ∧
      ∀ bit : Bool, HasSum (fun j ↦ reached a b (fun z ↦ if report z = some bit then 1 else 0)
        j past) (m/2)) ∧
      HasSum (fun j ↦ reached a b (fun z ↦ (z.1+1 : ℝ)+(z.2+1)) j []) (2*(1+a/b)/(1-T)) := by
  intro T; have ha' : a ∈ Set.Icc 0 1 := ⟨ha.1.le,ha.2⟩
  have hden : 0 < 2-b := by linarith [hb.2]
  have hT : 0 ≤ T := by dsimp [T]; positivity [hb.1]
  have hT' : T < 1 := by
    have he : 1-T = 2*a*(2-b-a)/(2-b) := by dsimp [T]; field_simp; ring
    have h := div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha.1)
      (by linarith : 0 < 2-b-a)) hden
    linarith
  have hgeom := hasSum_geometric_of_lt_one hT hT'
  obtain ⟨_,hbit,hcost⟩ := pair a b ha' hb
  have htot : score a b (fun _ ↦ 1) = 1 := by
    have h := (law a b ha' hb).1; have hn := nonneg ha' hb
    simpa [score] using (pair_sum h h hn hn).tsum_eq
  refine ⟨hT,hT',?_,?_⟩
  · intro past m; have hpath : m = (past.map (weight a b)).prod := by
      simpa [m,path] using (regenerate a b past []).2
    have hr j : reached a b (fun _ ↦ 1) j past = m*T^j := by
      rw [factor a b ha' hb, htot,hpath,mul_one]
    refine ⟨hr,?_,?_⟩
    · simp_rw [hr]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hT hT').const_mul m
    · intro bit
      have he : score a b (fun z ↦ if report z = some bit then 1 else 0) = (1-T)/2 := hbit bit
      convert (hgeom.mul_left m).mul_right ((1-T)/2) using 1
      · funext j; rw [factor a b ha' hb, he,hpath]
      · field_simp
  · convert hgeom.mul_right (2*(1+a/b)) using 1
    · funext j; rw [factor a b ha' hb, hcost]; simp [T]
    · ring

/-- **Unique decomposition of every finite observed word.** Starting at zero, any binary
arrival word is uniquely a list of completed returns followed by a (possibly empty) trailing
run of ones. In particular no finite first-return cylinder is missing or counted twice in the
comparison of completed excursions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, motivates visit questions only. This finite-word decomposition
establishes the indexing of return cylinders used here. -/
theorem decomposition (xs : List Bool) :
    ∃! ku : List ℕ × ℕ, xs = encode ku.1 ++ List.replicate ku.2 true := by
  have ex (z : List Bool) (s : ℕ) : ∃ u, List.replicate s true ++ z =
      encode (decode s z) ++ List.replicate u true := by
    induction z generalizing s with
    | nil => exact ⟨s,by simp [encode,decode]⟩
    | cons v z ih =>
      cases v
      · obtain ⟨u,hu⟩ := ih 0; refine ⟨u,?_⟩
        simpa [decode,encode,List.append_assoc] using
          congrArg (List.replicate s true ++ false :: ·) hu
      · simpa [List.replicate_succ' (n := s),List.append_assoc,decode] using ih (s+1)
  have dec (s u : ℕ) : decode s (List.replicate u true) = [] := by
    induction u generalizing s with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ,decode] using ih (s+1)
  obtain ⟨u,hu⟩ := ex xs 0; simp only [List.replicate_zero,List.nil_append] at hu
  refine ⟨(decode 0 xs,u),hu,?_⟩; rintro ⟨ks,v⟩ hv
  have hk : decode 0 xs = ks := by
    rw [hv,(regenerate 0 0 ks _).1,dec,List.append_nil]
  have eqv := hv.symm.trans hu; simp only [hk] at eqv
  apply Prod.ext hk.symm; simpa using congrArg List.length eqv

end MathlibExt.Probability.ExcursionOrderExtraction
