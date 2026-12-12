/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
public import MathlibExt.InformationTheory.PrefixFree
public import MathlibExt.Probability.BernoulliProductTail
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

/-!
# Zero-error Bernoulli compression with an escape bit

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1)–(2), p. 130, asks for zero-error compression
with eventual mean at most $nH_2(p+\varepsilon)$ and hints at a typical/atypical split. Here a
tagged prefix code is analyzed; the printed entropy target is obtained on the increasing
branch, with an entropy-plus-slack result at the fair endpoint.
-/

public section

namespace InformationTheory.BernoulliEscape

open Real Finset Filter Topology MeasureTheory
open MathlibExt.Probability.BernoulliProductTail
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval

private abbrev W (n : ℕ) := Fin n → Bool

/-- **Weight-threshold dictionary.**
For binary block length $n$ and natural radius $r$, take the closed Hamming ball around the
all-false word. It contains precisely the blocks with at most $r$ ones, including the center.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10, p. 130, suggests separating typical and
atypical strings. The particular Hamming-ball dictionary is chosen here. -/
@[expose] def dictionary (n r : ℕ) : Finset (Fin n → Bool) := Hamming.ball (fun _ ↦ false) r

/-- **Membership by the number of ones.**
A binary word $x$ of length $n$ uses the short dictionary at radius $r$ exactly when the
number of true coordinates of $x$ is at most $r$. Under iid Bernoulli inputs, the complement
is therefore the ordinary upper tail of a binomial count.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10, p. 130, suggests a typical-string split.
Identifying this dictionary’s complement with the upper weight tail is a consequence of the
cutoff chosen here. -/
theorem mem_dictionary {n r : ℕ} (x : Fin n → Bool) :
    x ∈ dictionary n r ↔ (univ.filter fun i ↦ x i = true).card ≤ r := by
  rw [dictionary, Hamming.mem_ball]
  change (univ.filter fun i ↦ false ≠ x i).card ≤ r ↔ _
  have h : (univ.filter fun i ↦ false ≠ x i) = univ.filter (fun i ↦ x i = true) :=
    filter_congr (fun i _ ↦ by cases x i <;> decide)
  rw [h]

/-- **Index width for the short branch.**
With dictionary size $V$ at block length $n$ and radius $r$, use the natural ceiling logarithm
$\lceil\log_2 V\rceil$. A singleton dictionary uses no index bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10, p. 130, asks for an encoder but specifies no
index width. Ceiling-logarithmic indexing, including width zero for a singleton, is chosen
here. -/
abbrev width (n r : ℕ) := Nat.clog 2 (dictionary n r).card

private def bits (k : ℕ) : W k ≃ Fin (2 ^ k) :=
  ((Equiv.refl (Fin k)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

private def dictIndex (n r : ℕ) : dictionary n r ≃ Fin (dictionary n r).card :=
  let f := (bits n).toEmbedding
  let S := dictionary n r
  let e : S ≃ (S.map f) := (bits n).subtypeEquiv (fun x ↦ by
    change x ∈ S ↔ f x ∈ S.map f; simp)
  e.trans ((S.map f).orderIsoOfFin (card_map f)).symm.toEquiv

private def embed (n r : ℕ) (x : dictionary n r) : W (width n r) :=
  (bits _).symm ((dictIndex n r x).castLE (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- **Tagged binary encoder.**
For an $n$-bit word $x$ and threshold $r$, output false followed by the fixed-width dictionary
index when $x$ is inside the ball. Otherwise output true followed by its $n$ original bits.
Rank the dictionary entries by their binary integer addresses, in increasing order.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10, p. 130, hints at separating typical and
atypical inputs. The one-bit tag, ordered dictionary rank and raw escape payload are the
specific construction here. -/
def encode {n : ℕ} (r : ℕ) (x : Fin n → Bool) : List Bool :=
  if h : x ∈ dictionary n r then false :: List.ofFn (embed n r ⟨x, h⟩) else true :: List.ofFn x

private def unpack (k : ℕ) (s : List Bool) (h : s.length = k) : W k := fun i ↦ s[i.val]'(h ▸ i.isLt)

/-- **Total decoder with a raw escape branch.**
Fix the length $n$ and threshold $r$. Read the tag, check the corresponding payload width,
and recover the raw word or the indexed dictionary entry. If a width or index is invalid,
return the all-false word; the inverse theorem concerns all encoded inputs, not malformed lists.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130, asks for decoding of every encoded
input. The width checks and default on malformed payloads are conventions of this decoder. -/
def decode (n r : ℕ) : List Bool → Fin n → Bool
  | [] => fun _ ↦ false
  | true :: s => if h : s.length = n then unpack n s h else fun _ ↦ false
  | false :: s => if h : s.length = width n r then
      let i := bits _ (unpack _ s h)
      if hi : i.val < (dictionary n r).card then ((dictIndex n r).symm ⟨i.val, hi⟩).val
      else fun _ ↦ false
    else fun _ ↦ false

private lemma unpack_ofFn {k : ℕ} (x : W k) (h : (List.ofFn x).length = k) :
    unpack k (List.ofFn x) h = x := by funext i; simp [unpack]

/-- **Decoding is exact on every input.**
For all block lengths, thresholds and binary input words, both the indexed and escape
branches decode back to the input. No probability or typicality condition is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130. -/
theorem decode_encode {n : ℕ} (r : ℕ) (x : Fin n → Bool) : decode n r (encode r x) = x := by
  by_cases h : x ∈ dictionary n r
  · simp only [encode, h, dite_true, decode, List.length_ofFn, unpack_ofFn, embed,
      Equiv.apply_symm_apply]
    split
    · exact congrArg Subtype.val ((dictIndex n r).symm_apply_apply ⟨x, h⟩)
    · exact False.elim (by rename_i hn; exact hn ((dictIndex n r ⟨x, h⟩).isLt))
  · simp [encode, h, decode, unpack_ofFn]

/-- **The tagged encoder is prefix-free.**
For each fixed $n,r$, no distinct $n$-bit inputs produce comparable codewords in prefix order.
Different branches have different first bits, and within each branch the payloads have equal
length. This remains true when the dictionary is a singleton or contains every word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130, requires exact decoding of each
encoded block, not prefix-freeness. Prefix-freeness is an additional property proved for this
tagged construction. -/
theorem prefix_free (n r : ℕ) : MathlibExt.InformationTheory.IsPrefixFree (encode (n := n) r) := by
  intro x y hxy hp
  apply hxy
  have hinj := Function.LeftInverse.injective (decode_encode (n := n) r)
  apply hinj
  apply hp.eq_of_length
  by_cases hx : x ∈ dictionary n r <;> by_cases hy : y ∈ dictionary n r <;>
    simp [encode, hx, hy] at hp ⊢

/-- **One-branch code lengths.**
For threshold $r$ and an $n$-bit input, the typical branch uses one tag bit plus the index
width, and the escape branch uses one tag bit plus $n$ raw bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks about expected length. The two
exact branch lengths are computed here for this tag and index convention. -/
theorem length_encode {n : ℕ} (r : ℕ) (x : Fin n → Bool) :
    (encode r x).length = if x ∈ dictionary n r then width n r + 1 else n + 1 := by
  by_cases h : x ∈ dictionary n r <;> simp [encode, h]

/-- **Independent Bernoulli block law.**
For an $n$-bit block, take the product of Boolean measures with the same probability $p$ of
true, where $p$ belongs to the closed unit interval.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10, p. 130, uses independent Bernoulli bits with
$0\le p\le1/2$. Here their product law is defined for the full interval $[0,1]$. -/
noncomputable abbrev law (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Fin n ↦ p)

/-- **Expected code length under iid Bernoulli bits.**
For length $n$, threshold $r$ and Bernoulli probability $p\in[0,1]$, integrate the actual
encoded length against the independent product law on binary words.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130. -/
noncomputable def meanLength (n r : ℕ) (p : I) : ℝ := ∫ x, ((encode r x).length : ℝ) ∂law n p

/-- **Exact length in terms of the binomial upper tail.**
For iid Bernoulli-$p$ bits let $T$ be the probability of missing the radius-$r$ dictionary.
With index width $k$, the expected length is $(1-T)(k+1)+T(n+1)$. This includes $p=0,1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks for an eventual mean-length
bound. The exact binomial-tail mixture at finite length, including degenerate Bernoulli laws,
is derived here. -/
theorem mean_exact (n r : ℕ) (p : I) :
    let T := (law n p).real ((dictionary n r : Set (Fin n → Bool))ᶜ)
    meanLength n r p = (1 - T) * (width n r + 1) + T * (n + 1) := by
  intro T
  let S : Set (W n) := ↑(dictionary n r)
  have h : (fun x : W n ↦ ((encode r x).length : ℝ)) =
      S.piecewise (fun _ ↦ (width n r + 1 : ℝ)) (fun _ ↦ (n + 1 : ℝ)) := by
    funext x; by_cases hx : x ∈ dictionary n r <;> simp [S, Set.piecewise, length_encode, hx]
  rw [meanLength, h, integral_piecewise (Finset.measurableSet _) integrableOn_const
    integrableOn_const, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have ht : T = 1 - (law n p).real S := by simp [T, S, measureReal_compl, Finset.measurableSet]
  change (law n p).real S * _ + T * _ = _
  rw [ht]; ring

/-- **The escape payload is the unmodified input.**
If an $n$-bit word $x$ does not belong to the radius-$r$ ball, its transmission is a true
tag followed by the entire word in ordinary coordinate order.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130, requires lossless decoding, but
does not prescribe sending atypical inputs verbatim. This is the escape branch used here. -/
theorem encode_escape {n r : ℕ} {x : Fin n → Bool} (hx : x ∉ dictionary n r) :
    encode r x = true :: List.ofFn x := by simp [encode, hx]

private noncomputable abbrev H (q : ℝ) := binEntropy q / log 2

private lemma width_le (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (ht : q ≤ 1 / 2) :
    width n ⌊q * n⌋₊ ≤ ⌈n * H q⌉₊ := by
  let r := ⌊q * n⌋₊
  have hv := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
    (q := 2) (p := q) (n := n) (e := r) (by decide) hq (by linarith)
    (Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg _)))
  have vol : ((dictionary n r).card : ℝ) ≤ exp (n * binEntropy q) := by
    simpa [dictionary, Hamming.card_ball, qaryEntropy_two] using hv
  have hl : 0 < log 2 := log_pos one_lt_two
  have he : n * binEntropy q ≤ (⌈n * H q⌉₊ : ℝ) * log 2 := by
    apply (div_le_iff₀ hl).mp
    calc _ = n * H q := by dsimp [H]; ring
         _ ≤ _ := Nat.le_ceil _
  apply Nat.clog_le_of_le_pow
  have hp := vol.trans (exp_le_exp.mpr he)
  rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at hp
  exact_mod_cast hp

private lemma tail_le (n : ℕ) (hn : 0 < n) (p : I) {q : ℝ} (hq : (p : ℝ) < q) :
    (law n p).real ((dictionary n ⌊q * n⌋₊ : Set (W n))ᶜ) ≤ exp ((-2 * (q - p) ^ 2) * n) := by
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have wt (x : W n) : (hammingDist (fun _ ↦ false) x : ℝ) = ∑ i, coordVar i x := by
    change ((univ.filter (fun i ↦ false ≠ x i)).card : ℝ) = _
    rw [← sum_boole]; apply sum_congr rfl; intro i _; cases hh : x i <;> simp [coordVar, hh]
  have sub : ((dictionary n ⌊q * n⌋₊ : Set (W n))ᶜ) ⊆ {x | n * q ≤ ∑ i, coordVar i x} := by
    intro x hx
    have hh : ⌊q * n⌋₊ < hammingDist (fun _ ↦ false) x := by simpa [dictionary] using hx
    change (n : ℝ) * q ≤ ∑ i, coordVar i x
    simpa only [mul_comm q, wt] using (Nat.lt_of_floor_lt hh).le
  apply (measureReal_mono sub).trans
  have h := measureReal_sum_ge_le_exp (fun _ : Fin n ↦ p) (p : ℝ) (n * q)
    (fun _ ↦ le_rfl) (mul_le_mul_of_nonneg_left hq.le nn.le)
  convert h using 2; field_simp

/-- **Finite redundancy bound.**
Choose a cutoff fraction $q$ with $0\le p<q\le1/2$ for a nonempty iid Bernoulli-$p$ word.
At radius $\lfloor qn\rfloor$, the mean length divided by $n$ is at most
$H_2(q)+2/n+\exp(-2n(q-p)^2)$. The two additive bits before normalization cover the tag and
rounding the dictionary index width; the exponential term covers the escape branch.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks for an asymptotic mean-length
target. The floor cutoff, two-bit overhead and exponential tail in this finite bound are proved
here. -/
theorem rate_bound {n : ℕ} (hn : 0 < n) (p : I) {q : ℝ} (hp : (p : ℝ) < q) (hq : q ≤ 1 / 2) :
    meanLength n ⌊q * n⌋₊ p / n ≤ binEntropy q / log 2 + 2 / n + exp ((-2 * (q - p) ^ 2) * n) := by
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  let r := ⌊q * n⌋₊
  let T := (law n p).real ((dictionary n r : Set (W n))ᶜ)
  have hT : 0 ≤ T := measureReal_nonneg
  have ht : T ≤ exp ((-2 * (q - p) ^ 2) * n) := tail_le n hn p hp
  have hw := width_le n (p.property.1.trans hp.le) hq
  have hh : 0 ≤ n * H q := mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (binEntropy_nonneg (p.property.1.trans hp.le) (by linarith)) (log_pos one_lt_two).le)
  have hl : (width n r : ℝ) ≤ n * H q + 1 := (Nat.cast_le.mpr hw).trans (Nat.ceil_lt_add_one hh).le
  have eq := mean_exact n r p
  change meanLength n r p = (1 - T) * (width n r + 1) + T * (n + 1) at eq
  rw [div_le_iff₀ nn]
  change meanLength n r p ≤ (H q + 2 / n + _) * n
  have hc : (2 / (n : ℝ)) * n = 2 := div_mul_cancel₀ _ nn.ne'
  nlinarith only [eq, hl, hc, mul_le_mul_of_nonneg_right ht nn.le,
    mul_nonneg hT (Nat.cast_nonneg (width n r) (α := ℝ))]

private lemma eventually_rate (p : I) {q B : ℝ} (hp : (p : ℝ) < q) (hq : q ≤ 1 / 2) (hb : H q < B) :
    ∀ᶠ n : ℕ in atTop, meanLength n ⌊q * n⌋₊ p / n ≤ B := by
  have hd : -2 * (q - p) ^ 2 < 0 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
  have h1 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hd)
  have hlim := ((tendsto_const_nhds (x := H q)).add h1).add h2
  have hev := hlim.eventually_lt_const (by simpa using hb)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn ht
  exact (rate_bound hn p hp hq).trans ht.le

/-- **Eventual expected rate at a prescribed entropy target.**
If $p<q\le1/2$ with $p$ a Bernoulli probability, choose the fixed cutoff halfway between
$p$ and $q$. For all sufficiently large $n$, the lossless encoder at the corresponding floor
radius has expected bits per input bit at most $H_2(q)$. Taking $q=p+\varepsilon$ gives the
increasing-branch form; no bound below one is asserted for fair bits by crossing $1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks for eventual rate
$H_2(p+\varepsilon)$. Here that target is proved under $p<p+\varepsilon\le1/2$ by a cutoff
strictly between the two arguments. -/
theorem eventual_entropy_target (p : I) {q : ℝ} (hp : (p : ℝ) < q) (hq : q ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, meanLength n ⌊(((p : ℝ) + q) / 2) * n⌋₊ p / n ≤ binEntropy q / log 2 := by
  apply eventually_rate p (by linarith) (by linarith)
  apply div_lt_div_of_pos_right _ (log_pos one_lt_two)
  apply binEntropy_strictMonoOn <;> first | constructor <;> linarith [p.property.1] | linarith

/-- **Full dictionary and fair-source endpoint.**
At threshold $r=n$ every $n$-bit word belongs to the dictionary. The encoder spends one tag
and exactly $n$ index bits, so its mean length is $n+1$ for every Bernoulli probability $p$.
For $p=1/2$ this gives limiting rate one, rather than an entropy target below one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, writes $H_2(p+\varepsilon)$, not
$H_2(p)+\varepsilon$. For fair bits the formal construction instead has exact length $n+1$ with
full dictionary, and rate tending to one. -/
theorem mean_full (n : ℕ) (p : I) : meanLength n n p = n + 1 := by
  have hs : dictionary n n = univ := eq_univ_of_forall fun x ↦ Hamming.mem_ball.mpr
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))
  rw [mean_exact]; simp [width, hs, Nat.clog_pow _ _ (by decide : 1 < 2)]

/-- **Zero-error expected rate within arbitrary entropy slack.**
For a Bernoulli probability $p\le1/2$ and any $\eta>0$, some fixed cutoff fraction $q$ in
$[0,1]$ gives mean bits per input bit at most $H_2(p)+\eta$ for all sufficiently large block
lengths. For a fair source one may take $q=1$; when $p<1/2$ a cutoff between $p$ and $1/2$
suffices. This is an expected-length guarantee, not a worst-case compression bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1)–(2), p. 130, asks for exact reconstruction
and a mean-length target $H_2(p+\varepsilon)$. Here the distinct target $H_2(p)+\eta$ holds
eventually for any positive slack, including at $p=1/2$. -/
theorem entropy_slack (p : I) (hp : (p : ℝ) ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      meanLength n ⌊q * n⌋₊ p / n ≤ binEntropy p / log 2 + η := by
  rcases lt_or_eq_of_le hp with h | he
  · have cont : ContinuousAt H (p : ℝ) := binEntropy_continuous.continuousAt.div_const _
    have near := cont.eventually_lt continuousAt_const (show H p < H p + η by linarith)
    have above : ∀ᶠ q : ℝ in 𝓝[>] (p : ℝ), (p : ℝ) < q := self_mem_nhdsWithin
    have good : ∀ᶠ q : ℝ in 𝓝[>] (p : ℝ), (p : ℝ) < q ∧ q < 1 / 2 ∧ H q < H p + η :=
      above.and
        (((eventually_lt_nhds h).and near).filter_mono nhdsWithin_le_nhds)
    obtain ⟨q, hp', hq, hh⟩ := good.exists
    exact ⟨q, ⟨p.property.1.trans hp'.le, by linarith⟩, eventually_rate p hp' hq.le hh⟩
  · refine ⟨1, by constructor <;> norm_num, ?_⟩
    have lim := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 1, lim.eventually_lt_const hη] with n hn heps
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [one_mul, Nat.floor_natCast, mean_full, he, one_div, binEntropy_two_inv,
      div_self (log_pos one_lt_two).ne', add_div, div_self hn'.ne']
    rw [one_div] at heps
    linarith

end InformationTheory.BernoulliEscape
