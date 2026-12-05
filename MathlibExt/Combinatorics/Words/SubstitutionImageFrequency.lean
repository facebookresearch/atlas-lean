/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

/-!
# Letter frequencies of a substitution image

Suppose a non-erasing binary substitution has both letters in the concatenation of its two
images, and the source word contains both letters infinitely often and has a frequency for `a`.
Then both letter frequencies of its image are obtained by applying the incidence matrix and
normalizing by the mean image length. Non-erasure ensures that this denominator is positive,
even when one of the source frequencies is zero.

## Why non-erasure matters

The paper allows erasing substitutions, but then the formula fails: for $\mu(a)$ empty,
$\mu(b) = ab$ and $w$ with $b$ exactly at the perfect squares, the frequency of $a$ in $w$ is $1$
and $\mu(w) = (ab)^\omega$ has frequency of $a$ equal to $1/2$, while $L = 0$.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36,
  Theorem 35 (p. 17), https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.html.
  The result is stated there without proof; here it is stated for non-erasing substitutions.
* `MathlibExt.Combinatorics.Words.PisaRelativePosition` uses the same decomposition into complete
  substitution blocks in its proof of `pisa_relativePosition_of_letterPosition_b`.
-/

namespace MetaMathlibExt

open Filter Topology

private theorem count_ofFn_eq_letterCount (w : ℕ → Bool) (α : Bool) (n : ℕ) :
    (List.ofFn fun i : Fin n => w i).count α = letterCount w α n := by
  rw [List.count_ofFn, letterCount, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    Finset.filter_map, Finset.card_map]
  rfl

private theorem sum_map_bool_weights (c : Bool → ℕ) (u : List Bool) :
    (u.map c).sum = c true * u.count true + c false * u.count false := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp [ih, Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

-- Squeeze the normalized value at `m` between its values at the two adjacent cuts, with
-- all three divided by the same source length `j m`.
private theorem tendsto_div_between_cuts {ℓ j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hcut : ∀ m, ℓ (j m) ≤ m ∧ m ≤ ℓ (j m + 1)) {g : ℕ → ℕ} (hg : Monotone g) {a : ℝ}
    (ha : Tendsto (fun n : ℕ => (g (ℓ n) : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => (g m : ℝ) / j m) atTop (𝓝 a) := by
  have hfactor : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, inv_div, inv_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have hu : Tendsto (fun n : ℕ => (g (ℓ (n + 1)) : ℝ) / n) atTop (𝓝 a) := by
    have h := (ha.comp (tendsto_add_atTop_nat 1)).mul hfactor
    rw [mul_one] at h
    refine h.congr fun n => ?_
    change (g (ℓ (n + 1)) : ℝ) / (↑(n + 1) : ℝ) * (↑(n + 1) / n) = _
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  refine (ha.comp hj).squeeze (hu.comp hj) (fun m => ?_) (fun m => ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg (hcut m).1)) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg (hcut m).2)) (Nat.cast_nonneg _)

/-- **Letter frequencies of a substitution image.** Let $\mu$ be a substitution sending the
letters $a$ and $b$ to nonempty finite words, extended to words by concatenation, such that both
$a$ and $b$ occur in $\mu(a)\mu(b)$. For a word $x$ and a letter $\alpha$ write $\#_\alpha(x, m)$
for the number of letters $\alpha$ among the first $m$ letters of $x$; for a finite word $u$
write $|u|$ for its length and $|u|_\alpha$ for the number of letters $\alpha$ in it. Let $w$ be
an infinite binary word in which both letters occur infinitely often, let $v = \mu(w)$, suppose
that $\#_a(w, m)/m \to f$ for a real number $f$, and let $L = |\mu(a)|\,f + |\mu(b)|\,(1 - f)$.
Then

$$\frac{\#_a(v, m)}{m} \to \frac{|\mu(a)|_a\,f + |\mu(b)|_a\,(1 - f)}{L}, \qquad
\frac{\#_b(v, m)}{m} \to \frac{|\mu(a)|_b\,f + |\mu(b)|_b\,(1 - f)}{L}.$$

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 35
(`jis-2025-25.1.5-thm-35`). -/
public theorem frequency_substitution_image (μ : Bool → List Bool)
    (hμa : μ true ≠ []) (hμb : μ false ≠ [])
    (hab : true ∈ μ true ++ μ false ∧ false ∈ μ true ++ μ false)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) {v : ℕ → Bool} (hv : IsSubstitutionImage μ w v)
    {f : ℝ} (hf : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 f)) :
    let L := (μ true).length * f + (μ false).length * (1 - f)
    Tendsto (fun m : ℕ => (letterCount v true m : ℝ) / m) atTop
        (𝓝 (((μ true).count true * f + (μ false).count true * (1 - f)) / L)) ∧
      Tendsto (fun m : ℕ => (letterCount v false m : ℝ) / m) atTop
        (𝓝 (((μ true).count false * f + (μ false).count false * (1 - f)) / L)) := by
  intro L
  -- These two source hypotheses are retained in the statement, though the calculation
  -- only needs non-erasure and convergence of the source frequency.
  have _ := hab
  have _ := hw
  let source (n : ℕ) := List.ofFn fun i : Fin n => w i
  let image (n : ℕ) := (source n).flatMap μ
  let ℓ (n : ℕ) := (image n).length
  have hzero : ℓ 0 = 0 := by simp [ℓ, image, source]
  have hmono : StrictMono ℓ := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h : 0 < (μ (w n)).length := by
      apply List.length_pos_iff_ne_nil.mpr
      cases w n <;> assumption
    have hstep : ℓ (n + 1) = ℓ n + (μ (w n)).length := by
      change ((List.ofFn fun i : Fin (n + 1) => w i).flatMap μ).length = _
      rw [List.ofFn_succ']
      simp only [ℓ, image, source, List.concat_eq_append, List.flatMap_append,
        List.flatMap_singleton, List.length_append, Fin.val_last, Fin.val_castSucc]
    rw [hstep]
    exact Nat.lt_add_of_pos_right h
  -- The supplied image agrees with the concatenated blocks on each complete prefix.
  have himage (n : ℕ) : (List.ofFn fun i : Fin (ℓ n) => v i) = image n := by
    have h (i : Fin (ℓ n)) : v i = (image n)[i] :=
      (hv.2 n i i.isLt).trans (List.getD_eq_getElem _ _ i.isLt)
    simp only [h]
    exact List.ofFn_getElem
  have hweight (c : Bool → ℕ) (n : ℕ) :
      ((source n).map c).sum = c true * letterCount w true n + c false * letterCount w false n :=
    by simpa only [source, count_ofFn_eq_letterCount] using sum_map_bool_weights c (source n)
  have hsum (n : ℕ) : (letterCount w true n : ℝ) + letterCount w false n = n := by
    have h : letterCount w true n + letterCount w false n = n := by
      simpa only [source, count_ofFn_eq_letterCount, List.length_ofFn] using
        List.count_true_add_count_false (source n)
    exact_mod_cast h
  have hf' : Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 (1 - f)) := by
    refine (tendsto_const_nhds.sub hf).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [eq_sub_of_add_eq' (hsum n), sub_div, div_self (Nat.cast_ne_zero.mpr hn)]
  have hweightedLimit (c : Bool → ℕ) :
      Tendsto (fun n : ℕ => (((source n).map c).sum : ℝ) / n) atTop
        (𝓝 (c true * f + c false * (1 - f))) :=
    ((hf.const_mul (c true : ℝ)).add (hf'.const_mul (c false : ℝ))).congr fun n => by
      simp only [hweight, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  have hlength : Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 L) := by
    simpa only [ℓ, image, List.length_flatMap] using hweightedLimit (fun a => (μ a).length)
  have hL : 1 ≤ L := by
    apply ge_of_tendsto hlength
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), one_mul]
    exact Nat.cast_le.mpr (hmono.id_le n)
  -- For an arbitrary target length, select the last complete block boundary.
  let j (m : ℕ) := Nat.findGreatest (fun i => ℓ i ≤ m) m
  have hcuts (m : ℕ) : ℓ (j m) ≤ m ∧ m ≤ ℓ (j m + 1) := by
    have hleft : ℓ (j m) ≤ m :=
      Nat.findGreatest_spec (P := fun i => ℓ i ≤ m) (Nat.zero_le m) (hzero ▸ Nat.zero_le m)
    refine ⟨hleft, (lt_of_not_ge fun h => ?_).le⟩
    exact Nat.findGreatest_is_greatest (P := fun i => ℓ i ≤ m) (Nat.lt_succ_self (j m))
      ((hmono.id_le (j m + 1)).trans h) h
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨ℓ k, fun m hm => ?_⟩
    exact Nat.le_findGreatest (P := fun i => ℓ i ≤ m) ((hmono.id_le k).trans hm) hm
  have hden := tendsto_div_between_cuts hj hcuts monotone_id hlength
  have hfreq (α : Bool) : Tendsto (fun m : ℕ => (letterCount v α m : ℝ) / m) atTop
      (𝓝 (((μ true).count α * f + (μ false).count α * (1 - f)) / L)) := by
    have hnum : Tendsto (fun n : ℕ => (letterCount v α (ℓ n) : ℝ) / n) atTop
        (𝓝 ((μ true).count α * f + (μ false).count α * (1 - f))) := by
      refine (hweightedLimit fun a => (μ a).count α).congr fun n => ?_
      rw [← count_ofFn_eq_letterCount, himage]
      simp only [image, List.count_flatMap, Function.comp_def]
    have hcount : Monotone (letterCount v α) := by
      intro a b hab'
      simpa only [letterCount, Nat.count_eq_card_filter_range] using
        Nat.count_monotone (fun i => v i = α) hab'
    have hLne := (zero_lt_one.trans_le hL).ne'
    refine ((tendsto_div_between_cuts hj hcuts hcount hnum).div hden hLne).congr' ?_
    filter_upwards [tendsto_atTop.1 hj 1] with m hm
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) _ _
  exact ⟨hfreq true, hfreq false⟩

end MetaMathlibExt
