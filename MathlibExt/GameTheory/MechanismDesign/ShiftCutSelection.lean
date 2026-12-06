/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility

@[expose] public section

/-! # Choosing the cuts of Lemma 8 (Algorithm 4, lines 1–10)

A finite family of buyers `i : Fin n` (possibly empty) has revenue curves `rᵢ : ℝ → ℝ` and knots
`aᵢ`. The hypotheses, for every `i`:
* `rᵢ` is continuous and concave on `[0, 1]`, and `rᵢ(0) ≥ 0`;
* `0 < aᵢ < 1`, `rᵢ` is nondecreasing on `[0, aᵢ]`, and linear on `[aᵢ, 1]`, from `(aᵢ, rᵢ(aᵢ))`
  to `(1, 0)`;
* `aᵢ < rᵢ(aᵢ)`, so the price `rᵢ(aᵢ)/aᵢ` at the knot exceeds `1`.

These imply that `aᵢ` maximizes `rᵢ` on `[0, 1]`. They do not make it the smallest maximizer:
`rᵢ` may be flat on an interval ending at `aᵢ`. Nor do they assume a right derivative above `1`
on `[0, aᵢ)`. The number `r₀` is an arbitrary real input, the scale of the special buyer's
endpoint revenue in the source; it is not required to be nonnegative, and it is not a probability
mass. `sellQuantile rᵢ θ` is the largest quantile `q ∈ [0, 1]` with `θ q ≤ rᵢ(q)`.

`exists_cuts`: if `r₀ + ∑ᵢ rᵢ(0) ≤ 1 ≤ r₀ + ∑ᵢ rᵢ(aᵢ)`, then at least one of the following holds:
* `r₀ + ∑ᵢ rᵢ(0) = 1`;
* there are a real `θ > 1` and cuts `zᵢ ∈ [0, aᵢ]` with `r₀ + ∑ᵢ rᵢ(zᵢ) = 1` such that, for every
  `i`,
  - `θ zᵢ ≤ rᵢ(zᵢ)`;
  - `rᵢ(aᵢ)/aᵢ ≤ θ` if `zᵢ < aᵢ`;
  - `rᵢ(w) - rᵢ(zᵢ) ≤ θ (w - zᵢ)` for every `w ∈ [zᵢ, aᵢ]`, a bound on chords from the cut.

The alternatives are not exclusive. In the first one, a `θ` and cuts as in the second need not
exist. When they exist, neither the threshold nor the cuts need be unique. The theorem singles out
no canonical or maximizing family.

The proof constructs one witness: `θ = sup {θ > 1 : r₀ + ∑ᵢ rᵢ(min(aᵢ, sellQuantile rᵢ θ)) ≥ 1}`,
and cuts chosen by the intermediate value theorem between the left and right limits of
`min(aᵢ, sellQuantile rᵢ ·)` at `θ`. The statement records only the properties listed above.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Appendix C.3 (proof of Lemma 8): the threshold
`θ = max {p ∈ (1, ∞] : ExAnte(p) ≥ 1}`, inequality (18), and Algorithm 4, lines 1–10, which choose
`zᵢ` so that `r₀(0) + ∑ᵢ rᵢ(zᵢ) = 1`. The source's `θ = ∞` corresponds to the first alternative.
Its line 3 cuts at the monopoly quantile when `vᵢ ≥ θ`, and its lines 4 and 8 cut at or below
`1 - Fᵢ(θ)`. Only the existence of such a threshold and cuts is formalized, not the algorithm's
particular choices.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- The hypotheses on one buyer's curve. -/
private structure Shape (r : ℝ → ℝ) (a : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) r
  cont : ContinuousOn r (Icc 0 1)
  zero_nonneg : 0 ≤ r 0
  pos : 0 < a
  lt_one : a < 1
  mono : MonotoneOn r (Icc 0 a)
  lin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)

private lemma peak_nonneg {r : ℝ → ℝ} {a : ℝ} (h : Shape r a) : 0 ≤ r a :=
  le_trans h.zero_nonneg (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)

private lemma le_peak {r : ℝ → ℝ} {a : ℝ} (h : Shape r a) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    r q ≤ r a := by
  rcases le_total q a with hqa | haq
  · exact h.mono ⟨hq.1, hqa⟩ ⟨h.pos.le, le_rfl⟩ hqa
  · rw [h.lin q ⟨haq, hq.2⟩]
    have h1a : 0 < 1 - a := by linarith [h.lt_one]
    rw [div_le_iff₀ h1a]; nlinarith [hq.2, peak_nonneg h]

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

section Select

private lemma sq_mem (hshape : ∀ i, Shape (r i) (a i))
    (i : Fin n) (θ : ℝ) : sellQuantile (r i) θ ∈ Icc (0 : ℝ) 1 :=
  (sellQuantile_mem (hshape i).cont (hshape i).zero_nonneg θ).1

private lemma sq_anti (hshape : ∀ i, Shape (r i) (a i))
    (i : Fin n) : Antitone (sellQuantile (r i)) := by
  intro x y hxy
  refine csSup_le_csSup (bddAbove_sellSet x) ⟨0, zero_mem_sellSet (hshape i).zero_nonneg y⟩
    fun q hq => ⟨hq.1, le_trans (mul_le_mul_of_nonneg_right hxy hq.1.1) hq.2⟩

private lemma le_sq {i : Fin n} {θ q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (h : θ * q ≤ r i q) :
    q ≤ sellQuantile (r i) θ :=
  le_csSup (bddAbove_sellSet θ) ⟨hq, h⟩

private lemma sells_of_le (hshape : ∀ i, Shape (r i) (a i))
    {i : Fin n} {θ q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ sellQuantile (r i) θ) :
    θ * q ≤ r i q := by
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · simpa using (hshape i).zero_nonneg
  · exact (mem_sellSet_of_le (hshape i).concave (hshape i).zero_nonneg
      (sellQuantile_mem (hshape i).cont (hshape i).zero_nonneg θ) hpos hq).2

/-- The capped value `rᵢ(min(aᵢ, hᵢ(θ)))` is antitone in `θ`. -/
private lemma capped_anti (hshape : ∀ i, Shape (r i) (a i))
    (i : Fin n) : Antitone fun θ => r i (min (a i) (sellQuantile (r i) θ)) := by
  intro x y hxy
  have hm := (hshape i).mono
  refine hm ⟨le_min (hshape i).pos.le (sq_mem hshape i y).1, min_le_left _ _⟩
    ⟨le_min (hshape i).pos.le (sq_mem hshape i x).1, min_le_left _ _⟩
    (min_le_min le_rfl (sq_anti hshape i hxy))

/-- Composition with `rᵢ ∘ min(aᵢ, ·)` preserves limits of quantiles in `[0, 1]`. -/
private lemma tendsto_capped (hshape : ∀ i, Shape (r i) (a i))
    {i : Fin n} {l : Filter ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hf : Tendsto f l (𝓝 y)) (hmem : ∀ θ, f θ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun θ => r i (min (a i) (f θ))) l (𝓝 (r i (min (a i) y))) := by
  have hmy : min (a i) y ∈ Icc (0 : ℝ) 1 := ⟨le_min (hshape i).pos.le hy.1,
    (min_le_left _ _).trans (hshape i).lt_one.le⟩
  refine ((hshape i).cont _ hmy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_const_nhds.min hf), Eventually.of_forall fun θ => ?_⟩)
  exact ⟨le_min (hshape i).pos.le (hmem θ).1, (min_le_left _ _).trans (hshape i).lt_one.le⟩

/-- Left limit of the selling quantile: `inf_{θ < θ*} hᵢ(θ) = hᵢ(θ*)`. -/
private lemma sInf_sq_Iio (hshape : ∀ i, Shape (r i) (a i)) (i : Fin n) (θs : ℝ) :
    sInf (sellQuantile (r i) '' Iio θs) = sellQuantile (r i) θs := by
  have hne : (sellQuantile (r i) '' Iio θs).Nonempty := ⟨_, θs - 1, by simp, rfl⟩
  have hbdd : BddBelow (sellQuantile (r i) '' Iio θs) :=
    ⟨0, by rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).1⟩
  set L := sInf (sellQuantile (r i) '' Iio θs)
  apply le_antisymm
  · have hL0 : 0 ≤ L := le_csInf hne (by rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).1)
    have hL1 : L ≤ 1 := (csInf_le hbdd ⟨θs - 1, by simp, rfl⟩).trans (sq_mem hshape i _).2
    refine le_sq ⟨hL0, hL1⟩ ?_
    have hev : ∀ᶠ θ in 𝓝[<] θs, θ * L ≤ r i L := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θs)
      exact sells_of_le hshape hL0 (csInf_le hbdd ⟨θ, hθ, rfl⟩)
    have ht : Tendsto (fun θ => θ * L) (𝓝[<] θs) (𝓝 (θs * L)) :=
      ((continuous_id.mul continuous_const).tendsto θs).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht hev
  · exact le_csInf hne (by rintro _ ⟨θ, hθ, rfl⟩; exact sq_anti hshape i (le_of_lt hθ))

/-- Right limit `Uᵢ = sup_{θ > θ*} hᵢ(θ)`: every quantile above it earns at most `θ*`. -/
private lemma le_of_gt_sSup_sq (hshape : ∀ i, Shape (r i) (a i))
    {i : Fin n} {θs w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hgt : sSup (sellQuantile (r i) '' Ioi θs) < w) : r i w ≤ θs * w := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ᶠ θ in 𝓝[>] θs, θ * w < r i w := by
    have ht : Tendsto (fun θ => θ * w) (𝓝[>] θs) (𝓝 (θs * w)) :=
      ((continuous_id.mul continuous_const).tendsto θs).mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds hcon)
  obtain ⟨θ, hθ, hθs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hbdd : BddAbove (sellQuantile (r i) '' Ioi θs) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).2⟩
  have := le_csSup hbdd ⟨θ, hθs, rfl⟩
  have := le_sq hw hθ.le
  linarith

private lemma sSup_sq_mem (hshape : ∀ i, Shape (r i) (a i))
    (i : Fin n) (θs : ℝ) : sSup (sellQuantile (r i) '' Ioi θs) ∈ Icc (0 : ℝ) 1 := by
  have hne : (sellQuantile (r i) '' Ioi θs).Nonempty := ⟨_, θs + 1, by simp, rfl⟩
  refine ⟨le_trans (sq_mem hshape i _).1 (le_csSup ⟨1, ?_⟩ ⟨θs + 1, by simp, rfl⟩),
    csSup_le hne (by rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).2)⟩
  rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).2

/-- **JQ Algorithm 4, lines 1–10.** -/
private theorem lemma8_select (hshape : ∀ i, Shape (r i) (a i))
    (hv : ∀ i, a i < r i (a i)) (hlow : r₀ + ∑ i, r i 0 ≤ 1)
    (hhigh : 1 ≤ r₀ + ∑ i, r i (a i)) :
    r₀ + ∑ i, r i 0 = 1 ∨
      ∃ θ, 1 < θ ∧ ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧ r₀ + ∑ i, r i (z i) = 1 ∧
        (∀ i, θ * z i ≤ r i (z i)) ∧ (∀ i, z i < a i → r i (a i) / a i ≤ θ) ∧
        (∀ i, ∀ w ∈ Icc (z i) (a i), r i w - r i (z i) ≤ θ * (w - z i)) := by
  set G : ℝ → ℝ := fun θ => r₀ + ∑ i, r i (min (a i) (sellQuantile (r i) θ)) with hG
  have hGanti : Antitone G := fun x y hxy => by
    simp only [hG]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => capped_anti hshape i hxy
    linarith
  -- a threshold `θ₀ > 1` below every monopoly price
  obtain ⟨θ₀, hθ₀1, hθ₀v⟩ : ∃ θ₀, 1 < θ₀ ∧ ∀ i, θ₀ ≤ r i (a i) / a i := by
    by_cases hn : n = 0
    · exact ⟨2, by norm_num, fun i => absurd i.isLt (by omega)⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => r i (a i) / a i)
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      refine ⟨r j (a j) / a j, ?_, fun i => hj i (Finset.mem_univ i)⟩
      rw [lt_div_iff₀ (hshape j).pos]; linarith [hv j]
  have hcapv : ∀ i θ, θ ≤ r i (a i) / a i → min (a i) (sellQuantile (r i) θ) = a i := by
    intro i θ hθ
    refine min_eq_left (le_sq ⟨(hshape i).pos.le, (hshape i).lt_one.le⟩ ?_)
    rw [le_div_iff₀ (hshape i).pos] at hθ; exact hθ
  have hGθ₀ : 1 ≤ G θ₀ := by
    simp only [hG, hcapv _ _ (hθ₀v _)]; exact hhigh
  set A := {θ | 1 < θ ∧ 1 ≤ G θ}
  have hA : θ₀ ∈ A := ⟨hθ₀1, hGθ₀⟩
  by_cases hbdd : BddAbove A
  · right
    set θs := sSup A
    have hθs : θ₀ ≤ θs := le_csSup hbdd hA
    refine ⟨θs, by linarith, ?_⟩
    -- left limit
    have hleft : 1 ≤ G θs := by
      have ht : Tendsto G (𝓝[<] θs) (𝓝 (G θs)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
        have := (sq_anti hshape i).tendsto_nhdsLT θs
        rw [sInf_sq_Iio hshape i θs] at this
        exact tendsto_capped hshape (sq_mem hshape i θs) this (sq_mem hshape i)
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θs)
      obtain ⟨θ', hθ'A, hθθ'⟩ := exists_lt_of_lt_csSup ⟨θ₀, hA⟩ hθ
      exact hθ'A.2.trans (hGanti hθθ'.le)
    -- right limit
    obtain ⟨U, hU_def⟩ : ∃ U : Fin n → ℝ, ∀ i, U i = sSup (sellQuantile (r i) '' Ioi θs) :=
      ⟨_, fun _ => rfl⟩
    have hright : r₀ + ∑ i, r i (min (a i) (U i)) ≤ 1 := by
      have ht : Tendsto G (𝓝[>] θs) (𝓝 (r₀ + ∑ i, r i (min (a i) (U i)))) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
        rw [hU_def]
        exact tendsto_capped hshape (sSup_sq_mem hshape i θs)
          ((sq_anti hshape i).tendsto_nhdsGT θs) (sq_mem hshape i)
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : θs < θ)
      by_contra hcon
      push Not at hcon
      exact absurd (le_csSup hbdd ⟨by linarith, hcon.le⟩) (not_le.mpr hθ)
    have hUle : ∀ i, U i ≤ sellQuantile (r i) θs := fun i => by
      rw [hU_def]
      exact csSup_le ⟨_, θs + 1, by simp, rfl⟩
        (by rintro _ ⟨θ, hθ, rfl⟩; exact sq_anti hshape i hθ.le)
    have hUmem : ∀ i, U i ∈ Icc (0 : ℝ) 1 := fun i => by rw [hU_def]; exact sSup_sq_mem hshape i θs
    -- interpolate
    obtain ⟨lo, hlo_def⟩ : ∃ lo : Fin n → ℝ, ∀ i, lo i = min (a i) (U i) := ⟨_, fun _ => rfl⟩
    obtain ⟨hi, hhi_def⟩ : ∃ hi : Fin n → ℝ, ∀ i, hi i = min (a i) (sellQuantile (r i) θs) :=
      ⟨_, fun _ => rfl⟩
    have hlohi : ∀ i, lo i ≤ hi i := fun i => by
      rw [hlo_def, hhi_def]; exact min_le_min le_rfl (hUle i)
    have hlo0 : ∀ i, 0 ≤ lo i := fun i => by
      rw [hlo_def]; exact le_min (hshape i).pos.le (hUmem i).1
    have hhia : ∀ i, hi i ≤ a i := fun i => by rw [hhi_def]; exact min_le_left _ _
    have hhis : ∀ i, hi i ≤ sellQuantile (r i) θs := fun i => by
      rw [hhi_def]; exact min_le_right _ _
    obtain ⟨zt, hzt_def⟩ : ∃ zt : ℝ → Fin n → ℝ, ∀ t i, zt t i = lo i + t * (hi i - lo i) :=
      ⟨_, fun _ _ => rfl⟩
    have hzt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, zt t i ∈ Icc (lo i) (hi i) := by
      intro t ht i
      have := hlohi i
      rw [hzt_def]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hcont : ContinuousOn (fun t => r₀ + ∑ i, r i (zt t i)) (Icc 0 1) := by
      have hfun : (fun t => r₀ + ∑ i, r i (zt t i)) =
          fun t => r₀ + ∑ i, r i (lo i + t * (hi i - lo i)) := by
        funext t; simp only [hzt_def]
      rw [hfun]
      refine ContinuousOn.add (f := fun _ => r₀)
        (g := fun t => ∑ i, r i (lo i + t * (hi i - lo i))) continuousOn_const
        (continuousOn_finsetSum (f := fun i t => r i (lo i + t * (hi i - lo i))) Finset.univ
          fun i _ => ?_)
      have hc' : Continuous (fun t : ℝ => lo i + t * (hi i - lo i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      refine (hshape i).cont.comp hc'.continuousOn fun t ht => ?_
      have := hzt t ht i
      rw [hzt_def] at this
      exact ⟨(hlo0 i).trans this.1, this.2.trans ((hhia i).trans (hshape i).lt_one.le)⟩
    have e0 : ∀ i, zt 0 i = min (a i) (U i) := fun i => by rw [hzt_def, hlo_def]; ring
    have e1 : ∀ i, zt 1 i = min (a i) (sellQuantile (r i) θs) := fun i => by
      rw [hzt_def, hhi_def, hlo_def]; ring
    have h0 : r₀ + ∑ i, r i (zt 0 i) ≤ 1 := by simp only [e0]; exact hright
    have h1 : 1 ≤ r₀ + ∑ i, r i (zt 1 i) := by simp only [e1]; exact hleft
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0, h1⟩
    refine ⟨zt t, fun i => ⟨(hlo0 i).trans (hzt t ht i).1,
      (hzt t ht i).2.trans (hhia i)⟩, hteq, fun i => ?_, fun i hlt => ?_, fun i w hw => ?_⟩
    · exact sells_of_le hshape ((hlo0 i).trans (hzt t ht i).1) ((hzt t ht i).2.trans (hhis i))
    · by_contra hcon
      push Not at hcon
      -- `θs < vᵢ` forces `Uᵢ ≥ aᵢ`, so the cut point is `aᵢ`
      have hmid : (θs + r i (a i) / a i) / 2 > θs := by linarith
      have hUa : a i ≤ U i := by
        rw [hU_def]
        refine le_trans ?_ (le_csSup ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact (sq_mem hshape i θ).2⟩
          ⟨(θs + r i (a i) / a i) / 2, hmid, rfl⟩)
        refine le_sq ⟨(hshape i).pos.le, (hshape i).lt_one.le⟩ ?_
        have : (θs + r i (a i) / a i) / 2 ≤ r i (a i) / a i := by linarith
        rw [le_div_iff₀ (hshape i).pos] at this; exact this
      have : lo i = a i := by rw [hlo_def]; exact min_eq_left hUa
      have := (hzt t ht i).1
      linarith
    · rcases eq_or_lt_of_le hw.1 with heq | hlt
      · rw [← heq]; simp
      · have hz := (hzt t ht i)
        have hsell := sells_of_le hshape ((hlo0 i).trans hz.1) (hz.2.trans (hhis i))
        have hUw : U i < w := by
          by_contra hcon
          push Not at hcon
          rcases le_total (a i) (U i) with h | h
          · have : lo i = a i := by rw [hlo_def]; exact min_eq_left h
            linarith [hz.1, hw.2]
          · have : lo i = U i := by rw [hlo_def]; exact min_eq_right h
            linarith [hz.1]
        have := le_of_gt_sSup_sq hshape ⟨(hlo0 i).trans (hz.1.trans hlt.le),
          hw.2.trans (hshape i).lt_one.le⟩ (by rw [← hU_def]; exact hUw)
        linarith
  · left
    -- unbounded: `G ≥ 1` everywhere above `1`, and `G θ → r₀ + Σ rᵢ(0)`
    have hall : ∀ θ, 1 < θ → 1 ≤ G θ := by
      intro θ hθ
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨θ', hθ'A, hθθ'⟩ := hbdd θ
      exact hθ'A.2.trans (hGanti hθθ'.le)
    have hsq0 : ∀ i, Tendsto (sellQuantile (r i)) atTop (𝓝 0) := by
      intro i
      have hb : Tendsto (fun θ : ℝ => r i (a i) / θ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun θ => (sq_mem hshape i θ).1) ?_
      filter_upwards [eventually_gt_atTop 0] with θ hθ
      rw [le_div_iff₀ hθ, mul_comm]
      exact (sells_of_le hshape (sq_mem hshape i θ).1 le_rfl).trans
        (le_peak (hshape i) (sq_mem hshape i θ))
    have ht : Tendsto G atTop (𝓝 (r₀ + ∑ i, r i (min (a i) 0))) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
        tendsto_capped hshape ⟨le_rfl, zero_le_one⟩ (hsq0 i) (sq_mem hshape i))
    have hge := ge_of_tendsto ht
      (by filter_upwards [eventually_gt_atTop 1] with θ hθ using hall θ hθ)
    simp only [fun i => min_eq_right (hshape i).pos.le] at hge
    linarith

end Select

/-- **The cuts of Lemma 8.** Let `n` buyers (possibly none) have curves `rᵢ` continuous and
concave on `[0, 1]` with `rᵢ(0) ≥ 0`, and knots `0 < aᵢ < 1` such that `rᵢ` is nondecreasing on
`[0, aᵢ]`, linear on `[aᵢ, 1]` from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, and `aᵢ < rᵢ(aᵢ)`. Let `r₀` be a
real number with `r₀ + ∑ᵢ rᵢ(0) ≤ 1 ≤ r₀ + ∑ᵢ rᵢ(aᵢ)`. Then `r₀ + ∑ᵢ rᵢ(0) = 1`, or there are
`θ > 1` and `z` with, for every `i`, `0 ≤ zᵢ ≤ aᵢ`, `θ zᵢ ≤ rᵢ(zᵢ)`, `rᵢ(aᵢ)/aᵢ ≤ θ` if
`zᵢ < aᵢ`, and `rᵢ(w) - rᵢ(zᵢ) ≤ θ (w - zᵢ)` for all `w ∈ [zᵢ, aᵢ]`, and with
`r₀ + ∑ᵢ rᵢ(zᵢ) = 1`. The theorem asserts neither exclusivity of the alternatives nor uniqueness
of the witnesses.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, lines 1–10,
as an existence statement. The paper starts with a feasible instance with `r₀(0) ≥ 1/2` and
`r₀(0) + ∑ᵢ rᵢ(qᵢ) > 1`. At its maximal ex ante threshold, Algorithm 4 chooses the cuts
so that `r₀(0) + ∑ᵢ rᵢ(zᵢ) = 1`. -/
theorem exists_cuts (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i)
    (ha1 : ∀ i, a i < 1) (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hv : ∀ i, a i < r i (a i)) (hlow : r₀ + ∑ i, r i 0 ≤ 1)
    (hhigh : 1 ≤ r₀ + ∑ i, r i (a i)) :
    r₀ + ∑ i, r i 0 = 1 ∨
      ∃ θ, 1 < θ ∧ ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧ r₀ + ∑ i, r i (z i) = 1 ∧
        (∀ i, θ * z i ≤ r i (z i)) ∧ (∀ i, z i < a i → r i (a i) / a i ≤ θ) ∧
        (∀ i, ∀ w ∈ Icc (z i) (a i), r i w - r i (z i) ≤ θ * (w - z i)) :=
  lemma8_select (fun i => ⟨hr i, hc i, h0 i, ha0 i, ha1 i, hmono i, hlin i⟩) hv hlow hhigh

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
