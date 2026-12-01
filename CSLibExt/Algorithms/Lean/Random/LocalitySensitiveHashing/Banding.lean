/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Amplification of locality-sensitive families by banding

Concatenating `r` hashes drawn independently from a family (the AND-construction) gives a hash
into `Fin r → Y` that collides on a pair exactly when all `r` hashes do. Under the product
measure, a pair that one hash makes collide with probability `s` then collides with probability
`s ^ r`. The concatenation is again a hash family: a `(d₁, d₂, p₁, p₂)`-sensitive family gives a
`(d₁, d₂, p₁ ^ r, p₂ ^ r)`-sensitive one when `0 ≤ p₁`.

Banding draws `b * r` hashes independently, one for each band `i : Fin b` and row `j : Fin r`,
under the product measure on `Fin b × Fin r → Ω`. A pair is a candidate when all `r` hashes of
some band agree on it. A pair whose collision probability under one hash is `s` becomes a
candidate with probability `bandingProb b r s = 1 - (1 - s ^ r) ^ b`. With no band (`b = 0`) no
pair is a candidate; with empty bands (`r = 0`) and `b ≥ 1` every pair is.

Being a candidate is not an equivalence relation, so banding is a scheme of `b` hash tables
rather than a single hash family, and its guarantees are stated directly. The banding
probability is monotone on `[0, 1]`, strictly so when `b` and `r` are positive. Hence for a
`(d₁, d₂, p₁, p₂)`-sensitive family every pair at distance at most `d₁` becomes a candidate with
probability at least `bandingProb b r p₁` when `0 ≤ p₁`, and every pair at distance at least
`d₂` with probability at most `bandingProb b r p₂` when `p₂ ≤ 1`. Sensitivity bounds no
parameter, and without these hypotheses both bounds fail.

For MinHash under a uniformly random permutation, the candidate probability of two sets with
nonempty union is exactly `1 - (1 - J ^ r) ^ b`, where `J = |A ∩ B| / |A ∪ B|` is their Jaccard
similarity.

## Main results

* `measure_andHash_collision`: the AND-construction collides with probability `s ^ r`.
* `isLocalitySensitive_andHash`: the AND-construction transfers sensitivity to `p₁ ^ r`, `p₂ ^ r`.
* `toReal_measure_bandCandidate`: the banding formula `1 - (1 - s ^ r) ^ b`.
* `bandingProb_monotoneOn`, `bandingProb_strictMonoOn`: the banding probability is monotone on
  `[0, 1]`.
* `bandCandidate_near`, `bandCandidate_far`: the amplified near and far bounds.
* `toReal_measure_bandCandidate_minHash`: the banded MinHash candidate probability.

## References

* Sariel Har-Peled, Piotr Indyk and Rajeev Motwani, *Approximate Nearest Neighbor: Towards
  Removing the Curse of Dimensionality*, Theory of Computing 8(14) (2012), 321–350, §3.2: the
  concatenated family `G` and the `L` functions `g₁, …, g_L` drawn independently from it
  (p. 337), and the bounds `p₂ ^ k`, `p₁ ^ k` and the bound `1 - (1 - p₁ n ^ (-ρ)) ^ L`
  derived from them in the proof of Theorem 3.4 (p. 338).
  <https://theoryofcomputing.org/articles/v008a014/>
* J. Leskovec, A. Rajaraman and J. D. Ullman, *Mining of Massive Datasets*, 2nd ed.,
  Cambridge University Press, 2014, §§3.4.1–3.4.2 (banding, candidate pairs,
  `1 - (1 - s ^ r) ^ b`) and §3.6.3 (the AND-construction).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)

variable {Ω X Y : Type*}

/-- **AND-construction.** From a family `h : Ω → X → Y` of hashes indexed by seeds, the hash
with seed `ω : Fin r → Ω` maps `x` to the tuple of the `r` hashes `h (ω j) x`. It collides on a
pair exactly when all `r` component hashes do. -/
def andHash (h : Ω → X → Y) (r : ℕ) : (Fin r → Ω) → X → Fin r → Y :=
  fun ω x j => h (ω j) x

/-- **Banding candidate event.** For seeds `ω : Fin b × Fin r → Ω`, one for each band
`i : Fin b` and row `j : Fin r`, the pair `x`, `y` is a candidate when for some band `i` every
row `j` has `h (ω (i, j)) x = h (ω (i, j)) y`. With `b = 0` the event is empty; with `r = 0` and
`b ≥ 1` it is every seed. -/
def bandCandidate (h : Ω → X → Y) (b r : ℕ) (x y : X) : Set (Fin b × Fin r → Ω) :=
  {ω | ∃ i, ∀ j, h (ω (i, j)) x = h (ω (i, j)) y}

/-- **Banding probability.** The probability `1 - (1 - s ^ r) ^ b` that `b` bands of `r` rows
of independently drawn hashes make a pair a candidate when each hash makes it collide with
probability `s`. It is `0` for `b = 0`, and `1` for `r = 0` and `b ≥ 1`. -/
def bandingProb (b r : ℕ) (s : ℝ) : ℝ :=
  1 - (1 - s ^ r) ^ b

/-- **Collision probability of the AND-construction.** Under the product of `r` copies of a
σ-finite measure `μ` on the seeds, the concatenated hash `andHash h r` collides on `x`, `y`
with measure `μ {ω | h ω x = h ω y} ^ r`. No measurability is needed; for `r = 0` the
collision event is every seed, of measure `1`. -/
theorem measure_andHash_collision [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (h : Ω → X → Y) (r : ℕ) (x y : X) :
    Measure.pi (fun _ : Fin r => μ) {ω | andHash h r ω x = andHash h r ω y} =
      μ {ω | h ω x = h ω y} ^ r := by
  have hset : {ω | andHash h r ω x = andHash h r ω y} =
      Set.pi Set.univ (fun _ : Fin r => {ω | h ω x = h ω y}) := by
    ext ω
    simp [andHash, funext_iff]
  rw [hset, Measure.pi_pi]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The AND-construction is locality-sensitive.** If `h` is `(d₁, d₂, p₁, p₂)`-sensitive for
the probability measure `μ` and `0 ≤ p₁`, then the concatenation `andHash h r` of `r` hashes
drawn independently, under the product measure, is `(d₁, d₂, p₁ ^ r, p₂ ^ r)`-sensitive, for
every `r`. The hypothesis `0 ≤ p₁` is needed: every `(d₁, d₂, p₁, p₂)`-sensitive family is
also `(d₁, d₂, -1, p₂)`-sensitive, while `(-1) ^ 2 = 1`. -/
theorem isLocalitySensitive_andHash [MeasurableSpace Ω] [Finite Y] {d : X → X → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → X → Y} {d₁ d₂ p₁ p₂ : ℝ}
    (hs : IsLocalitySensitive d μ h d₁ d₂ p₁ p₂) (hp₁ : 0 ≤ p₁) (r : ℕ) :
    IsLocalitySensitive d (Measure.pi fun _ : Fin r => μ) (andHash h r) d₁ d₂ (p₁ ^ r)
      (p₂ ^ r) := by
  rw [isLocalitySensitive_iff] at hs ⊢
  obtain ⟨hlt, hmeas, hlo, hhi⟩ := hs
  have hset : ∀ x y : X, {ω | andHash h r ω x = andHash h r ω y} =
      Set.pi Set.univ (fun _ : Fin r => {ω | h ω x = h ω y}) := by
    intro x y
    ext ω
    simp [andHash, funext_iff]
  refine ⟨hlt, ?_, ?_, ?_⟩
  · intro x y
    rw [hset]
    exact MeasurableSet.pi Set.finite_univ.countable (fun _ _ => hmeas x y)
  · intro x y hle
    rw [measure_andHash_collision, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ hp₁ (hlo x y hle) r
  · intro x y hge
    rw [measure_andHash_collision, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hhi x y hge) r

private theorem toReal_measure_forall_mem_fail [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → X → Y} {x y : X}
    (hxy : MeasurableSet {ω | h ω x = h ω y}) (b r : ℕ) (t : Finset (Fin b)) :
    (Measure.pi (fun _ : Fin b × Fin r => μ)
      {ω | ∀ a' ∈ t, ∃ j, h (ω (a', j)) x ≠ h (ω (a', j)) y}).toReal =
      (1 - (μ {ω | h ω x = h ω y}).toReal ^ r) ^ t.card := by
  refine Finset.induction ?_ ?_ t
  · rw [Finset.card_empty, pow_zero]
    have huniv : {ω : Fin b × Fin r → Ω | ∀ a' ∈ (∅ : Finset (Fin b)), ∃ j,
        h (ω (a', j)) x ≠ h (ω (a', j)) y} = Set.univ :=
      Set.eq_univ_of_forall fun ω a' ha' => by simp at ha'
    rw [huniv, measure_univ, ENNReal.toReal_one]
  · intro a s ha ih
    have hne : ∀ a' ∈ s, ∀ j : Fin r, (a', j).1 ≠ a := by
      intro a' ha' j hj
      have h1 : a' = a := hj
      exact ha (h1 ▸ ha')
    set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b × Fin r => Ω)
      (fun k => k.1 = a) with hedef
    set G : Set ({k : Fin b × Fin r // k.1 = a} → Ω) :=
      {v | ∃ j, h (v ⟨(a, j), rfl⟩) x ≠ h (v ⟨(a, j), rfl⟩) y} with hGdef
    set H : Set ({k : Fin b × Fin r // ¬k.1 = a} → Ω) :=
      {w | ∀ a' ∈ s, ∃ j, ∃ hj : (a', j).1 ≠ a, h (w ⟨(a', j), hj⟩) x ≠
        h (w ⟨(a', j), hj⟩) y} with hHdef
    have he1 : ∀ (ω : Fin b × Fin r → Ω) (k : {k : Fin b × Fin r // k.1 = a}),
        (e ω).1 k = ω k.1 := fun ω k => rfl
    have he2 : ∀ (ω : Fin b × Fin r → Ω) (k : {k : Fin b × Fin r // ¬k.1 = a}),
        (e ω).2 k = ω k.1 := fun ω k => rfl
    have hB : {ω : Fin b × Fin r → Ω | ∀ a' ∈ insert a s, ∃ j,
        h (ω (a', j)) x ≠ h (ω (a', j)) y} = e ⁻¹' (G ×ˢ H) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, hGdef, hHdef, he1,
        he2]
      constructor
      · intro hω
        refine ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := hω a (Finset.mem_insert_self a s)
          exact ⟨j, hj⟩
        · intro a' ha'
          obtain ⟨j, hj⟩ := hω a' (Finset.mem_insert_of_mem ha')
          exact ⟨j, hne a' ha' j, hj⟩
      · rintro ⟨⟨j, hj⟩, hH⟩ a' ha'
        rw [Finset.mem_insert] at ha'
        rcases ha' with rfl | ha'
        · exact ⟨j, hj⟩
        · obtain ⟨j', hj', hhj'⟩ := hH a' ha'
          exact ⟨j', hhj'⟩
    have hE : {ω : Fin b × Fin r → Ω | ∀ a' ∈ s, ∃ j,
        h (ω (a', j)) x ≠ h (ω (a', j)) y} = e ⁻¹' (Set.univ ×ˢ H) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
        hHdef, he2]
      constructor
      · intro hω a' ha'
        obtain ⟨j, hj⟩ := hω a' ha'
        exact ⟨j, hne a' ha' j, hj⟩
      · intro hH a' ha'
        obtain ⟨j, hj, hhj⟩ := hH a' ha'
        exact ⟨j, hhj⟩
    have hGm : MeasurableSet G := by
      have hGeq : G = ⋃ j : Fin r, (fun v : {k : Fin b × Fin r // k.1 = a} → Ω =>
          v ⟨(a, j), rfl⟩) ⁻¹' {ω | h ω x = h ω y}ᶜ := by
        ext v
        simp only [hGdef, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
          Set.mem_compl_iff, ne_eq]
      rw [hGeq]
      exact MeasurableSet.iUnion fun j => hxy.compl.preimage (measurable_pi_apply _)
    have hHm : MeasurableSet H := by
      rw [hHdef]
      have hH_eq : {w : {k : Fin b × Fin r // ¬k.1 = a} → Ω | ∀ a' ∈ s, ∃ j,
          ∃ hj : (a', j).1 ≠ a, h (w ⟨(a', j), hj⟩) x ≠ h (w ⟨(a', j), hj⟩) y} =
          ⋂ a' ∈ (↑s : Set (Fin b)), {w : {k : Fin b × Fin r // ¬k.1 = a} → Ω | ∃ j,
            ∃ hj : (a', j).1 ≠ a, h (w ⟨(a', j), hj⟩) x ≠
              h (w ⟨(a', j), hj⟩) y} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe]
      rw [hH_eq]
      refine Finset.measurableSet_biInter s fun a' ha' => ?_
      have hfib : {w : {k : Fin b × Fin r // ¬k.1 = a} → Ω | ∃ j, ∃ hj : (a', j).1 ≠ a,
          h (w ⟨(a', j), hj⟩) x ≠ h (w ⟨(a', j), hj⟩) y} =
          ⋃ j : Fin r, (fun w : {k : Fin b × Fin r // ¬k.1 = a} → Ω =>
            w ⟨(a', j), hne a' ha' j⟩) ⁻¹' {ω | h ω x = h ω y}ᶜ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
          ne_eq]
        constructor
        · rintro ⟨j, hj, hhj⟩
          exact ⟨j, hhj⟩
        · rintro ⟨j, hhj⟩
          exact ⟨j, hne a' ha' j, hhj⟩
      rw [hfib]
      exact MeasurableSet.iUnion fun j => hxy.compl.preimage (measurable_pi_apply _)
    have hGc : Gᶜ = Set.pi Set.univ
        (fun _ : {k : Fin b × Fin r // k.1 = a} => {ω | h ω x = h ω y}) := by
      ext v
      simp only [hGdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_ne_iff,
        Set.mem_pi, Set.mem_univ, true_imp_iff]
      constructor
      · intro h k
        obtain ⟨⟨p, q⟩, hx⟩ := k
        have hx' : p = a := hx
        subst hx'
        exact h q
      · intro h j
        exact h ⟨(a, j), rfl⟩
    have hcard : Fintype.card {k : Fin b × Fin r // k.1 = a} = r := by
      let e' : {k : Fin b × Fin r // k.1 = a} ≃ Fin r :=
        { toFun := fun k => k.1.2
          invFun := fun j => ⟨(a, j), rfl⟩
          left_inv := by
            intro k
            obtain ⟨⟨p, q⟩, hx⟩ := k
            have hx' : p = a := hx
            subst hx'
            rfl
          right_inv := by
            intro j
            rfl }
      exact (Fintype.card_congr e').trans (Fintype.card_fin r)
    have mG : Measure.pi (fun _ : {k : Fin b × Fin r // k.1 = a} => μ) G =
        1 - μ {ω | h ω x = h ω y} ^ r := by
      rw [← compl_compl G, prob_compl_eq_one_sub hGm.compl, hGc]
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, hcard]
    have hp : MeasurePreserving e (Measure.pi (fun _ : Fin b × Fin r => μ))
        ((Measure.pi (fun _ : {k : Fin b × Fin r // k.1 = a} => μ)).prod
          (Measure.pi (fun _ : {k : Fin b × Fin r // ¬k.1 = a} => μ))) := by
      rw [hedef]
      exact measurePreserving_piEquivPiSubtypeProd _ _
    have hmeas : ∀ T : Set (({k : Fin b × Fin r // k.1 = a} → Ω) ×
        ({k : Fin b × Fin r // ¬k.1 = a} → Ω)),
        MeasurableSet T →
          Measure.pi (fun _ : Fin b × Fin r => μ) (e ⁻¹' T) =
            ((Measure.pi (fun _ : {k : Fin b × Fin r // k.1 = a} => μ)).prod
              (Measure.pi (fun _ : {k : Fin b × Fin r // ¬k.1 = a} => μ))) T := by
      intro T hT
      rw [← Measure.map_apply e.measurable hT, MeasurePreserving.map_eq hp]
    have hstep : Measure.pi (fun _ : Fin b × Fin r => μ)
        {ω | ∀ a' ∈ insert a s, ∃ j, h (ω (a', j)) x ≠ h (ω (a', j)) y} =
        Measure.pi (fun _ : {k : Fin b × Fin r // k.1 = a} => μ) G *
          Measure.pi (fun _ : Fin b × Fin r => μ)
            {ω | ∀ a' ∈ s, ∃ j, h (ω (a', j)) x ≠ h (ω (a', j)) y} := by
      rw [hB, hE, hmeas _ (hGm.prod hHm), hmeas _ (MeasurableSet.univ.prod hHm),
        Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    have hx1 : μ {ω | h ω x = h ω y} ^ r ≤ 1 := by
      have h0 : 0 ≤ μ {ω | h ω x = h ω y} := by positivity
      have h := pow_le_pow_left₀ h0
        (prob_le_one (μ := μ) (s := {ω | h ω x = h ω y})) r
      rwa [one_pow] at h
    have hsub : (1 - μ {ω | h ω x = h ω y} ^ r).toReal =
        1 - (μ {ω | h ω x = h ω y}).toReal ^ r := by
      rw [ENNReal.toReal_sub_of_le hx1 ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_pow]
    rw [hstep, ENNReal.toReal_mul, ih, mG, hsub, Finset.card_insert_of_notMem ha,
      pow_succ']

/-- **The banding candidate event is measurable** when the collision event of `x`, `y` under
one hash is measurable. -/
theorem measurableSet_bandCandidate [MeasurableSpace Ω] {h : Ω → X → Y} {x y : X}
    (hxy : MeasurableSet {ω | h ω x = h ω y}) (b r : ℕ) :
    MeasurableSet (bandCandidate h b r x y) := by
  have heq : bandCandidate h b r x y =
      ⋃ i : Fin b, ⋂ j : Fin r,
        (fun ω : Fin b × Fin r → Ω => ω (i, j)) ⁻¹' {ω | h ω x = h ω y} := by
    ext ω
    simp only [bandCandidate, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage]
  rw [heq]
  exact MeasurableSet.iUnion fun i =>
    MeasurableSet.iInter fun j => hxy.preimage (measurable_pi_apply _)

/-- **Banding formula.** Let `μ` be a probability measure on the seeds and draw one seed for each
band `i : Fin b` and row `j : Fin r`, independently, under the product measure on
`Fin b × Fin r → Ω`. If the collision event of `x`, `y` under one hash is measurable, with
probability `s`, the pair becomes a candidate with probability `1 - (1 - s ^ r) ^ b`, for every
`b` and `r`. -/
theorem toReal_measure_bandCandidate [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h : Ω → X → Y} {x y : X} (hxy : MeasurableSet {ω | h ω x = h ω y}) (b r : ℕ) :
    (Measure.pi (fun _ : Fin b × Fin r => μ) (bandCandidate h b r x y)).toReal =
      bandingProb b r (μ {ω | h ω x = h ω y}).toReal := by
  have hmeas : MeasurableSet (bandCandidate h b r x y) :=
    measurableSet_bandCandidate hxy b r
  have hE : (bandCandidate h b r x y)ᶜ =
      {ω : Fin b × Fin r → Ω | ∀ a' ∈ (Finset.univ : Finset (Fin b)), ∃ j,
        h (ω (a', j)) x ≠ h (ω (a', j)) y} := by
    ext ω
    simp only [bandCandidate, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_forall,
      ← ne_eq, Finset.mem_univ, true_imp_iff]
  have hmain := toReal_measure_forall_mem_fail μ hxy b r Finset.univ
  have hle : Measure.pi (fun _ : Fin b × Fin r => μ)
      {ω : Fin b × Fin r → Ω | ∀ a' ∈ (Finset.univ : Finset (Fin b)), ∃ j,
        h (ω (a', j)) x ≠ h (ω (a', j)) y} ≤ 1 :=
    prob_le_one
  rw [← compl_compl (bandCandidate h b r x y), prob_compl_eq_one_sub hmeas.compl, hE,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, hmain, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- **The banding probability is monotone on `[0, 1]`**, for every number of bands `b` and rows
`r`. Outside `[0, 1]` it need not be: for `b = 1` and `r = 2` it is `s ^ 2`. -/
theorem bandingProb_monotoneOn (b r : ℕ) : MonotoneOn (bandingProb b r) (Set.Icc 0 1) := by
  intro s hs t ht hst
  obtain ⟨hs0, -⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hpow : s ^ r ≤ t ^ r := pow_le_pow_left₀ hs0 hst r
  have htr1 : t ^ r ≤ 1 := by
    calc t ^ r ≤ 1 ^ r := pow_le_pow_left₀ ht0 ht1 r
    _ = 1 := one_pow r
  have h2 : 0 ≤ 1 - t ^ r := by linarith
  have h3 : (1 - t ^ r) ^ b ≤ (1 - s ^ r) ^ b := pow_le_pow_left₀ h2 (by linarith) b
  unfold bandingProb
  linarith

/-- **The banding probability is strictly monotone on `[0, 1]`** when there is at least one band
and each band has at least one row. For `b = 0` or `r = 0` it is constant. -/
theorem bandingProb_strictMonoOn {b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) :
    StrictMonoOn (bandingProb b r) (Set.Icc 0 1) := by
  intro s hs t ht hst
  obtain ⟨hs0, -⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hpow : s ^ r < t ^ r := pow_lt_pow_left₀ hst hs0 hr
  have htr1 : t ^ r ≤ 1 := by
    calc t ^ r ≤ 1 ^ r := pow_le_pow_left₀ ht0 ht1 r
    _ = 1 := one_pow r
  have h2 : 0 ≤ 1 - t ^ r := by linarith
  have h3 : (1 - t ^ r) ^ b < (1 - s ^ r) ^ b := pow_lt_pow_left₀ (by linarith) h2 hb
  unfold bandingProb
  linarith

/-- **Near pairs become candidates.** Let `h` be `(d₁, d₂, p₁, p₂)`-sensitive for the
probability measure `μ`, with `0 ≤ p₁`. Under `b` bands of `r` rows with seeds drawn
independently, every pair at distance at most `d₁` becomes a candidate with probability at least
`1 - (1 - p₁ ^ r) ^ b`. The hypothesis `0 ≤ p₁` is needed: every `(d₁, d₂, p₁, p₂)`-sensitive
family is also `(d₁, d₂, -1, p₂)`-sensitive, for which the bound is `1` when `b = 1` and
`r = 2`. -/
theorem bandCandidate_near [MeasurableSpace Ω] [Finite Y] {d : X → X → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → X → Y} {d₁ d₂ p₁ p₂ : ℝ}
    (hs : IsLocalitySensitive d μ h d₁ d₂ p₁ p₂) (hp₁ : 0 ≤ p₁) (b r : ℕ) {x y : X}
    (hxy : d x y ≤ d₁) :
    bandingProb b r p₁ ≤
      (Measure.pi (fun _ : Fin b × Fin r => μ) (bandCandidate h b r x y)).toReal := by
  rw [isLocalitySensitive_iff] at hs
  obtain ⟨-, hmeas, hlo, -⟩ := hs
  have hle : p₁ ≤ (μ {ω | h ω x = h ω y}).toReal := hlo x y hxy
  have hs1 : (μ {ω | h ω x = h ω y}).toReal ≤ 1 :=
    measureReal_le_one
  rw [toReal_measure_bandCandidate μ (hmeas x y) b r]
  exact bandingProb_monotoneOn b r ⟨hp₁, hle.trans hs1⟩ ⟨ENNReal.toReal_nonneg, hs1⟩ hle

/-- **Far pairs rarely become candidates.** Let `h` be `(d₁, d₂, p₁, p₂)`-sensitive for the
probability measure `μ`, with `p₂ ≤ 1`. Under `b` bands of `r` rows with seeds drawn
independently, every pair at distance at least `d₂` becomes a candidate with probability at most
`1 - (1 - p₂ ^ r) ^ b`. The hypothesis `p₂ ≤ 1` is needed: every `(d₁, d₂, p₁, p₂)`-sensitive
family is also `(d₁, d₂, p₁, 2)`-sensitive, for which the bound is `0` when `b = 2` and
`r = 1`. -/
theorem bandCandidate_far [MeasurableSpace Ω] [Finite Y] {d : X → X → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → X → Y} {d₁ d₂ p₁ p₂ : ℝ}
    (hs : IsLocalitySensitive d μ h d₁ d₂ p₁ p₂) (hp₂ : p₂ ≤ 1) (b r : ℕ) {x y : X}
    (hxy : d₂ ≤ d x y) :
    (Measure.pi (fun _ : Fin b × Fin r => μ) (bandCandidate h b r x y)).toReal ≤
      bandingProb b r p₂ := by
  rw [isLocalitySensitive_iff] at hs
  obtain ⟨-, hmeas, -, hhi⟩ := hs
  have hle : (μ {ω | h ω x = h ω y}).toReal ≤ p₂ := hhi x y hxy
  have hs1 : (μ {ω | h ω x = h ω y}).toReal ≤ 1 :=
    measureReal_le_one
  rw [toReal_measure_bandCandidate μ (hmeas x y) b r]
  exact bandingProb_monotoneOn b r ⟨ENNReal.toReal_nonneg, hs1⟩
    ⟨ENNReal.toReal_nonneg.trans hle, hp₂⟩ hle

/-- **Banded MinHash.** On a finite linearly ordered universe `U`, draw one permutation for each
band `i : Fin b` and row `j : Fin r`, independently and uniformly, and hash a set by the minimum
of its permuted image, in `WithTop U`. Two sets `A` and `B` with nonempty union become a
candidate pair with probability `1 - (1 - J ^ r) ^ b`, where `J = |A ∩ B| / |A ∪ B|` is their
Jaccard similarity. The permutations carry the discrete measurable structure. This is the
banding of §3.4.1–3.4.2 of Leskovec, Rajaraman and Ullman, *Mining of Massive Datasets*,
2nd ed., 2014. -/
theorem toReal_measure_bandCandidate_minHash {U : Type*} [Finite U] [LinearOrder U] (b r : ℕ)
    (A B : Finset U) (hAB : (A ∪ B).Nonempty) :
    letI : MeasurableSpace (Equiv.Perm U) := ⊤
    (Measure.pi (fun _ : Fin b × Fin r => uniformOn (Set.univ : Set (Equiv.Perm U)))
        (bandCandidate minHash b r A B)).toReal =
      bandingProb b r (((A ∩ B).card : ℝ) / (A ∪ B).card) := by
  let _ : MeasurableSpace (Equiv.Perm U) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm U) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [toReal_measure_bandCandidate _ MeasurableSpace.measurableSet_top b r,
    uniformOn_minHash_collision A B hAB]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]


end Cslib.Algorithms.Lean.LocalitySensitiveHashing
