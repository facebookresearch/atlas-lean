/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least common multiple triples in sets of positive natural density

We average dilates over finite pools of primes, weighting integers by their reciprocals.
This gives two divisibility chains whose product grid has more occupied points than a set
without a least common multiple triple can contain.

## References

* T. F. Bloom, [*Erdős Problems*, 487](https://www.erdosproblems.com/487), resolution and
  reference to [Problem 447](https://www.erdosproblems.com/447) (read 10 December 2026).
* J. Balogh and A. Z. Wagner, [*On the number of union-free families*](https://arxiv.org/abs/1601.03659v1),
  §1, p. 1, for Kleitman's union-free family bound. The proof below is independent.
* UnsolvedMath Contributors, record UM-30006896 (`EP-487`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.LcmTripleDenseSetErdosProblem487Wanted

open Finset Filter
open scoped Topology

@[expose] public section

/-- Erdős Problem 487: every `A ⊆ ℕ` of positive natural density (`Set.HasPosDensity`) contains
distinct `a, b, c` with `lcm(a, b) = c`. -/
def positiveDensityHasLcmTriple : Prop :=
  ∀ A : Set ℕ, A.HasPosDensity →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Nat.lcm a b = c

private noncomputable def mass (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ Ioc 0 N, f n / n
private noncomputable abbrev total (N : ℕ) := mass N (fun _ ↦ 1)
private noncomputable def I (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
private noncomputable def V (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, I p n
private noncomputable def Z (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

private lemma mass_sum {ι} (N : ℕ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    mass N (fun n ↦ ∑ i ∈ s, g i n) = ∑ i ∈ s, mass N (g i) := by
  simp only [mass,Finset.sum_div]; rw [sum_comm]
private lemma mass_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) : mass N (fun n ↦ c * f n) = c * mass N f := by
  simp only [mass,mul_div_assoc,mul_sum]
private lemma mass_sub (N : ℕ) (f g : ℕ → ℝ) :
  mass N (fun n ↦ f n - g n) = mass N f - mass N g := by
  simp [mass,sub_div,sum_sub_distrib]
private lemma mass_add (N : ℕ) (f g : ℕ → ℝ) :
  mass N (fun n ↦ f n + g n) = mass N f + mass N g := by
  simp [mass,add_div,sum_add_distrib]
private lemma mass_le {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) : mass N f ≤ mass N g :=
  sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (h i) (Nat.cast_nonneg _)

private lemma total_unbounded : Tendsto total atTop atTop := by
  apply Real.tendsto_sum_range_one_div_nat_succ_atTop.congr
  intro n
  rw [total,mass,← Icc_add_one_left_eq_Ioc,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp [add_comm]

private lemma mass_multiple (N p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    mass N (fun n ↦ I p n * f n) = (1 / (p : ℝ)) * mass (N / p) (fun m ↦ f (p * m)) := by
  have he : ((Ioc 0 N).filter (p ∣ ·)) = (Ioc 0 (N / p)).image (p*·) := by
    ext n
    simp only [mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨hn,hle⟩,m,rfl⟩
      exact ⟨m,⟨Nat.pos_of_mul_pos_left hn,
        (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hle)⟩, rfl⟩
    · rintro ⟨m,⟨hm,hle⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp hm,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hle⟩,
        dvd_mul_right ..⟩
  unfold mass
  rw [mul_sum]
  calc
    _ = ∑ n ∈ (Ioc 0 N).filter (p ∣ ·), f n / n := by simp [I,sum_filter,ite_mul,ite_div]
    _ = _ := by
      rw [he,sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp h)]
      apply sum_congr rfl; intro i _; push_cast; ring

private lemma mom_upper (N p : ℕ) (hp : 0 < p) : mass N (I p) ≤ total N / p := by
  have h := mass_multiple N p hp (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h,one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self ..))
    (fun _ _ _ ↦ by positivity)

private lemma mom_lower (N p : ℕ) (hp : 0 < p) : total N / p - 1 ≤ mass N (I p) := by
  have h := mass_multiple N p hp (fun _ ↦ 1)
  simp only [mul_one,one_div_mul_eq_div] at h
  rw [h]; apply (sub_le_iff_le_add).mpr
  have hsplit := sum_Ioc_consecutive (fun i : ℕ ↦ 1 / (i : ℝ))
    (Nat.zero_le (N / p)) (Nat.div_le_self N p)
  have htail : ∑ i ∈ Ioc (N / p) N, 1 / (i : ℝ) ≤ p := calc
    _ ≤ ∑ _i ∈ Ioc (N / p) N, 1 / ((N / p:ℕ) + 1 : ℝ) := sum_le_sum fun i hi ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ioc.mp hi).1)
    _ ≤ (N : ℝ) / ((N / p:ℕ) + 1 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul,Nat.card_Ioc,mul_one_div]; gcongr; exact Nat.sub_le ..
    _ ≤ p := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.lt_mul_div_succ N hp).le)
  change total (N / p) + _ = total N at hsplit
  change total N / (p : ℝ) ≤ total (N / p) / p + 1
  field_simp; linarith

-- First and second moments for the number of prime divisors in a finite pool.
private lemma moment_bounds (P : Finset ℕ) (hs : ∀ p ∈ P, p.Prime) (N : ℕ) :
    total N * Z P - P.card ≤ mass N (V P)
      ∧ mass N (fun n ↦ (V P n) ^ 2) ≤ total N * (Z P ^2 + Z P) := by
  constructor
  · change _ ≤ mass N (fun n ↦ ∑ p ∈ P, I p n)
    rw [mass_sum]
    have h := sum_le_sum (s := P) fun p hp ↦ mom_lower N p (hs p hp).pos
    simpa [Z,sum_sub_distrib,div_eq_mul_inv,mul_sum] using h
  · have hpair {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) :
        mass N (fun n ↦ I p n * I q n) ≤ total N
          * ((1 / (p : ℝ)) * (1 / q) + (if p = q then (1 : ℝ) / p else 0)) := by
      by_cases he : p = q
      · subst q
        have hh : (fun n ↦ I p n * I p n) = I p := by funext n; simp [I]
        rw [hh,ite_eq_left rfl]; have := mom_upper N p (hs p hp).pos
        have hT : 0 ≤ total N := sum_nonneg fun i _ ↦ by positivity
        exact this.trans (by
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hT)
      · have hcop := (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr he
        have hh : (fun n ↦ I p n * I q n) = I (p * q) := by
          funext n
          have h : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
            ⟨fun hd ↦ ⟨(dvd_mul_right ..).trans hd,(dvd_mul_left ..).trans hd⟩,
            fun ⟨h₁,h₂⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h₁ h₂⟩
          simp only [I,h]; split_ifs <;> simp_all
        rw [hh,ite_eq_right he,add_zero]
        convert mom_upper N (p * q) (Nat.mul_pos (hs _ hp).pos (hs _ hq).pos) using 1
        push_cast; ring
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, mass N (fun n ↦ I p n * I q n) := by
        simp only [V,pow_two,sum_mul,mul_sum,← mass_sum]
        congr 1; funext n; apply sum_comm
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, total N
        * ((1 / (p : ℝ)) * (1 / q) + (if p = q then (1 : ℝ) / p else 0)) :=
        sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ hpair hp hq
      _ = _ := by simp [Z,pow_two,mul_add,← mul_sum,← sum_mul, sum_add_distrib]


private lemma total_pos {N : ℕ} (hN : 0 < N) : 0 < total N :=
  sum_pos (fun n hn ↦ one_div_pos.mpr (by exact_mod_cast (mem_Ioc.mp hn).1))
    ⟨1,mem_Ioc.mpr ⟨by decide,hN⟩⟩
private lemma mass_const (N : ℕ) (c : ℝ) : mass N (fun _ ↦ c) = c * total N := by
  simpa only [mul_one] using mass_mul N c (fun _ ↦ 1)
private lemma variance {P : Finset ℕ} (hs : ∀ p ∈ P, p.Prime) {N : ℕ} (hN : 2 * P.card ≤ total N) :
    mass N (fun n ↦ (V P n - Z P) ^ 2) ≤ 2 * total N * Z P := by
  obtain ⟨h₁,h₂⟩ := moment_bounds P hs N
  have hz : 0 ≤ Z P := sum_nonneg fun _ _ ↦ by positivity
  have he (n : ℕ) : (V P n - Z P) ^ 2 = (V P n) ^ 2 - 2 * Z P * V P n + (Z P) ^ 2 := by ring
  simp only [he]
  rw [mass_add,mass_sub,mass_mul,mass_const]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hz,mul_le_mul_of_nonneg_right hN hz]

private lemma large_pool (S : Finset ℕ) (C : ℝ) :
  ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ Disjoint P S ∧ C < Z P := by
  classical
  have ex : ∃ t : Finset Nat.Primes, C + Z S < ∑ p ∈ t, 1 / (p.val : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun i ↦ by positivity) h)
  obtain ⟨t,ht⟩ := ex
  let U := t.image (fun p : Nat.Primes ↦ p.val)
  have hu : Z U = ∑ p ∈ t, 1 / (p.val : ℝ) := sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
  refine ⟨U\S, fun p hp ↦ ?_,disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp h).2),?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hp).1; exact i.property
  · have hadd : Z (U\S) + Z (U∩S) = Z U := by
      unfold Z; rw [← sum_union (by exact disjoint_sdiff_self_left.mono_right inter_subset_right),
        sdiff_union_inter]
    have hle : Z (U∩S) ≤ Z S :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ by positivity)
    linarith

-- Some prime in a sufficiently large pool almost preserves the harmonic mass.
private lemma one_step {P : Finset ℕ} (hs : ∀ p ∈ P, p.Prime) {N : ℕ} (hN : 2 * P.card ≤ total N)
    {η : ℝ} (hη : 0 < η) (hZ : 2 / η ^ 2 < Z P) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc 0 1) :
    ∃ p ∈ P, mass N f - η * total N ≤ mass N (fun n ↦ f (p * n)) := by
  have hz : 0 < Z P := (by positivity : 0 < 2 / η ^ 2).trans hZ
  have htot : 0 ≤ total N := sum_nonneg fun _ _ ↦ by positivity
  have hmul : mass N (fun n ↦ f n * V P n)
    ≤ ∑ p ∈ P, (1 / (p : ℝ)) * mass N (fun n ↦ f (p * n)) := by
    simp only [V,mul_sum,mass_sum]
    apply sum_le_sum; intro p hp
    rw [show (fun n ↦ f n * I p n) = (fun n ↦ I p n * f n) by funext n; ring,
      mass_multiple _ _ (hs _ hp).pos]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self ..))
      (fun i _ _ ↦ div_nonneg (hf _).1 (Nat.cast_nonneg _))
  let c := η * Z P
  have hc := mul_pos hη hz
  have hpt n : 2 * c * (Z P * f n - f n * V P n) ≤ (V P n - Z P) ^ 2 + c ^ 2 := by
    have h := hf n
    nlinarith [sq_nonneg (V P n - Z P + c * f n),
      mul_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h.2))
        (show 0 ≤ 1 + f n by linarith [h.1])]
  have he := mass_le (N := N) hpt
  rw [mass_mul,mass_sub,mass_mul,mass_add,mass_const] at he
  have hvar := variance hs hN
  have hZ' := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hZ
  have bound : Z P * (mass N f - η * total N) ≤ mass N (fun n ↦ f n * V P n) := by
    dsimp [c] at he
    apply (le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (η * Z P)))
    nlinarith only [he,hvar,mul_le_mul_of_nonneg_right hZ'.le (mul_nonneg htot hz.le)]
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := P) (by by_contra! hh; simp [hh,Z] at hz) (fun p hp ↦
    mul_lt_mul_of_pos_left (h p hp) (one_div_pos.mpr (by exact_mod_cast (hs p hp).pos : (0 : ℝ)<p)))
  rw [← sum_mul] at hlt; exact (bound.trans hmul).not_gt hlt

private def pre (N : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Ioc 0 N, f n
-- Summation by parts transfers a positive natural density to a logarithmic mass bound.
private lemma abel_nonneg (f : ℕ → ℝ) (h : ∀ N, 0 ≤ pre N f) (N : ℕ) : 0 ≤ mass N f := by
  have aux (n : ℕ) : pre n f / (n + 1) ≤ mass n f := by
    induction n with
    | zero => simp [pre,mass]
    | succ n ih =>
      have hdiv : pre (n + 1) f / ((n + 1:ℕ) + 1 : ℝ) ≤ pre (n + 1) f / (n + 1:ℕ) :=
        div_le_div_of_nonneg_left (h _) (by positivity) (by linarith)
      apply hdiv.trans
      simp only [pre,mass,sum_Ioc_succ_top (Nat.zero_le n),add_div,Nat.cast_add,Nat.cast_one]
      exact add_le_add ih le_rfl
  exact (div_nonneg (h _) (by positivity)).trans (aux N)

private noncomputable def ind (A : Set ℕ) (n : ℕ) : ℝ := by classical exact if n ∈ A then 1 else 0
private lemma ind_bounds (A : Set ℕ) (n : ℕ) : ind A n ∈ Set.Icc 0 1 := by
  unfold ind; split <;> norm_num
private lemma pos_mass {A : Set ℕ} (hA : A.HasPosDensity) :
    ∃ δ > 0, ∀ᶠ N : ℕ in atTop, δ * total N ≤ mass N (ind A) := by
  classical
  obtain ⟨a,ha,H⟩ := hA
  obtain ⟨K,hK⟩ := eventually_atTop.mp (H.eventually_const_lt (show a / 2 < a by linarith))
  let b := a / 2
  let C := 1 + b * K
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpre (n : ℕ) : b * n - C ≤ pre n (ind A) := by
    by_cases hn : K ≤ n ∧ 0 < n
    · let s := (Ioc 0 n).filter (· ∈ A)
      have hsub : A ∩ Set.Iio n ⊆ insert 0 (s:Set ℕ) := by
        intro j ⟨hj,hle⟩; rcases j.eq_zero_or_pos with rfl|h
        · exact Set.mem_insert ..
        · exact Set.mem_insert_of_mem _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hle.le⟩,hj⟩)
      have hcard : (A ∩ Set.Iio n).ncard ≤ s.card + 1 :=
        (Set.ncard_le_ncard hsub).trans (by simpa using Set.ncard_insert_le 0 (s:Set ℕ))
      have hh := hK n hn.1
      simp only [Set.partialDensity,Set.inter_univ,Set.univ_inter,Set.ncard_Iio_nat] at hh
      have hv := (lt_div_iff₀ (by exact_mod_cast hn.2 : (0 : ℝ)<n)).mp hh
      have he : pre n (ind A) = s.card := by simp [pre, ind, s]
      rw [he]; change b * n < _ at hv
      have hc : (1 : ℝ) ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
      have hh' : ((A ∩ Set.Iio n).ncard : ℝ) ≤ (s.card : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · have hle : n ≤ K := by omega
      have hnn : 0 ≤ pre n (ind A) := sum_nonneg fun i _ ↦ (ind_bounds A i).1
      dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hb.le]
  let correction (n : ℕ) := if n = 1 then C else 0
  let g (n : ℕ) := ind A n - b + correction n
  have hg n : 0 ≤ pre n g := by
    by_cases hn : n = 0
    · simp [hn,pre]
    · have hc : pre n correction = C := by simp [pre,correction, hn]
      have he : pre n g = pre n (ind A) - (n : ℝ) * b + pre n correction := by
        simp [pre,g,sum_add_distrib,sum_sub_distrib]
      rw [he,hc]; linarith [hpre n]
  refine ⟨b / 2,by positivity,?_⟩
  filter_upwards [total_unbounded.eventually_ge_atTop (2 * C / b),
    eventually_ge_atTop 1] with N hN hN₁
  have h := abel_nonneg g hg N
  have hc : mass N correction = C := by simp [mass,correction,ite_div,show N ≠ 0 by omega]
  change 0 ≤ mass N (fun n ↦ ind A n - b + correction n) at h
  rw [mass_add,mass_sub,mass_const,hc] at h
  nlinarith [(div_le_iff₀ hb).mp hN]

private lemma chain {P : Finset ℕ} (hs : ∀ p ∈ P, p.Prime) {N : ℕ} (hN : 2 * P.card ≤ total N)
    {η : ℝ} (hη : 0 < η) (hZ : 2 / η ^ 2 < Z P) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc 0 1) :
    ∃ v : ℕ → ℕ, v 0 = 1 ∧ StrictMono v ∧ (∀ i, ∃ p ∈ P, v (i + 1) = p * v i) ∧
      ∀ i, mass N f - i * η * total N ≤ mass N (fun n ↦ f (v i * n)) := by
  classical
  have ex (a : ℕ) := one_step hs hN hη hZ (fun n ↦ f (a * n)) (fun n ↦ hf _)
  let p (a : ℕ) := (ex a).choose
  have hh (a) := (ex a).choose_spec
  let v : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 1 (fun _ a ↦ p a * a)
  have hv (i) : v (i + 1) = p (v i) * v i := rfl
  have hpos (i) : 0 < v i := by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => rw [hv]; exact Nat.mul_pos (hs _ (hh _).1).pos ih
  refine ⟨v,rfl,strictMono_nat_of_lt_succ (fun i ↦ ?_),fun i ↦ ⟨_,(hh _).1,hv _⟩,?_⟩
  · rw [hv]
    have hx : (p (v i)).Prime := (hh (v i)).1 |> hs _
    exact (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hx.one_lt (hpos i))
  · intro i; induction i with
    | zero => simp [v]
    | succ i ih =>
      have h := (hh (v i)).2
      change _ ≤ mass N (fun n ↦ f (v i * (p (v i) * n))) at h
      rw [hv]; simp_rw [mul_assoc, Nat.mul_left_comm (p (v i))] -- normalize if needed
      push_cast; linarith

private lemma chain_dvd {v : ℕ → ℕ} {P : Finset ℕ} (h : ∀ i, ∃ p ∈ P, v (i + 1) = p * v i)
    {i j : ℕ} (hij : i ≤ j) : v i ∣ v j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => obtain ⟨p, _, e⟩ := h j; exact ih.trans (e ▸ dvd_mul_left ..)

private lemma chain_coprime {u v : ℕ → ℕ} {P Q : Finset ℕ} (hu₀ : u 0 = 1) (hv₀ : v 0 = 1)
    (hu : ∀ i, ∃ p ∈ P, u (i + 1) = p * u i) (hv : ∀ j, ∃ q ∈ Q, v (j + 1) = q * v j)
    (hc : ∀ p ∈ P, ∀ q ∈ Q, p.Coprime q) (i j : ℕ) : (u i).Coprime (v j) := by
  have h (p) (hp : p ∈ P) : p.Coprime (v j) := by
    induction j with
    | zero => simp [hv₀]
    | succ j ih =>
      obtain ⟨q,hq,e⟩ := hv j
      rw [e,Nat.coprime_mul_iff_right]; exact ⟨hc p hp q hq,ih⟩
  induction i with
  | zero => simp [hu₀]
  | succ i ih => obtain ⟨p,hp,e⟩ := hu i; rw [e,Nat.coprime_mul_iff_left]; exact ⟨h p hp,ih⟩

private def Triple (A : Set ℕ) := ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Nat.lcm a b = c

-- Without an lcm triple, every occupied point must be first in its row or its column.
private lemma grid_bound {A : Set ℕ} (hA : ¬ Triple A) {u v : ℕ → ℕ}
  (hu : StrictMono u) (hv : StrictMono v)
    (hup : ∀ i, 0 < u i) (hvp : ∀ i, 0 < v i) (hud : ∀ {i j}, i ≤ j → u i ∣ u j)
    (hvd : ∀ {i j}, i ≤ j → v i ∣ v j) (hc : ∀ i j, (u i).Coprime (v j)) (k n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range k, ∑ j ∈ range k, ind A (u i * (v j * n)) ≤ 2 * k := by
  classical
  let F i j := u i * (v j * n)
  let row (i j : ℕ) := F i j ∈ A ∧ ∀ l < j, F i l ∉ A
  let col (i j : ℕ) := F i j ∈ A ∧ ∀ l < i, F l j ∉ A
  have cover i j (h : F i j ∈ A) : row i j ∨ col i j := by
    by_contra! hbad
    have ⟨a,ha,haA⟩ : ∃ a < i, F a j ∈ A := by by_contra! he; exact hbad.2 ⟨h,he⟩
    have ⟨b,hb,hbA⟩ : ∃ b < j, F i b ∈ A := by by_contra! he; exact hbad.1 ⟨h,he⟩
    have h₁ : F a j < F i j := Nat.mul_lt_mul_of_pos_right (hu ha) (Nat.mul_pos (hvp _) hn)
    have h₂ : F i b < F i j :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (hv hb) hn) (hup _)
    have hL : (u a * v j).lcm (u i * v b) = u i * v j := by
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd (Nat.mul_dvd_mul (hud ha.le) (dvd_refl _))
          (Nat.mul_dvd_mul (dvd_refl _) (hvd hb.le))
      · exact (hc i j).mul_dvd_of_dvd_of_dvd ((dvd_mul_right ..).trans (Nat.dvd_lcm_right ..))
          ((dvd_mul_left ..).trans (Nat.dvd_lcm_left ..))
    have he : (F a j).lcm (F i b) = F i j := by
      simpa only [F,← mul_assoc,Nat.lcm_mul_right] using congrArg (· * n) hL
    exact hA ⟨_,haA,_,hbA,_,h,fun e ↦ h₂.ne (by simpa [e] using he),h₂.ne,h₁.ne,he⟩
  have one {f : ℕ → Prop} [DecidablePred f] (hf : ∀ a b, a < b → f a → ¬f b) :
      (∑ i ∈ range k, if f i then (1 : ℝ) else 0) ≤ 1 := by
    have h : ((range k).filter f).card ≤ 1 := card_le_one.mpr (fun a ha b hb ↦ by
      rcases lt_trichotomy a b with e|rfl|e
      · exact False.elim (hf _ _ e (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      · rfl
      · exact False.elim (hf _ _ e (mem_filter.mp hb).2 (mem_filter.mp ha).2))
    simpa using ((by exact_mod_cast h) : (((range k).filter f).card : ℝ) ≤ (1 : ℝ))
  have hr i : (∑ j ∈ range k, if row i j then (1 : ℝ) else 0) ≤ 1 :=
    one (fun _ _ e ha hb ↦ hb.2 _ e ha.1)
  have hcol j : (∑ i ∈ range k, if col i j then (1 : ℝ) else 0) ≤ 1 :=
    one (fun _ _ e ha hb ↦ hb.2 _ e ha.1)
  calc
    _ ≤ ∑ i ∈ range k, ∑ j ∈ range k,
      ((if row i j then 1 else 0) + (if col i j then 1 else 0) : ℝ) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      change ind A (F i j) ≤ _
      have hhit := cover i j
      dsimp [ind]; split_ifs <;> norm_num; tauto
    _ = (∑ i ∈ range k, ∑ j ∈ range k, if row i j then 1 else 0) +
        ∑ j ∈ range k, ∑ i ∈ range k, if col i j then 1 else 0 := by
          simp only [sum_add_distrib]; rw [sum_comm (f := fun i j ↦ if col i j then (1 : ℝ) else 0)]
    _ ≤ 2 * k := by
      have h₁ := sum_le_sum (s := range k) (fun i _ ↦ hr i)
      have h₂ := sum_le_sum (s := range k) (fun j _ ↦ hcol j)
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h₁ h₂
      linarith

private lemma main (A : Set ℕ) (hA : A.HasPosDensity) : Triple A := by
  classical
  by_contra hnot
  obtain ⟨δ,hδ,hden⟩ := pos_mass hA
  obtain ⟨k,hk⟩ := exists_nat_gt (8 / δ)
  have hk' : 0 < (k : ℝ) := (by positivity : 0 < 8 / δ).trans hk
  let η := δ / (4 * k)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨P,hP,_,hZP⟩ := large_pool ∅ (2 / η ^ 2)
  obtain ⟨Q,hQ,hPQ,hZQ⟩ := large_pool P (2 / η ^ 2)
  obtain ⟨N,hN,hp,hq,hn⟩ := (hden.and ((total_unbounded.eventually_ge_atTop (2 * P.card)).and
    ((total_unbounded.eventually_ge_atTop (2 * Q.card)).and (eventually_ge_atTop 1)))).exists
  have hN₀ := total_pos hn
  obtain ⟨u,hu₀,hu,huP,hub⟩ := chain hP hp hη hZP (ind A) (ind_bounds A)
  let g (n : ℕ) := (∑ i ∈ range k, ind A (u i * n)) / k
  have hg n : g n ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ (ind_bounds A _).1) hk'.le,(div_le_one hk').mpr ?_⟩
    simpa using sum_le_sum (s := range k) fun i _ ↦ (ind_bounds A (u i * n)).2
  have hgm : δ * total N - k * η * total N ≤ mass N g := by
    have hh := sum_le_sum (s := range k) (f := fun _ ↦ δ * total N - k * η * total N)
      (g := fun i ↦ mass N (fun n ↦ ind A (u i * n))) (by
      intro i hi; have he : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
      linarith only [hN,hub i,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hη.le) hN₀.le])
    have he : mass N g = (∑ i ∈ range k, mass N (fun n ↦ ind A (u i * n))) / k := by
      change mass N (fun n ↦ (∑ i ∈ range k, ind A (u i * n)) / k) = _
      simp only [div_eq_inv_mul,mass_mul,mass_sum]
    rw [he,le_div_iff₀ hk',mul_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using hh
  obtain ⟨v,hv₀,hv,hvQ,hvb⟩ := chain hQ hq hη hZQ g hg
  have hsum := sum_le_sum (s := range k) (f := fun _ ↦ δ * total N - 2 * k * η * total N)
    (g := fun j ↦ mass N (fun n ↦ g (v j * n))) (by
    intro j hj; have he : (j : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hj).le
    linarith only [hgm,hvb j,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hη.le) hN₀.le])
  have cup (i) (j) := chain_coprime hu₀ hv₀ huP hvQ
    (fun p hp q hq ↦ (Nat.coprime_primes (hP _ hp) (hQ _ hq)).mpr
    (fun he ↦ disjoint_left.mp hPQ hq (he ▸ hp))) i j
  have hb : (∑ j ∈ range k, mass N (fun n ↦ g (v j * n))) ≤ 2 * total N := by
    rw [← mass_sum, ← mass_const]
    apply sum_le_sum; intro n hn'
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [g,← Finset.sum_div]
    rw [div_le_iff₀ hk',sum_comm]
    exact grid_bound hnot hu hv (fun i ↦ by have h := hu.monotone (Nat.zero_le i); omega)
      (fun j ↦ by have h := hv.monotone (Nat.zero_le j); omega) (fun h ↦ chain_dvd huP h)
      (fun h ↦ chain_dvd hvQ h) cup k n (mem_Ioc.mp hn').1
  have hb' := hsum.trans hb
  simp only [sum_const,card_range,nsmul_eq_mul] at hb'
  have heta : (k : ℝ) * η = δ / 4 := by dsimp [η]; field_simp
  have hkδ := (div_lt_iff₀ hδ).mp hk
  rw [show 2 * (k : ℝ) * η = δ / 2 by linarith [heta]] at hb'
  nlinarith only [hb',mul_lt_mul_of_pos_right hkδ hN₀, hN₀]

/--
**Sets of positive density contain a least common multiple of two of their elements.**
Every set $A$ of natural numbers having a positive natural density (the proportion of $A$ among
$0, 1, \dots, N-1$ converges to some $\alpha > 0$) contains distinct $a, b, c$ with
$\operatorname{lcm}(a, b) = c$.

It asserts the proposition [Erdős Problem 487 (least common multiples in sets of positive
density)](positive-density-has-lcm-triple.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #487, https://www.erdosproblems.com/487 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This is true, a consequence of the
  positive solution to [447] by Kleitman [Kl71].").
- T. F. Bloom, Erdős Problems, Problem #447, https://www.erdosproblems.com/447.
- D. Kleitman, Collections of subsets containing no two sets and their union, Proceedings of the LA
  Meeting AMS (1971), 153–155.
-/
public theorem positiveDensityHasLcmTriple_holds : positiveDensityHasLcmTriple := main

end
end MathlibExt.NumberTheory.LcmTripleDenseSetErdosProblem487Wanted
