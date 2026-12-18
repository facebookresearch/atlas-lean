/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Converse of the information limit for `L`-wise samples on rings

`ringCliques_worstCaseError_tendsto_one` proves that the worst-case error tends to one below
the threshold of Chen, Kamath, Suh and Tse, *Community Recovery in Graphs with Locality*
(Theorem 5, converse).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open MathlibExt.InformationTheory
open scoped NNReal ENNReal Nat

private noncomputable def affinity (s : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  a ^ s * b ^ (1 - s)

private lemma affinity_mul (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) (a b c d : ℝ≥0∞) :
    affinity s (a * b) (c * d) = affinity s a c * affinity s b d := by
  simp only [affinity, ENNReal.mul_rpow_of_nonneg _ _ hs,
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht)]
  ac_rfl

private lemma affinity_self (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) (a : ℝ≥0∞) :
    affinity s a a = a := by
  rw [affinity, ← ENNReal.rpow_add_of_nonneg _ _ hs (sub_nonneg.mpr ht)]
  ring_nf
  exact ENNReal.rpow_one a

private lemma affinity_list {A : Type*} (f g : A → ℝ≥0∞) (l : List A) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    affinity s (l.map f).prod (l.map g).prod = (l.map fun a => affinity s (f a) (g a)).prod := by
  induction l with
  | nil => simp [affinity]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [affinity_mul s hs ht, ih]

private lemma poisson_affinity {A : Type*} [Fintype A] (p q : PMF A) (lam : ℝ≥0)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ a, affinity s (p a) (q a) = ENNReal.ofReal c) :
    (∑' l : List A, affinity s (poissonSamples lam p l) (poissonSamples lam q l)) =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * (c - 1))) := by
  have hp (l : List A) :
      affinity s (poissonSamples lam p l) (poissonSamples lam q l) =
        ENNReal.ofReal (Real.exp (-lam) * lam ^ l.length / (l.length)!) *
          (l.map fun a => affinity s (p a) (q a)).prod := by
    rw [poissonSamples_apply, poissonSamples_apply, affinity_mul s hs ht,
      affinity_self s hs ht, affinity_list p q l hs ht]
  simp_rw [hp]
  rw [← (List.equivSigmaTuple (α := A)).symm.tsum_eq, tsum_sigma']
  have hsum (k : ℕ) :
      (∑' f : Fin k → A,
          ENNReal.ofReal (Real.exp (-lam) * lam ^ (List.ofFn f).length /
            ((List.ofFn f).length)!) *
          ((List.ofFn f).map fun a => affinity s (p a) (q a)).prod) =
        ENNReal.ofReal (Real.exp (-lam) * ((lam : ℝ) * c) ^ k / k !) := by
    simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, tsum_fintype,
      ← Finset.mul_sum, Function.comp_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin k) a => affinity s (p a) (q a))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h, ← ENNReal.ofReal_pow hc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  change (∑' k : ℕ, ∑' f : Fin k → A,
      ENNReal.ofReal (Real.exp (-lam) * lam ^ (List.ofFn f).length / ((List.ofFn f).length)!) *
        ((List.ofFn f).map fun a => affinity s (p a) (q a)).prod) = _
  simp_rw [hsum]
  have hseries : HasSum (fun k : ℕ => Real.exp (-(lam : ℝ)) * ((lam : ℝ) * c) ^ k / k !)
      (Real.exp ((lam : ℝ) * (c - 1))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * c)).mul_left
      (Real.exp (-(lam : ℝ))) using 1
    · funext k
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hseries.summable, hseries.tsum_eq]

section Incidence

variable {n r L : ℕ}

private def vertices (e : Fin L → Fin n) : Finset (Fin n) := Finset.univ.image e

private lemma mem_vertices {e : Fin L → Fin n} {v : Fin n} :
    v ∈ vertices e ↔ ∃ i, e i = v := by simp [vertices]

private lemma clique_properties (e : ringCliques n r L) :
    StrictMono e.1 ∧ ∀ a b, a ≠ b → (ringGraph n r).Adj (e.1 a) (e.1 b) :=
  (Finset.mem_filter.mp e.2).2

private lemma card_vertices (e : ringCliques n r L) : (vertices e.1).card = L := by
  simp [vertices, Finset.card_image_of_injective _ (clique_properties e).1.injective]

private def incident (v : Fin n) : Finset (ringCliques n r L) :=
  Finset.univ.filter fun e => v ∈ vertices e.1

private lemma card_incident_le [NeZero n] (v w : Fin n) :
    (incident (r := r) (L := L) v).card ≤ (incident (r := r) (L := L) w).card := by
  classical
  let a := w - v
  let T : Fin n ≃ Fin n := Equiv.addRight a
  have hT (x y : Fin n) : (ringGraph n r).Adj (T x) (T y) ↔ (ringGraph n r).Adj x y := by
    change (T x ≠ T y ∧ _) ↔ (x ≠ y ∧ _)
    simp [T, add_sub_add_right_eq_sub]
  have hTw : T v = w := by simp [T, a]
  let shifted (e : ringCliques n r L) := (vertices e.1).map T.toEmbedding
  have hcard (e : ringCliques n r L) : (shifted e).card = L := by
    simp [shifted, card_vertices]
  let f (e : ringCliques n r L) := (shifted e).orderEmbOfFin (hcard e)
  have hmem (e : ringCliques n r L) : vertices (f e) = shifted e :=
    Finset.image_orderEmbOfFin_univ _ _
  have hclique (e : ringCliques n r L) : (f e : Fin L → Fin n) ∈ ringCliques n r L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f e).strictMono, fun i j hij => ?_⟩
    have hpos (i : Fin L) : f e i ∈ shifted e := Finset.orderEmbOfFin_mem _ _ i
    obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp (hpos i)
    obtain ⟨y, hy, hyj⟩ := Finset.mem_map.mp (hpos j)
    obtain ⟨b, rfl⟩ := mem_vertices.mp hx
    obtain ⟨c, rfl⟩ := mem_vertices.mp hy
    change T (e.1 b) = f e i at hxi
    change T (e.1 c) = f e j at hyj
    rw [← hxi, ← hyj, hT]
    exact (clique_properties e).2 b c (fun h => hij ((f e).injective
      (hxi.symm.trans ((congrArg (T ∘ e.1) h).trans hyj))))
  apply Finset.card_le_card_of_injOn (f := fun e => (⟨f e, hclique e⟩ : ringCliques n r L))
  · intro e he
    have hv : v ∈ vertices e.1 := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change w ∈ vertices (f e)
    rw [hmem, ← hTw]
    exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
  · intro e _ e' _ he
    have hv : shifted e = shifted e' := by
      exact (hmem e).symm.trans ((congrArg (vertices ∘ Subtype.val) he).trans (hmem e'))
    have hverts : vertices e.1 = vertices e'.1 := Finset.map_injective _ hv
    apply Subtype.ext
    have heq (g : ringCliques n r L) :
        g.1 = (vertices g.1).orderEmbOfFin (card_vertices g) :=
      Finset.orderEmbOfFin_unique _ (fun i => mem_vertices.mpr ⟨i, rfl⟩)
        (clique_properties g).1
    rw [heq e, heq e']
    exact funext fun i => by simp [Finset.orderEmbOfFin_apply, hverts]

private lemma incidence_identity [NeZero n] (v : Fin n) :
    n * (incident (r := r) (L := L) v).card = L * (ringCliques n r L).card := by
  classical
  have hcard (w : Fin n) :
      (incident (r := r) (L := L) w).card = (incident (r := r) (L := L) v).card :=
    le_antisymm (card_incident_le w v) (card_incident_le v w)
  calc n * (incident (r := r) (L := L) v).card = ∑ w : Fin n, (incident (r := r)
      (L := L) w).card := by simp [hcard]
    _ = ∑ w : Fin n, ∑ e : ringCliques n r L, if w ∈ vertices e.1 then 1 else 0 := by
      simp [incident]
    _ = ∑ e : ringCliques n r L, ∑ w : Fin n, if w ∈ vertices e.1 then 1 else 0 :=
      Finset.sum_comm
    _ = L * (ringCliques n r L).card := by
      simp [card_vertices, mul_comm]

end Incidence

section Alphabet

private def xorEquiv {A : Type*} (x : A → Bool) : (A → Bool) ≃ (A → Bool) :=
  (show Function.Involutive (fun y : A → Bool => fun i => xor (y i) (x i)) from
    fun y => funext fun i => by
      change xor (xor (y i) (x i)) (x i) = y i
      cases x i <;> cases y i <;> rfl).toPerm _

private lemma sample_xor {L : ℕ} (p : unitInterval) (x t y : Fin L → Bool) :
    lwiseSample p (xorEquiv t x) (xorEquiv t y) = lwiseSample p x y := by
  have h (i : Fin L) : xor (xor (y i) (t i)) (xor (x i) (t i)) = xor (y i) (x i) := by
    cases t i <;> cases x i <;> cases y i <;> rfl
  have hx (i : Fin L) : xorEquiv t x i = xor (x i) (t i) := rfl
  have hy (i : Fin L) : xorEquiv t y i = xor (y i) (t i) := rfl
  simp only [lwiseSample, PMF.ofFintype_apply, hx, hy, h]

private lemma sample_reindex {L : ℕ} (p : unitInterval) (j : Fin L ≃ Fin L)
    (x y : Fin L → Bool) :
    lwiseSample p (x ∘ j) (y ∘ j) = lwiseSample p x y := by
  simp only [lwiseSample, PMF.ofFintype_apply, Function.comp_apply]
  rw [Equiv.prod_comp j (fun i => flipMass p (xor (y i) (x i))),
    Equiv.prod_comp j (fun i => flipMass p (!xor (y i) (x i)))]

private def readings (k : ℕ) : (Bool × Finset (Fin k)) ≃ (Fin (k + 1) → Bool) := by
  classical
  refine
    { toFun := fun z => Fin.cons z.1 (fun i => xor z.1 (decide (i ∈ z.2)))
      invFun := fun y => (y 0, Finset.univ.filter fun i => xor (y 0) (y i.succ) = true)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨b, S⟩
    refine Prod.ext rfl ?_
    ext i
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b <;> by_cases hi : i ∈ S <;> simp [hi]
  · intro y
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp only [Fin.cons_succ, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y 0 <;> cases y j.succ <;> decide

private noncomputable def alphabetMass (k : ℕ) (p : ℝ) (b : Bool) (i : ℕ) : ℝ :=
  let a := p ^ i * (1 - p) ^ (k - i)
  let d := (1 - p) ^ i * p ^ (k - i)
  if b then p * a + (1 - p) * d else (1 - p) * a + p * d

private lemma alphabetMass_pos {k : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (b : Bool) (i : ℕ) : 0 < alphabetMass k p b i := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  cases b <;> simp only [alphabetMass, Bool.false_eq_true, ↓reduceIte] <;> positivity

private lemma sample_readings (k : ℕ) (p : unitInterval) (b c : Bool) (S : Finset (Fin k)) :
    lwiseSample p (Fin.cons c (fun _ => false)) (readings k (b, S)) =
      ENNReal.ofReal (2⁻¹ * alphabetMass k p c S.card) := by
  classical
  have hpow (z : Bool) :
      (∏ i : Fin k, flipMass p (xor z (decide (i ∈ S)))) =
        flipMass p (!z) ^ S.card * flipMass p z ^ (k - S.card) := by
    have h (i : Fin k) : flipMass p (xor z (decide (i ∈ S))) =
        if i ∈ S then flipMass p (!z) else flipMass p z := by
      by_cases hi : i ∈ S <;> cases z <;> simp [hi]
    simp_rw [h]
    rw [Finset.prod_ite]
    have hc : (Finset.univ.filter fun i => i ∉ S) = Sᶜ := by ext i; simp
    simp [Finset.prod_const, hc, Finset.card_compl]
  have hx (i : Fin k) : (!xor b (decide (i ∈ S))) = xor (!b) (decide (i ∈ S)) :=
    (Bool.not_xor _ _).symm
  simp only [lwiseSample, PMF.ofFintype_apply, Fin.prod_univ_succ, readings,
    Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Bool.xor_false, hx, hpow]
  have h0 := unitInterval.nonneg p
  have h1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  cases b <;> cases c <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, flipMass,
      alphabetMass, Bool.false_eq_true, ↓reduceIte] <;>
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num] <;>
    simp only [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_pow h1,
      ← ENNReal.ofReal_mul (pow_nonneg h0 S.card), ← ENNReal.ofReal_mul (pow_nonneg h1 S.card),
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹)] <;>
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] <;>
    congr 1 <;> ring

private lemma sum_finset_card (k : ℕ) (f : ℕ → ℝ) :
    (∑ S : Finset (Fin k), f S.card) = ∑ i : Fin (k + 1), (k.choose i : ℝ) * f i := by
  classical
  let size (S : Finset (Fin k)) : Fin (k + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
  rw [← Finset.sum_fiberwise Finset.univ size (fun S => f S.card)]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : Finset.univ.filter (fun S => size S = i) =
      (Finset.univ : Finset (Fin k)).powersetCard i := by
    ext S
    simp [Finset.mem_powersetCard, size, Fin.ext_iff]
  rw [hfilter, Finset.sum_congr rfl (g := fun _ => f i), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact fun S hS => congrArg f (Finset.mem_powersetCard.mp hS).2

private lemma binomial_mixtures (k : ℕ) (p : ℝ) (i : Fin (k + 1)) :
    lwiseP0 (k + 1) p i = (k.choose i : ℝ) * alphabetMass k p false i ∧
    lwiseP1 (k + 1) p i = (k.choose i : ℝ) * alphabetMass k p true i := by
  constructor <;>
    simp only [lwiseP0, lwiseP1, binomialMass, alphabetMass, Nat.add_sub_cancel,
      Bool.false_eq_true, ↓reduceIte, sub_sub_cancel] <;> ring

private lemma mixture_pos {k : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (i : Fin (k + 1)) :
    0 < lwiseP0 (k + 1) p i ∧ 0 < lwiseP1 (k + 1) p i := by
  obtain ⟨hP, hQ⟩ := binomial_mixtures k p i
  rw [hP, hQ]
  have hchoose : (0 : ℝ) < k.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  exact ⟨mul_pos hchoose (alphabetMass_pos h0 h1 _ _),
    mul_pos hchoose (alphabetMass_pos h0 h1 _ _)⟩

private lemma affinity_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    affinity s (ENNReal.ofReal a) (ENNReal.ofReal b) =
      ENNReal.ofReal (a ^ s * b ^ (1 - s)) := by
  rw [affinity, ENNReal.ofReal_rpow_of_nonneg ha hs,
    ENNReal.ofReal_rpow_of_nonneg hb (sub_nonneg.mpr ht),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _)]

private lemma sample_affinity {k : ℕ} {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (x : Fin (k + 1) → Bool) (j : Fin (k + 1))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (∑ y, affinity s (lwiseSample p x y)
      (lwiseSample p (Function.update x j (!x j)) y)) =
      ENNReal.ofReal (chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) s) := by
  classical
  let T := Equiv.swap j 0
  let e : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
    (Equiv.arrowCongr T (Equiv.refl Bool)).trans (xorEquiv x)
  have hbase (y : Fin (k + 1) → Bool) :
      lwiseSample p x (e y) =
        lwiseSample p (Fin.cons (α := fun _ => Bool) false (fun _ => false)) y := by
    have hzero : xorEquiv x (Fin.cons (α := fun _ => Bool) false (fun _ => false)) = x := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [xorEquiv]
    change lwiseSample p x (xorEquiv x (y ∘ T.symm)) = _
    rw [show lwiseSample p x (xorEquiv x (y ∘ T.symm)) =
      lwiseSample p (Fin.cons (α := fun _ => Bool) false (fun _ => false)) (y ∘ T.symm) by
        simpa only [hzero] using
          sample_xor p (Fin.cons (α := fun _ => Bool) false (fun _ => false)) x (y ∘ T.symm)]
    have hz : Fin.cons (α := fun _ => Bool) false (fun _ => false) ∘ T.symm =
        Fin.cons (α := fun _ => Bool) false (fun _ => false) := by
      funext i
      have hc (i : Fin (k + 1)) : Fin.cons (α := fun _ => Bool) false (fun _ => false) i = false :=
        Fin.cases (motive := fun i =>
          Fin.cons (α := fun _ => Bool) false (fun _ => false) i = false) rfl (fun _ => rfl) i
      simp [hc]
    calc
      lwiseSample p _ (y ∘ T.symm) =
          lwiseSample p (Fin.cons (α := fun _ => Bool) false (fun _ => false) ∘ T.symm)
            (y ∘ T.symm) := by rw [hz]
      _ = _ := sample_reindex p T.symm _ _
  have hflip (y : Fin (k + 1) → Bool) :
      lwiseSample p (Function.update x j (!x j)) (e y) =
        lwiseSample p (Fin.cons (α := fun _ => Bool) true (fun _ => false)) y := by
    have hlabel : xorEquiv x (Fin.cons (α := fun _ => Bool) true (fun _ => false) ∘ T.symm) =
        Function.update x j (!x j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [xorEquiv, T]
      · have hj : T.symm i ≠ 0 := by
          intro hh
          apply hi
          rw [← T.apply_symm_apply i, hh]
          simp [T]
        have hf (i : Fin (k + 1)) (h : i ≠ 0) :
            Fin.cons (α := fun _ => Bool) true (fun _ => false) i = false := by
          refine Fin.cases (motive := fun i => i ≠ 0 →
            Fin.cons (α := fun _ => Bool) true (fun _ => false) i = false)
            (fun h => (h rfl).elim) (fun _ _ => rfl) i h
        simp [xorEquiv, Function.comp_def, hf _ hj, hi]
    change lwiseSample p _ (xorEquiv x (y ∘ T.symm)) = _
    calc
      lwiseSample p _ (xorEquiv x (y ∘ T.symm)) =
          lwiseSample p (Fin.cons (α := fun _ => Bool) true (fun _ => false) ∘ T.symm)
            (y ∘ T.symm) := by
        simpa only [hlabel] using sample_xor p
          (Fin.cons (α := fun _ => Bool) true (fun _ => false) ∘ T.symm) x (y ∘ T.symm)
      _ = _ := sample_reindex p T.symm _ _
  rw [← Equiv.sum_comp e]
  simp_rw [hbase, hflip]
  rw [← Equiv.sum_comp (readings k), Fintype.sum_prod_type]
  have hp (b : Bool) (i : ℕ) := (alphabetMass_pos (k := k) h0 h1 b i).le
  have hcoef (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      (c * a) ^ s * (c * b) ^ (1 - s) = c * (a ^ s * b ^ (1 - s)) := by
    rw [Real.mul_rpow hc ha, Real.mul_rpow hc hb, mul_mul_mul_comm,
      ← Real.rpow_add' hc (by ring_nf; norm_num), show s + (1 - s) = 1 by ring, Real.rpow_one]
  let f (i : ℕ) := (alphabetMass k p false i) ^ s * (alphabetMass k p true i) ^ (1 - s)
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (Real.rpow_nonneg (hp _ _) _)
    (Real.rpow_nonneg (hp _ _) _)
  have hpoint (b : Bool) (S : Finset (Fin k)) :
      affinity s
        (lwiseSample p (Fin.cons (α := fun _ => Bool) false (fun _ => false)) (readings k (b, S)))
        (lwiseSample p (Fin.cons (α := fun _ => Bool) true (fun _ => false)) (readings k (b, S))) =
        ENNReal.ofReal (2⁻¹ * f S.card) := by
    rw [sample_readings, sample_readings, affinity_ofReal (mul_nonneg (by norm_num) (hp _ _))
      (mul_nonneg (by norm_num) (hp _ _)) hs ht, hcoef _ _ _ (hp _ _) (hp _ _) (by norm_num)]
  simp_rw [hpoint]
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  have hadd (i : ℕ) : ENNReal.ofReal (2⁻¹ * f i) + ENNReal.ofReal (2⁻¹ * f i) =
      ENNReal.ofReal (f i) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hf i))
      (mul_nonneg (by norm_num) (hf i))]
    congr 1
    ring
  simp_rw [hadd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _), sum_finset_card]
  unfold chernoffCoeff
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hP, hQ⟩ := binomial_mixtures k p i
  rw [hP, hQ, hcoef _ _ _ (hp _ _) (hp _ _) (by positivity)]

end Alphabet

section ProductLaws

private instance {A : Type*} [Countable A] : Countable (SampleList A) :=
  (show Function.Injective (@SampleList.toList A) from
    fun ⟨_⟩ ⟨_⟩ h => congrArg SampleList.mk h).countable

private def sampleListEquiv (A : Type*) : SampleList A ≃ List A :=
  ⟨SampleList.toList, SampleList.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable def listLaw {A : Type*} (lam : ℝ≥0) (q : PMF A) :
    Measure (SampleList A) :=
  ((poissonSamples lam q).map SampleList.mk).toMeasure

private instance {A : Type*} (lam : ℝ≥0) (q : PMF A) :
    IsProbabilityMeasure (listLaw lam q) := by
  unfold listLaw
  infer_instance

private lemma listLaw_atom {A : Type*} (lam : ℝ≥0) (q : PMF A) (y : SampleList A) :
    listLaw lam q {y} = poissonSamples lam q y.toList := by
  classical
  rw [listLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    tsum_eq_single y.toList]
  · simp
  · intro l hl
    have hne : y ≠ SampleList.mk l := fun h => hl (congrArg SampleList.toList h).symm
    simp only [hne, ite_false]

private lemma mass_univ {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) : (∑' x, μ {x}) = μ Set.univ := by
  simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ

private lemma tsum_prod_eval {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Countable (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (f : ∀ i, A i → ℝ≥0∞) (hf : ∀ i, (∑' a, f i a) ≠ ∞) :
    (∑' y : ∀ i, A i, ∏ i, f i (y i)) = ∏ i, ∑' a, f i a := by
  classical
  let μ (i : I) : Measure (A i) := Measure.sum fun a => f i a • Measure.dirac a
  have hunn (i : I) : μ i Set.univ = ∑' a, f i a := by
    simp [μ, Measure.sum_apply _ MeasurableSet.univ]
  have hatom (i : I) (a : A i) : μ i {a} = f i a := by
    dsimp only [μ]
    rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single a]
    · simp
    · intro b hb
      simp [Measure.dirac_apply' _ (measurableSet_singleton a), hb]
  let (i : I) : IsFiniteMeasure (μ i) := ⟨(hunn i).symm ▸ (lt_top_iff_ne_top.mpr (hf i))⟩
  simpa only [Measure.pi_singleton, Measure.pi_univ, hatom, hunn] using mass_univ (Measure.pi μ)

private lemma affinity_pi {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Countable (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ ν : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hf : ∀ i, (∑' a, affinity s (μ i {a}) (ν i {a})) ≠ ∞) :
    (∑' y, affinity s (Measure.pi μ {y}) (Measure.pi ν {y})) =
      ∏ i, ∑' a, affinity s (μ i {a}) (ν i {a}) := by
  simp only [Measure.pi_singleton, affinity, ← ENNReal.prod_rpow_of_nonneg hs,
    ← ENNReal.prod_rpow_of_nonneg (sub_nonneg.mpr ht), ← Finset.prod_mul_distrib]
  exact tsum_prod_eval _ hf

private lemma listLaw_swap {A : Type*} (lam : ℝ≥0) (q q' : PMF A)
    (e : A ≃ A) (h : ∀ a, q (e a) = q' a) (y : SampleList A) :
    listLaw lam q
      {((sampleListEquiv A).trans ((Equiv.listEquivOfEquiv e).trans (sampleListEquiv A).symm)) y} =
      listLaw lam q' {y} := by
  rw [listLaw_atom, listLaw_atom]
  change poissonSamples lam q (y.toList.map e) = poissonSamples lam q' y.toList
  have he : (q ∘ e) = q' := funext h
  simp only [poissonSamples_apply, List.length_map, List.map_map, he]

private lemma overlap_le_twice_test {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ ν : Measure A) (e : A ≃ A)
    (hμ : ∀ y, μ {e y} = ν {y}) (hν : ∀ y, ν {e y} = μ {y}) :
    (∑' y : A, min (μ {y}) (ν {y})) ≤ 2 * μ {y | μ {y} ≤ ν {y}} := by
  classical
  let S : Set A := {y | μ {y} ≤ ν {y}}
  let T : Set A := {y | ν {y} ≤ μ {y}}
  have hST : (∑' y : A, T.indicator (fun y => ν {y}) y) = μ S := by
    rw [← e.tsum_eq, ← μ.tsum_indicator_apply_singleton S (Set.to_countable S).measurableSet]
    simp only [Set.indicator_apply, S, T, Set.mem_ofPred_eq, hμ, hν]
  calc
    (∑' y : A, min (μ {y}) (ν {y})) ≤
        ∑' y, (S.indicator (fun y => μ {y}) y + T.indicator (fun y => ν {y}) y) := by
      apply tsum_le_tsum
      intro y
      dsimp only
      rcases le_total (μ {y}) (ν {y}) with h | h
      · rw [min_eq_left h, Set.indicator_of_mem (show y ∈ S from h)]
        exact le_self_add
      · rw [min_eq_right h, Set.indicator_of_mem (show y ∈ T from h)]
        exact le_add_self
    _ = 2 * μ S := by
      rw [tsum_add, μ.tsum_indicator_apply_singleton _ (Set.to_countable S).measurableSet, hST,
        two_mul]

end ProductLaws

section BinaryTesting

open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

private lemma mixture_midpoint {k : ℕ} {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    let P := lwiseP0 (k + 1) p
    let Q := lwiseP1 (k + 1) p
    Real.exp (-chernoffInformation P Q) = chernoffCoeff P Q (1 / 2) ∧
      chernoffCoeff P Q (1 / 2) ≤ 1 := by
  dsimp only
  let P := lwiseP0 (k + 1) p
  let Q := lwiseP1 (k + 1) p
  have hP (i : Fin (k + 1)) : 0 < P i := (mixture_pos h0 h1 i).1
  have hQ (i : Fin (k + 1)) : 0 < Q i := (mixture_pos h0 h1 i).2
  have hB : 0 < bhattacharyyaCoeff P Q := Finset.sum_pos
    (fun i _ => Real.sqrt_pos.mpr (mul_pos (hP i) (hQ i))) Finset.univ_nonempty
  have hC1 : chernoffCoeff P Q 1 = 1 := by
    have h := sample_affinity (k := k) h0 h1 (fun _ => false) 0 (s := 1) (by norm_num) le_rfl
    have h' : ENNReal.ofReal (chernoffCoeff P Q 1) = 1 := by
      rw [← h]
      simp only [affinity, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
      simpa only [tsum_fintype] using (lwiseSample p (fun _ : Fin (k + 1) => false)).tsum_coe
    exact ENNReal.ofReal_eq_one.mp h'
  rw [chernoffCoeff_half (fun i => (hP i).le)]
  exact ⟨exp_neg_chernoffInformation_eq_of_swap (fun i => (hP i).le) (fun i => (hQ i).le)
      Fin.revPerm (lwiseP0_rev _) (lwiseP1_rev _) hB,
    hC1 ▸ bhattacharyyaCoeff_le_chernoffCoeff_of_swap (fun i => (hP i).le)
      (fun i => (hQ i).le) Fin.revPerm (lwiseP0_rev _) (lwiseP1_rev _) 1⟩

private lemma coefficient_near_half {k : ℕ} {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) {η : ℝ} (hη : 0 < η) :
    let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ C (1 / 2 + δ) ≤ C (1 / 2) + η * δ ∧
      C (1 / 2 - δ) = C (1 / 2 + δ) := by
  dsimp only
  let P := lwiseP0 (k + 1) p
  let Q := lwiseP1 (k + 1) p
  let C := chernoffCoeff P Q
  have hsym (s : ℝ) : C (1 - s) = C s :=
    chernoffCoeff_one_sub_of_swap (P := P) (Q := Q) Fin.revPerm (lwiseP0_rev _) (lwiseP1_rev _) s
  have hdiff : Differentiable ℝ C := by
    unfold C chernoffCoeff
    apply Differentiable.fun_sum
    intro i _
    have hp : 0 < P i := (mixture_pos h0 h1 i).1
    have hq : 0 < Q i := (mixture_pos h0 h1 i).2
    simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq]
    fun_prop
  let d := deriv C (1 / 2)
  have hd : HasDerivAt C d (1 / 2) := (hdiff (1 / 2)).hasDerivAt
  have href : HasDerivAt (fun s : ℝ => 1 - s) (-1) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hd' : HasDerivAt C (-d) (1 / 2) := by
    have hcomp := (show HasDerivAt C d (1 - (1 / 2 : ℝ)) by
      convert hd using 1; norm_num).comp _ href
    simpa only [Function.comp_def, hsym, mul_neg, mul_one] using hcomp
  have hd0 : d = 0 := by linarith [hd.unique hd']
  have hsmall := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hd0 ▸ hd)).def hη
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let δ : ℝ := min (a / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδa : δ < a := (min_le_left _ _).trans_lt (by linarith)
  have hbound := hball (y := δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδa)
  simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hδ] at hbound
  refine ⟨δ, hδ, (min_le_right _ _).trans_lt (by norm_num), ?_, ?_⟩
  · linarith [le_abs_self (C (1 / 2 + δ) - C (1 / 2))]
  · convert hsym (1 / 2 + δ) using 2; ring

private lemma cutoff_bound {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    {δ M : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 2) :
    affinity (1 / 2) a b ≤ ENNReal.ofReal (Real.exp M) * min a b +
      ENNReal.ofReal (Real.exp (-(2 * δ * M))) *
        (affinity (1 / 2 + δ) a b + affinity (1 / 2 - δ) a b) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have h : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 :=
      ENNReal.rpow_eq_zero_iff_of_pos (by norm_num) |>.mpr rfl
    simp only [affinity, h, zero_mul, zero_le]
  rcases eq_or_ne b 0 with rfl | hb0
  · have h : (0 : ℝ≥0∞) ^ (1 - 1 / 2 : ℝ) = 0 :=
      ENNReal.rpow_eq_zero_iff_of_pos (by norm_num) |>.mpr rfl
    simp only [affinity, h, mul_zero, zero_le]
  let x := Real.log a.toReal
  let y := Real.log b.toReal
  have hx : a = ENNReal.ofReal (Real.exp x) := by
    dsimp only [x]
    rw [Real.exp_log (ENNReal.toReal_pos ha0 ha), ENNReal.ofReal_toReal ha]
  have hy : b = ENNReal.ofReal (Real.exp y) := by
    dsimp only [y]
    rw [Real.exp_log (ENNReal.toReal_pos hb0 hb), ENNReal.ofReal_toReal hb]
  have hpow (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
      affinity s a b = ENNReal.ofReal (Real.exp (x * s + y * (1 - s))) := by
    rw [hx, hy, affinity_ofReal (Real.exp_pos _).le (Real.exp_pos _).le hs ht,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Real.log_exp, ← Real.exp_add]
  rw [hpow _ (by norm_num) (by norm_num), hpow _ (by linarith) (by linarith),
    hpow _ (by linarith) (by linarith)]
  by_cases hxy : x - y ≤ 2 * M
  · by_cases hyx : y - x ≤ 2 * M
    · apply le_trans _ le_self_add
      rw [hx, hy, mul_min]
      refine le_min ?_ ?_ <;>
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] <;>
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · apply le_trans _ le_add_self
      rw [mul_add]
      apply le_trans _ le_add_self
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (le_of_not_ge hyx))]
  · apply le_trans _ le_add_self
    rw [mul_add]
    apply le_trans _ le_self_add
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (le_of_not_ge hxy))]

end BinaryTesting

section SparseSet

open Finset

/-- Maximizing a size reward minus the weight of internal pairs bounds every internal degree. -/
private lemma exists_sparse_set {A : Type*} (U : Finset A)
    (w : A → A → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (hsymm : ∀ i j, w i j = w j i) (B D : ℝ) (hD : ∀ i ∈ U, ∑ j ∈ U, w i j ≤ D) :
    ∃ S ⊆ U, (U.card : ℝ) * B ≤ S.card * (D + B) ∧
      ∀ i ∈ S, ∑ j ∈ S, w i j ≤ B := by
  classical
  let F (S : Finset A) := B * S.card - (∑ i ∈ S, ∑ j ∈ S, w i j) / 2
  obtain ⟨S, hS, hmax⟩ := U.powerset.exists_max_image F
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hs := mem_powerset.mp hS
  have hstep (T : Finset A) (i : A) (hi : i ∉ T) :
      F (insert i T) = F T + B - ∑ j ∈ T, w i j := by
    unfold F
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi]
    simp only [sum_insert hi, hdiag, zero_add, sum_add_distrib]
    have hsym : (∑ j ∈ T, w j i) = ∑ j ∈ T, w i j :=
      sum_congr rfl fun j _ => hsymm j i
    rw [hsym]
    ring
  refine ⟨S, hs, ?_, ?_⟩
  · have hout (i : A) (hi : i ∈ U \ S) : B ≤ ∑ j ∈ S, w i j := by
      obtain ⟨hiU, hiS⟩ := mem_sdiff.mp hi
      have h := hmax (insert i S) (mem_powerset.mpr (insert_subset hiU hs))
      rw [hstep S i hiS] at h
      linarith
    have hsum : ((U \ S).card : ℝ) * B ≤ (S.card : ℝ) * D := calc
      _ = ∑ _i ∈ U \ S, B := by simp
      _ ≤ ∑ i ∈ U \ S, ∑ j ∈ S, w i j := sum_le_sum hout
      _ = ∑ j ∈ S, ∑ i ∈ U \ S, w j i := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hsymm i j
      _ ≤ ∑ j ∈ S, D := sum_le_sum fun j hj =>
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hw j i)).trans (hD j (hs hj))
      _ = _ := by simp
    have hcard : ((U \ S).card : ℝ) + S.card = U.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hs
    rw [← hcard, add_mul, mul_add]
    exact add_le_add hsum le_rfl
  · intro i hi
    have hins := insert_erase hi
    have hm := hmax (S.erase i) (mem_powerset.mpr ((erase_subset _ _).trans hs))
    have hstep' := hstep (S.erase i) i (notMem_erase _ _)
    rw [hins] at hstep'
    have hsum : (∑ j ∈ S, w i j) = ∑ j ∈ S.erase i, w i j := by
      nth_rw 1 [← hins]
      rw [sum_insert (notMem_erase _ _), hdiag, zero_add]
    rw [hsum]
    linarith

variable {n r L : ℕ}

private noncomputable def pairWeight (lam : ℝ≥0) (v w : Fin n) : ℝ :=
  ∑ e : ringCliques n r L, if v ∈ vertices e.1 ∧ w ∈ vertices e.1 ∧ v ≠ w then (lam : ℝ) else 0

private lemma pairWeight_nonneg (lam : ℝ≥0) (v w : Fin n) :
    0 ≤ pairWeight (r := r) (L := L) lam v w :=
  sum_nonneg fun _ _ => by split <;> positivity

private lemma pairWeight_degree (lam : ℝ≥0) (v : Fin n) :
    ∑ w : Fin n, pairWeight (r := r) (L := L) lam v w ≤
      L * ((lam : ℝ) * (incident (r := r) (L := L) v).card) := by
  classical
  unfold pairWeight
  rw [sum_comm]
  have h (e : ringCliques n r L) :
      (∑ w : Fin n, if v ∈ vertices e.1 ∧ w ∈ vertices e.1 ∧ v ≠ w then (lam : ℝ) else 0) ≤
        if v ∈ vertices e.1 then (L : ℝ) * lam else 0 := by
    by_cases hv : v ∈ vertices e.1
    · rw [ite_eq_left hv]
      calc
        _ ≤ ∑ w : Fin n, if w ∈ vertices e.1 then (lam : ℝ) else 0 := by
          refine sum_le_sum fun w _ => ?_
          by_cases hw : w ∈ vertices e.1
          · simp only [hv, hw, true_and, ite_true]
            split <;> simp
          · simp [hw]
        _ = _ := by simp [sum_ite_mem, card_vertices]
    · simp [hv]
  refine (sum_le_sum fun e _ => h e).trans_eq ?_
  rw [sum_ite]
  simp [incident, mul_left_comm, mul_comm, mul_assoc]

private lemma shared_card_bound (lam : ℝ≥0) (S : Finset (Fin n)) (v : Fin n) :
    (lam : ℝ) * (Finset.univ.filter fun e : ringCliques n r L =>
      v ∈ vertices e.1 ∧ ∃ w ∈ S, w ≠ v ∧ w ∈ vertices e.1).card ≤
      ∑ w ∈ S, pairWeight (r := r) (L := L) lam v w := by
  classical
  unfold pairWeight
  rw [sum_comm]
  calc
    _ = ∑ e : ringCliques n r L,
        if v ∈ vertices e.1 ∧ ∃ w ∈ S, w ≠ v ∧ w ∈ vertices e.1 then (lam : ℝ) else 0 := by
      rw [sum_ite]
      simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      split_ifs with h
      · obtain ⟨hv, w, hw, hne, hwe⟩ := h
        have hsingle := single_le_sum (f := fun j => if v ∈ vertices e.1 ∧ j ∈ vertices e.1 ∧
            v ≠ j then (lam : ℝ) else 0) (fun j _ => by split <;> positivity) hw
        simpa [hv, hwe, hne.symm] using hsingle
      · exact sum_nonneg fun j _ => by split <;> positivity

end SparseSet

section Decisions

private noncomputable def competitors {A T : Type*} [Fintype T] [MeasurableSpace A]
    (μ : T → Measure A) (x : T) (y : A) : Finset T :=
  Finset.univ.filter fun z => μ x {y} ≤ μ z {y}

/-- A correct guess with at least `K` competing likelihoods accounts for at most `1 / K` of
the total likelihood at that outcome. Averaging over labels bounds the success probability. -/
private lemma average_success_bound {A T : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype T] (μ : T → Measure A)
    [∀ x, IsProbabilityMeasure (μ x)] (success : T → Set A)
    (hunique : ∀ x z y, y ∈ success x → y ∈ success z → x = z)
    {K : ℕ} (hK : 0 < K) {b : ℝ≥0∞}
    (hbad : ∀ x, μ x {y | (competitors μ x y).card < K} ≤ b) :
    ∑ x, μ x (success x) ≤ Fintype.card T * (b + (K : ℝ≥0∞)⁻¹) := by
  classical
  let good (x : T) : Set A := {y | y ∈ success x ∧ K ≤ (competitors μ x y).card}
  have hsplit (x : T) :
      μ x (success x) ≤ μ x {y | (competitors μ x y).card < K} + μ x (good x) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro y hy
    rcases lt_or_ge (competitors μ x y).card K with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hatom (y : A) :
      (∑ x, (good x).indicator (fun y => μ x {y}) y) ≤ (∑ x, μ x {y}) / K := by
    by_cases hy : ∃ x, y ∈ good x
    · obtain ⟨x, hx⟩ := hy
      rw [Finset.sum_eq_single x, Set.indicator_of_mem hx]
      · have hk : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
        apply (ENNReal.le_div_iff_mul_le (.inl hk) (.inl (ENNReal.natCast_ne_top K))).2
        calc
          μ x {y} * K ≤ ∑ _z ∈ competitors μ x y, μ x {y} := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            gcongr
            exact_mod_cast (show K ≤ (competitors μ x y).card from hx.2)
          _ ≤ ∑ z ∈ competitors μ x y, μ z {y} :=
            Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
          _ ≤ ∑ z, μ z {y} := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      · intro z _ hzx
        have hz : y ∉ good z := fun hz => hzx (hunique z x y hz.1 hx.1)
        exact Set.indicator_of_notMem hz _
      · simp
    · simp [show ∀ x, y ∉ good x from fun x hx => hy ⟨x, hx⟩]
  have hgood : ∑ x, μ x (good x) ≤ (K : ℝ≥0∞)⁻¹ * Fintype.card T := by
    have hfun (x : T) := (μ x).tsum_indicator_apply_singleton (good x)
      (Set.to_countable _).measurableSet
    calc
      _ = ∑ x : T, ∑' y : A, (good x).indicator (fun y => μ x {y}) y :=
        Finset.sum_congr rfl (fun x _ => (hfun x).symm)
      _ = ∑' x : T, ∑' y : A, (good x).indicator (fun y => μ x {y}) y :=
        (tsum_fintype _).symm
      _ = ∑' y : A, ∑' x : T, (good x).indicator (fun y => μ x {y}) y := tsum_comm
      _ ≤ ∑' y : A, (∑' x : T, μ x {y}) / K := tsum_le_tsum fun y => by
        simpa only [tsum_fintype] using hatom y
      _ = _ := by
        simp only [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
        rw [tsum_comm]
        simp only [mass_univ, measure_univ, tsum_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
  calc
    _ ≤ ∑ x, (b + μ x (good x)) :=
      Finset.sum_le_sum fun x _ => (hsplit x).trans (add_le_add (hbad x) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
        mul_comm (Fintype.card T : ℝ≥0∞) (K : ℝ≥0∞)⁻¹]
      exact add_le_add le_rfl hgood

private lemma exists_small_success {A T : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype T] [Nonempty T] (μ : T → Measure A)
    [∀ x, IsProbabilityMeasure (μ x)] (success : T → Set A)
    (hunique : ∀ x z y, y ∈ success x → y ∈ success z → x = z)
    {K : ℕ} (hK : 0 < K) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hbad : ∀ x, μ x {y | (competitors μ x y).card < K} ≤ b) :
    ∃ x, (μ x).real (success x) ≤ b.toReal + (K : ℝ)⁻¹ := by
  classical
  have hsum := average_success_bound μ success hunique hK hbad
  have hK' : (K : ℝ≥0∞)⁻¹ ≠ ∞ := by
    simpa [ENNReal.inv_eq_top] using hK.ne'
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card T))
      (ENNReal.add_ne_top.mpr ⟨hb, hK'⟩)) hsum
  rw [ENNReal.toReal_sum (fun _ _ => (measure_lt_top _ _).ne), ENNReal.toReal_mul,
    ENNReal.toReal_add hb hK', ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at hright
  by_contra! hall
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := T))
    (fun x _ => hall x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hright) hlt

end Decisions

section ProductTest

/-- Two nearby affinities bound the mass outside the likelihood-ratio cutoff. The midpoint
affinity inside the cutoff then gives a lower bound for a binary likelihood comparison. -/
private lemma test_bound {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ A)
    (hμ : ∀ y, μ {e y} = ν {y}) (hν : ∀ y, ν {e y} = μ {y})
    {c t δ κ U ε d : ℝ} (ht : 0 ≤ t) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hRate : t * c ≤ (1 - ε) * U) (hRate' : t * c ≤ U)
    (hd : d ≤ 1 - c + κ * c * δ) (hlarge : Real.log 4 ≤ δ * (κ * U))
    (hMid : (∑' y, affinity (1 / 2) (μ {y}) (ν {y})) = ENNReal.ofReal (Real.exp (-(t * c))))
    (hPos : (∑' y, affinity (1 / 2 + δ) (μ {y}) (ν {y})) =
      ENNReal.ofReal (Real.exp (t * (d - 1))))
    (hNeg : (∑' y, affinity (1 / 2 - δ) (μ {y}) (ν {y})) =
      ENNReal.ofReal (Real.exp (t * (d - 1)))) :
    ENNReal.ofReal (Real.exp (-((1 - ε + κ) * U)) / 4) ≤ μ {y | μ {y} ≤ ν {y}} := by
  let M := κ * U
  have hh := tsum_le_tsum (fun y : A =>
    cutoff_bound (measure_ne_top μ {y}) (measure_ne_top ν {y}) (M := M) hδ hδ')
  rw [hMid, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    tsum_add, hPos, hNeg] at hh
  have htest := overlap_le_twice_test μ ν e hμ hν
  let q : ℝ≥0∞ := μ {y | μ {y} ≤ ν {y}}
  have hq : q ≠ ∞ := measure_ne_top _ _
  have hh' := hh.trans (add_le_add (mul_le_mul_right htest _) le_rfl)
  change ENNReal.ofReal (Real.exp (-(t * c))) ≤
    ENNReal.ofReal (Real.exp M) * (2 * q) + ENNReal.ofReal (Real.exp (-(2 * δ * M))) *
      (ENNReal.ofReal (Real.exp (t * (d - 1))) + ENNReal.ofReal (Real.exp (t * (d - 1)))) at hh'
  have hq2 : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hq
  have hp : ENNReal.ofReal (Real.exp M) * (2 * q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq2
  have hs : ENNReal.ofReal (Real.exp (t * (d - 1))) +
      ENNReal.ofReal (Real.exp (t * (d - 1))) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs⟩) hh'
  rw [ENNReal.toReal_add hp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofNat] at hreal
  have hlin : t * (d - 1) - 2 * δ * M ≤ -(t * c) - δ * M := by
    have h₁ := mul_le_mul_of_nonneg_left hd ht
    have h₂ := mul_le_mul_of_nonneg_right hRate' (mul_nonneg hκ.le hδ.le)
    dsimp [M]
    linarith only [h₁, show t * (d - 1) ≤ -(t * c) + t * (κ * c * δ) by linarith,
      show t * (κ * c * δ) ≤ δ * (κ * U) by convert h₂ using 1 <;> ring]
  have htail : Real.exp (-(2 * δ * M)) * Real.exp (t * (d - 1)) ≤ Real.exp (-(t * c)) / 4 := by
    rw [← Real.exp_add, ← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hlin, hlarge])
  have htest' : Real.exp (-(t * c)) / 4 ≤ Real.exp M * q.toReal := by
    rw [mul_add] at hreal
    nlinarith only [hreal, htail]
  apply (ENNReal.ofReal_le_iff_le_toReal hq).mpr
  have hlo : Real.exp (-((1 - ε + κ) * U)) * Real.exp M ≤ Real.exp (-(t * c)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [M]; linarith only [hRate])
  apply (le_of_mul_le_mul_right _ (Real.exp_pos M))
  calc
    _ = Real.exp (-((1 - ε + κ) * U)) * Real.exp M / 4 := by ring
    _ ≤ Real.exp (-(t * c)) / 4 := div_le_div_of_nonneg_right hlo (by norm_num)
    _ ≤ _ := htest'.trans_eq (mul_comm _ _)

private lemma product_test {I : Type*} [Fintype I] {k : ℕ} {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (lam : ℝ≥0)
    (x x' : I → Fin (k + 1) → Bool)
    (hflip : ∀ i, ∃ j, x' i = Function.update (x i) j (!(x i j)))
    {δ κ U ε : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hlarge : Real.log 4 ≤ δ * (κ * U))
    (hRate : (lam : ℝ) * Fintype.card I *
      (1 - chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) (1 / 2)) ≤ (1 - ε) * U)
    (hRate' : (lam : ℝ) * Fintype.card I *
      (1 - chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) (1 / 2)) ≤ U)
    (hnear : let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
      C (1 / 2 + δ) ≤ C (1 / 2) + κ * (1 - C (1 / 2)) * δ)
    (hsym : let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
      C (1 / 2 - δ) = C (1 / 2 + δ)) :
    let μ := Measure.pi (fun i => listLaw lam (lwiseSample p (x i)))
    let ν := Measure.pi (fun i => listLaw lam (lwiseSample p (x' i)))
    ENNReal.ofReal (Real.exp (-((1 - ε + κ) * U)) / 4) ≤ μ {y | μ {y} ≤ ν {y}} := by
  classical
  let μi i := listLaw lam (lwiseSample p (x i))
  let νi i := listLaw lam (lwiseSample p (x' i))
  let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
  let t := (lam : ℝ) * Fintype.card I
  let E i := xorEquiv (fun j => xor (x i j) (x' i j))
  let F i := (sampleListEquiv _).trans ((Equiv.listEquivOfEquiv (E i)).trans
    (sampleListEquiv _).symm)
  have hlabel (i : I) : E i (x i) = x' i := by
    funext j
    change xor (x i j) (xor (x i j) (x' i j)) = x' i j
    cases x i j <;> cases x' i j <;> rfl
  have hlabel' (i : I) : E i (x' i) = x i := by
    funext j
    change xor (x' i j) (xor (x i j) (x' i j)) = x i j
    cases x i j <;> cases x' i j <;> rfl
  have hswap (i : I) (a : Fin (k + 1) → Bool) : lwiseSample p (x i) (E i a) =
      lwiseSample p (x' i) a := by
    rw [← hlabel' i]
    exact sample_xor p (x' i) (fun j => xor (x i j) (x' i j)) a
  have hswap' (i : I) (a : Fin (k + 1) → Bool) : lwiseSample p (x' i) (E i a) =
      lwiseSample p (x i) a := by
    rw [← hlabel i]
    exact sample_xor p (x i) (fun j => xor (x i j) (x' i j)) a
  have hμ (y : I → SampleList (Fin (k + 1) → Bool)) :
      (Measure.pi μi) {(Equiv.piCongrRight F) y} = (Measure.pi νi) {y} := by
    simp only [Measure.pi_singleton, Equiv.piCongrRight_apply]
    exact Finset.prod_congr rfl fun i _ => listLaw_swap lam _ _ (E i) (hswap i) _
  have hν (y : I → SampleList (Fin (k + 1) → Bool)) :
      (Measure.pi νi) {(Equiv.piCongrRight F) y} = (Measure.pi μi) {y} := by
    simp only [Measure.pi_singleton, Equiv.piCongrRight_apply]
    exact Finset.prod_congr rfl fun i _ => listLaw_swap lam _ _ (E i) (hswap' i) _
  have hcurve (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
      (∑' y, affinity s (Measure.pi μi {y}) (Measure.pi νi {y})) =
        ENNReal.ofReal (Real.exp (t * (C s - 1))) := by
    have hsingle (i : I) : (∑' a, affinity s (μi i {a}) (νi i {a})) =
        ENNReal.ofReal (Real.exp ((lam : ℝ) * (C s - 1))) := by
      obtain ⟨j, hj⟩ := hflip i
      simp only [μi, νi, listLaw_atom]
      rw [← (sampleListEquiv _).symm.tsum_eq]
      exact poisson_affinity _ _ lam hs ht
        (Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (mixture_pos h0 h1 y).1.le _)
          (Real.rpow_nonneg (mixture_pos h0 h1 y).2.le _))
        (hj.symm ▸ sample_affinity h0 h1 (x i) j hs ht)
    rw [affinity_pi μi νi hs ht (fun i => hsingle i ▸ ENNReal.ofReal_ne_top)]
    simp only [hsingle, Finset.prod_const, Finset.card_univ,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    dsimp [t]
    ring
  refine test_bound (Measure.pi μi) (Measure.pi νi) (Equiv.piCongrRight F) hμ hν
    (t := t) (c := 1 - C (1 / 2)) (d := C (1 / 2 + δ)) (by dsimp [t]; positivity)
    hκ hδ hδ' hRate hRate' ?_ hlarge ?_ (hcurve _ (by linarith) (by linarith)) ?_
  · linarith only [hnear]
  · convert hcurve (1 / 2) (by norm_num) (by norm_num) using 3; ring
  · have hsym' : C (1 / 2 - δ) = C (1 / 2 + δ) := hsym
    rw [hcurve _ (by linarith) (by linarith), hsym']

end ProductTest

section Blocks

/-- If a test succeeds in a block, choose one successful vertex using only its block's
private observations. The shared observations can spoil that choice with probability at most
`B`. -/
private lemma block_fails_le {I : Type*} [Fintype I] {A : Option I → Type*}
    [∀ i, Countable (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (test : ∀ i : I, Set (A (some i))) (dirty : I → Set (A none))
    {M : ℕ} (g : Fin M ↪ I) {q B : ℝ≥0∞}
    (hq : ∀ i, q ≤ μ (some i) (test i)) (hB : ∀ i, μ none (dirty i) ≤ B) :
    Measure.pi μ {y | ∀ j, ¬ (y (some (g j)) ∈ test (g j) ∧ y none ∉ dirty (g j))} ≤
      (1 - q) ^ M + B := by
  classical
  let noTest : Set (∀ i, A i) := {y | ∀ j, y (some (g j)) ∉ test (g j)}
  let E : Fin M ↪ Option I := ⟨fun j => some (g j), fun _ _ h => g.injective (Option.some.inj h)⟩
  let box (i : Option I) : Set (A i) := match i with
    | none => Set.univ
    | some i => if i ∈ Set.range g then (test i)ᶜ else Set.univ
  have hbox : noTest = Set.pi Set.univ box := by
    ext y
    refine ⟨fun h i _ => ?_, fun h j => ?_⟩
    · cases i with
      | none => simp [box]
      | some i =>
        by_cases hi : i ∈ Set.range g
        · obtain ⟨j, rfl⟩ := hi
          simpa [box, Set.mem_range_self] using h j
        · change y (some i) ∈ (if i ∈ Set.range g then (test i)ᶜ else Set.univ)
          rw [ite_eq_right hi]
          exact Set.mem_univ _
    · simpa [box, Set.mem_range_self] using h (some (g j)) (Set.mem_univ _)
  have hrect : Measure.pi μ noTest ≤ (1 - q) ^ M := by
    rw [hbox, Measure.pi_pi μ box]
    have heq : (∏ i, μ i (box i)) = ∏ j, μ (some (g j)) (test (g j))ᶜ := by
      symm
      apply Fintype.prod_of_injective E E.injective
      · intro i hi
        cases i with
        | none => simp [box]
        | some i =>
          have hi' : i ∉ Set.range g := fun ⟨j, hj⟩ => hi ⟨j, congrArg some hj⟩
          change μ (some i) (if i ∈ Set.range g then (test i)ᶜ else Set.univ) = 1
          rw [ite_eq_right hi', measure_univ]
      · intro j
        change μ (some (g j)) (test (g j))ᶜ =
          μ (some (g j)) (if g j ∈ Set.range g then (test (g j))ᶜ else Set.univ)
        rw [ite_eq_left (Set.mem_range_self j)]
    rw [heq]
    calc
      _ ≤ ∏ _j : Fin M, (1 - q) := by
        refine Finset.prod_le_prod fun j _ => ?_
        rw [measure_compl (Set.to_countable _).measurableSet (measure_ne_top _ _), measure_univ]
        exact tsub_le_tsub_left (hq (g j)) 1
      _ = _ := by simp
  let select (z : ∀ i : I, A (some i)) : Option (Fin M) :=
    if h : ∃ j, z (g j) ∈ test (g j) then some h.choose else none
  let pick (j : Fin M) : Set (∀ i : I, A (some i)) := {z | select z = some j}
  let spoiled : Set (∀ i, A i) := ⋃ j, {y | (fun i => y (some i)) ∈ pick j ∧ y none ∈ dirty (g j)}
  have hsub : {y | ∀ j, ¬ (y (some (g j)) ∈ test (g j) ∧ y none ∉ dirty (g j))}
      ⊆ noTest ∪ spoiled := by
    intro y hy
    by_cases he : ∃ j, y (some (g j)) ∈ test (g j)
    · right
      refine Set.mem_iUnion.mpr ⟨he.choose, ?_, ?_⟩
      · simp [pick, select, he]
      · by_contra h
        exact hy he.choose ⟨he.choose_spec, h⟩
    · left
      exact fun j hj => he ⟨j, hj⟩
  have hpick : Pairwise (fun i j => Disjoint (pick i) (pick j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    exact hij (Option.some.inj (hi.symm.trans hj))
  let μs := Measure.pi fun i : I => μ (some i)
  have hsum : ∑ j, μs (pick j) ≤ 1 := by
    have hsum' := measure_iUnion (μ := μs) hpick
      (fun j => (Set.to_countable (pick j)).measurableSet)
    calc
      _ = μs (⋃ j, pick j) := by simpa only [tsum_fintype] using hsum'.symm
      _ ≤ μs Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hsp (j : Fin M) :
      Measure.pi μ {y | (fun i => y (some i)) ∈ pick j ∧ y none ∈ dirty (g j)} =
        μs (pick j) * μ none (dirty (g j)) := by
    rw [← Measure.pi_map_piOptionEquivProd μ, Measure.map_apply
      (MeasurableEquiv.piOptionEquivProd A).symm.measurable (Set.to_countable _).measurableSet]
    change (μs.prod (μ none)) (pick j ×ˢ dirty (g j)) = _
    exact Measure.prod_prod _ _
  have hspoiled : Measure.pi μ spoiled ≤ B := calc
    _ ≤ ∑' j, Measure.pi μ {y | (fun i => y (some i)) ∈ pick j ∧ y none ∈ dirty (g j)} :=
      measure_iUnion_le _
    _ ≤ _ := by
      rw [tsum_fintype]
      simp_rw [hsp]
      calc
        _ ≤ ∑ j, μs (pick j) * B := Finset.sum_le_sum fun j _ => mul_le_mul_right (hB (g j)) _
        _ = (∑ j, μs (pick j)) * B := (Finset.sum_mul ..).symm
        _ ≤ _ := by simpa using mul_le_mul_left hsum B
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hrect hspoiled))

end Blocks

section GroupedRing

variable {n r L : ℕ}

private noncomputable def owner (S : Finset (Fin n)) (e : ringCliques n r L) : Option S := by
  classical
  exact if h : ∃ v : S, (v : Fin n) ∈ vertices e.1 ∧
      ∀ w : S, (w : Fin n) ∈ vertices e.1 → w = v
    then some h.choose else none

private lemma owner_eq_some (S : Finset (Fin n)) (e : ringCliques n r L) (v : S) :
    owner S e = some v ↔ (v : Fin n) ∈ vertices e.1 ∧
      ∀ w : S, (w : Fin n) ∈ vertices e.1 → w = v := by
  unfold owner
  split
  · rename_i h
    have hh := h.choose_spec
    constructor
    · intro hv
      exact Option.some.inj hv ▸ hh
    · intro hv
      exact congrArg some (hv.2 h.choose hh.1)
  · rename_i h
    constructor
    · intro hv
      cases hv
    · exact fun hv => (h ⟨v, hv⟩).elim

private abbrev GroupObs (S : Finset (Fin n)) (b : Option S) :=
  {e : ringCliques n r L // owner S e = b} → SampleList (Fin L → Bool)

private noncomputable def groupLaw (S : Finset (Fin n)) (lam : ℝ≥0) (p : unitInterval)
    (X : Fin n → Bool) (b : Option S) : Measure (GroupObs (r := r) (L := L) S b) :=
  Measure.pi fun e => listLaw lam (lwiseSample p (X ∘ e.1.1))

private instance (S : Finset (Fin n)) (lam : ℝ≥0) (p : unitInterval)
    (X : Fin n → Bool) (b : Option S) :
    IsProbabilityMeasure (groupLaw (r := r) (L := L) S lam p X b) := by
  unfold groupLaw
  infer_instance

private noncomputable def groupEquiv (S : Finset (Fin n)) :
    (ringCliques n r L → SampleList (Fin L → Bool)) ≃
      (∀ b : Option S, GroupObs (r := r) (L := L) S b) :=
  Equiv.piCongrFiberwise (f := owner S) fun _ => Equiv.refl _

private lemma groupLaw_atom (S : Finset (Fin n)) (lam : ℝ≥0) (p : unitInterval)
    (X : Fin n → Bool) (y : ∀ b : Option S, GroupObs (r := r) (L := L) S b) :
    Measure.pi (groupLaw S lam p X) {y} = lwiseLaw _ lam p X {(groupEquiv S).symm y} := by
  classical
  have hy (e : ringCliques n r L) : (groupEquiv S).symm y e = y (owner S e) ⟨e, rfl⟩ := rfl
  rw [lwiseLaw, Measure.pi_singleton, Measure.pi_singleton]
  simp only [groupLaw, Measure.pi_singleton]
  rw [← Fintype.prod_fiberwise (owner S)]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun e _ => ?_
  rw [hy]
  obtain ⟨e, rfl⟩ := e
  rfl

private lemma groupLaw_map (S : Finset (Fin n)) (lam : ℝ≥0) (p : unitInterval)
    (X : Fin n → Bool) :
    (Measure.pi (groupLaw S lam p X : ∀ b, Measure (GroupObs (r := r) (L := L) S b))).map
      (groupEquiv S).symm = lwiseLaw _ lam p X := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (groupEquiv S).symm ⁻¹' {y} = {(groupEquiv S) y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (Equiv.symm_apply_eq _).symm.symm
  rw [hpre, groupLaw_atom, Equiv.symm_apply_apply]

private noncomputable def dirtySet (S : Finset (Fin n)) (v : S) :
    Set (GroupObs (r := r) (L := L) S none) :=
  {y | ∃ e, (v : Fin n) ∈ vertices e.1.1 ∧ (y e).toList ≠ []}

private lemma dirtySet_le (S : Finset (Fin n)) (lam : ℝ≥0) (p : unitInterval)
    (X : Fin n → Bool) (v : S) :
    groupLaw (r := r) (L := L) S lam p X none (dirtySet S v) ≤
      ENNReal.ofReal (∑ w ∈ S, pairWeight (r := r) (L := L) lam v w) := by
  classical
  let F := {e : ringCliques n r L // owner S e = none}
  let T := {e : F // (v : Fin n) ∈ vertices e.1.1}
  let U := Finset.univ.filter fun e : ringCliques n r L =>
    (v : Fin n) ∈ vertices e.1 ∧ ∃ w ∈ S, w ≠ v.1 ∧ w ∈ vertices e.1
  have hcard : Fintype.card T ≤ U.card := by
    let f (e : T) : U := ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, by
      by_contra! h
      have hown := (owner_eq_some S e.1.1 v).mpr ⟨e.2, fun w hw =>
        Subtype.ext (by by_contra hne; exact h w.1 w.2 hne hw)⟩
      rw [e.1.2] at hown
      cases hown⟩⟩
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective f (fun e e' h => Subtype.ext (Subtype.ext
      (congrArg (fun x : U => x.1) h)))
  have hset : dirtySet (r := r) (L := L) S v =
      ⋃ e : T, {y | (y e.1).toList ≠ []} := by
    ext y
    simp only [dirtySet, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨e, hv, h⟩ => ⟨⟨e, hv⟩, h⟩, fun ⟨⟨e, hv⟩, h⟩ => ⟨e, hv, h⟩⟩
  have hlocal (e : T) : groupLaw (r := r) (L := L) S lam p X none
      {y | (y e.1).toList ≠ []} ≤ ENNReal.ofReal lam := by
    let μ := listLaw lam (lwiseSample p (X ∘ e.1.1.1))
    have hpre : {y : GroupObs (r := r) (L := L) S none | (y e.1).toList ≠ []} =
        (fun y => y e.1) ⁻¹' ({SampleList.mk []}ᶜ : Set (SampleList (Fin L → Bool))) := by
      ext y
      change (y e.1).toList ≠ [] ↔ y e.1 ≠ SampleList.mk []
      generalize y e.1 = l
      rcases l with ⟨l⟩
      simp
    rw [hpre, groupLaw,
      ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _).compl,
      Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    change μ {SampleList.mk []}ᶜ ≤ _
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top μ _), measure_univ,
      listLaw_atom, poissonSamples_apply]
    simp only [List.length_nil, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      List.map_nil, List.prod_nil]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(lam : ℝ))])
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _e : T, ENNReal.ofReal (lam : ℝ) := Finset.sum_le_sum fun e _ => hlocal e
    _ = ENNReal.ofReal ((lam : ℝ) * Fintype.card T) := by
      have h := ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset T))
        (f := fun _ => (lam : ℝ)) (fun _ _ => lam.2)
      rw [← h]
      simp [mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) lam.2).trans
        (shared_card_bound lam S v))

end GroupedRing

section RingConverse

private def flipAt {V : Type*} [DecidableEq V] (X : V → Bool) (v : V) : V → Bool :=
  Function.update X v (!X v)

private lemma flipAt_comp {V : Type*} [DecidableEq V] {L : ℕ} (X : V → Bool)
    (e : Fin L → V) (he : Function.Injective e) (j : Fin L) (v : V) (hj : e j = v) :
    flipAt X v ∘ e = Function.update (X ∘ e) j (!(X ∘ e) j) := by
  subst v
  funext i
  by_cases hi : i = j
  · subst i
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hi, Function.update_of_ne (fun h => hi (he h))]

private lemma compare_grouped {n r L : ℕ} (S : Finset (Fin n)) (lam : ℝ≥0)
    (p : unitInterval) (X : Fin n → Bool) (v : S)
    (y : ∀ b : Option S, GroupObs (r := r) (L := L) S b)
    (htest : groupLaw S lam p X (some v) {y (some v)} ≤
      groupLaw S lam p (flipAt X v.1) (some v) {y (some v)})
    (hclean : y none ∉ dirtySet S v) :
    Measure.pi (groupLaw S lam p X) {y} ≤ Measure.pi (groupLaw S lam p (flipAt X v.1)) {y} := by
  classical
  rw [Measure.pi_singleton, Measure.pi_singleton]
  refine Finset.prod_le_prod fun b _ => ?_
  rcases b with _ | w
  · unfold groupLaw
    rw [Measure.pi_singleton, Measure.pi_singleton]
    apply le_of_eq
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : v.1 ∈ vertices e.1.1
    · have hy : (y none e).toList = [] := by
        by_contra h
        exact hclean ⟨e, he, h⟩
      simp only [listLaw_atom, hy, poissonSamples_apply, List.length_nil, List.map_nil]
    · have hlabel : flipAt X v.1 ∘ e.1.1 = X ∘ e.1.1 := by
        funext i
        have hne : e.1.1 i ≠ v.1 := fun h => he (mem_vertices.mpr ⟨i, h⟩)
        simp [flipAt, Function.update_of_ne hne]
      rw [hlabel]
  · by_cases hw : w = v
    · subst w
      exact htest
    · apply le_of_eq
      unfold groupLaw
      rw [Measure.pi_singleton, Measure.pi_singleton]
      refine Finset.prod_congr rfl fun e _ => ?_
      have he := (owner_eq_some S e.1 w).mp e.2
      have hlabel : flipAt X v.1 ∘ e.1.1 = X ∘ e.1.1 := by
        funext i
        have hne : e.1.1 i ≠ v.1 := fun h => hw (he.2 v (mem_vertices.mpr ⟨i, h⟩)).symm
        simp [flipAt, Function.update_of_ne hne]
      rw [hlabel]

private lemma exp_bound {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (M : ℕ) :
    (1 - ENNReal.ofReal q) ^ M ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) * q)) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h0, ← ENNReal.ofReal_pow (sub_nonneg.mpr h1)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(M : ℝ) * q = (M : ℝ) * (-q) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith [Real.add_one_le_exp (-q)]) _

private lemma finite_converse {n r k : ℕ} {p : unitInterval}
    (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (lam : ℝ≥0)
    (a : Fin n) (S : Finset (Fin n)) (ha : a ∉ S)
    (ψ : (ringCliques n r (k + 1) → SampleList (Fin (k + 1) → Bool)) → Fin n → Bool)
    {K M : ℕ} (hK : 0 < K) (g : Fin K × Fin M ↪ S)
    {δ κ U ε B : ℝ} (hκ : 0 < κ) (hU : 0 ≤ U) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hlarge : Real.log 4 ≤ δ * (κ * U)) (hB : 0 ≤ B)
    (hShared : ∀ v ∈ S, ∑ w ∈ S, pairWeight (r := r) (L := k + 1) lam v w ≤ B)
    (hc : 0 < 1 - chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) (1 / 2))
    (hRate : ∀ v : Fin n, (lam : ℝ) * (incident (r := r) (L := k + 1) v).card *
      (1 - chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) (1 / 2)) ≤ (1 - ε) * U)
    (hRate' : (1 - ε) * U ≤ U) (hε : 0 ≤ 1 - ε + κ)
    (hnear : let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
      C (1 / 2 + δ) ≤ C (1 / 2) + κ * (1 - C (1 / 2)) * δ)
    (hsym : let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
      C (1 / 2 - δ) = C (1 / 2 + δ)) :
    1 - worstCaseError (lwiseLaw (ringCliques n r (k + 1)) lam p) ψ ≤
      K * (Real.exp (-(M : ℝ) * (Real.exp (-((1 - ε + κ) * U)) / 4)) + B) + (K : ℝ)⁻¹ := by
  classical
  let T := {X : Fin n → Bool // X a = false}
  let Xflip (X : T) (v : S) : T := ⟨flipAt X.1 v.1, by
    have hne : a ≠ v.1 := fun h => ha (h.symm ▸ v.2)
    simp [flipAt, Function.update_of_ne hne, X.2]⟩
  let _ : Nonempty T := ⟨⟨fun _ => false, rfl⟩⟩
  let μ (X : T) := Measure.pi (groupLaw (r := r) (L := k + 1) S lam p X.1)
  let test (X : T) (v : S) : Set (GroupObs (r := r) (L := k + 1) S (some v)) :=
    {y | groupLaw S lam p X.1 (some v) {y} ≤ groupLaw S lam p (Xflip X v).1 (some v) {y}}
  let q := Real.exp (-((1 - ε + κ) * U)) / 4
  let b := (K : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(M : ℝ) * q)) + ENNReal.ofReal B)
  have htest (X : T) (v : S) : ENNReal.ofReal q ≤ groupLaw S lam p X.1 (some v) (test X v) := by
    let I := {e : ringCliques n r (k + 1) // owner S e = some v}
    let F := incident (r := r) (L := k + 1) v.1
    let f (e : I) : F := ⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((owner_eq_some S e.1 v).mp e.2).1⟩⟩
    have hcard : Fintype.card I ≤ F.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective f fun e e' h =>
        Subtype.ext (congrArg (fun z : F => z.1) h)
    have hr : (lam : ℝ) * Fintype.card I *
        (1 - chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p) (1 / 2)) ≤ (1 - ε) * U := by
      refine le_trans ?_ (hRate v.1)
      gcongr
    apply product_test h0 h1 lam (fun e : I => X.1 ∘ e.1.1)
      (fun e : I => (Xflip X v).1 ∘ e.1.1) _ hκ hδ hδ' hlarge hr (hr.trans hRate')
      hnear hsym
    intro e
    obtain ⟨j, hj⟩ := mem_vertices.mp ((owner_eq_some S e.1 v).mp e.2).1
    exact ⟨j, flipAt_comp X.1 e.1.1 (clique_properties e.1).1.injective j v.1 hj⟩
  have hnot (X : T) (i : Fin K) :
      μ X {y | ∀ j : Fin M,
        ¬ (y (some (g (i, j))) ∈ test X (g (i, j)) ∧ y none ∉ dirtySet S (g (i, j)))} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) * q)) + ENNReal.ofReal B := by
    let gi : Fin M ↪ S := ⟨fun j => g (i, j), fun _ _ h => congrArg Prod.snd (g.injective h)⟩
    refine (block_fails_le (groupLaw S lam p X.1) (test X) (dirtySet S) gi (htest X)
      (fun v => (dirtySet_le S lam p X.1 v).trans
        (ENNReal.ofReal_le_ofReal (hShared v v.2)))).trans ?_
    refine add_le_add (exp_bound (by dsimp [q]; positivity) ?_ M) le_rfl
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε hU))
    dsimp [q]
    linarith
  have hbad (X : T) : μ X {y | (competitors μ X y).card < K} ≤ b := by
    have hcover : {y | (competitors μ X y).card < K} ⊆
        ⋃ i : Fin K, {y | ∀ j : Fin M,
          ¬ (y (some (g (i, j))) ∈ test X (g (i, j)) ∧ y none ∉ dirtySet S (g (i, j)))} := by
      intro y hy
      by_contra hn
      have hn' (i : Fin K) : ¬ ∀ j : Fin M,
          ¬ (y (some (g (i, j))) ∈ test X (g (i, j)) ∧ y none ∉ dirtySet S (g (i, j))) :=
        fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩)
      have hw (i : Fin K) : ∃ j : Fin M,
          y (some (g (i, j))) ∈ test X (g (i, j)) ∧ y none ∉ dirtySet S (g (i, j)) := by
        simpa only [not_forall, not_not] using hn' i
      let f (i : Fin K) : competitors μ X y := by
        let v := g (i, (hw i).choose)
        have hcmp := compare_grouped S lam p X.1 v y (hw i).choose_spec.1 (hw i).choose_spec.2
        exact ⟨Xflip X v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmp⟩⟩
      have hf : Function.Injective f := by
        intro i i' he
        have hval := congrArg (fun z : competitors μ X y =>
          z.1.1 (g (i, (hw i).choose)).1) he
        change flipAt X.1 (g (i, (hw i).choose)).1 (g (i, (hw i).choose)).1 =
          flipAt X.1 (g (i', (hw i').choose)).1 (g (i, (hw i).choose)).1 at hval
        by_contra hne
        have hne' : (g (i, (hw i).choose)).1 ≠ (g (i', (hw i').choose)).1 :=
          fun h => hne (congrArg Prod.fst (g.injective (Subtype.ext h)))
        simp [flipAt, Function.update_of_ne hne'] at hval
      have hcard := Fintype.card_le_of_injective f hf
      rw [Fintype.card_fin, Fintype.card_coe] at hcard
      exact (not_lt_of_ge hcard) hy
    refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun i _ => hnot X i).trans_eq (by simp [b, nsmul_eq_mul, mul_add])
  let success (X : T) : Set (∀ b : Option S, GroupObs (r := r) (L := k + 1) S b) :=
    {y | RecoversUpToFlip X.1 (ψ ((groupEquiv S).symm y))}
  have hunique (X Z : T) (y : ∀ b : Option S, GroupObs (r := r) (L := k + 1) S b)
      (hX : y ∈ success X) (hZ : y ∈ success Z) : X = Z := by
    rcases hX with hX | hX <;> rcases hZ with hZ | hZ
    · exact Subtype.ext (hX.symm.trans hZ)
    · have h := congrFun (hX.symm.trans hZ) a
      simp [flipLabels, X.2, Z.2] at h
    · have h := congrFun (hX.symm.trans hZ) a
      simp [flipLabels, X.2, Z.2] at h
    · apply Subtype.ext
      simpa only [flipLabels_flipLabels] using (congrArg flipLabels (hX.symm.trans hZ))
  have hb : b ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  obtain ⟨X, hX⟩ := exists_small_success μ success hunique hK hb hbad
  have hErr : errorProb (lwiseLaw (ringCliques n r (k + 1)) lam p) ψ X.1 =
      1 - (μ X).real (success X) := by
    unfold errorProb
    rw [← groupLaw_map S lam p X.1, measureReal_def,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    change (μ X).real (success X)ᶜ = _
    rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
  have hWorst := errorProb_le_worstCaseError (law := lwiseLaw (ringCliques n r (k + 1)) lam p) ψ X.1
  rw [hErr] at hWorst
  simp only [b, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hB] at hX
  linarith

end RingConverse

/-- **Converse of the information limit for `L`-wise samples on rings.** Fix `L ≥ 2`, a
per-vertex error rate `p` with `0 < p < 1/2`, `ε > 0`, locality radii `r n` and sampling rates
`λ n ≥ 0`, and take as hyperedges the `L`-cliques `ringCliques n (r n) L` of the ring. If
eventually the expected sample size `m = λ |H|` is less than `(1 - ε) m*`, with
`m* = lwiseThreshold n L p = n log n / (L (1 - e^{-D(P₀, P₁)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14), and Theorem 5, converse part. -/
public theorem ringCliques_worstCaseError_tendsto_one {L : ℕ} (hL : 2 ≤ L) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℕ)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, lwiseSampleSize (ringCliques n (r n) L) (lam n) <
      (1 - ε) * lwiseThreshold n L p)
    (ψ : ∀ n : ℕ, (ringCliques n (r n) L → SampleList (Fin L → Bool)) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (lwiseLaw (ringCliques n (r n) L) (lam n) p) (ψ n))
      atTop (𝓝 1)
    := by
  classical
  cases L with
  | zero => omega
  | succ k =>
    have hp : (p : ℝ) < 1 := by linarith
    let C := chernoffCoeff (lwiseP0 (k + 1) p) (lwiseP1 (k + 1) p)
    let c := 1 - C (1 / 2)
    obtain ⟨hmid, hcoeff⟩ := mixture_midpoint (k := k) hp₀ hp
    have hc0 : 0 ≤ c := sub_nonneg.mpr hcoeff
    have hthreshold (n : ℕ) :
        lwiseThreshold n (k + 1) p = n * Real.log n / ((k + 1 : ℕ) * c) := by
      unfold lwiseThreshold
      rw [hmid]
    have hm0 : ∃ n : ℕ, 2 ≤ n ∧ lwiseSampleSize (ringCliques n (r n) (k + 1)) (lam n) <
        (1 - ε) * lwiseThreshold n (k + 1) p := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hm
      exact ⟨max N 2, le_max_right _ _, hN _ (le_max_left _ _)⟩
    obtain ⟨n₀, hn₀, hm₀⟩ := hm0
    have hsamp : 0 ≤ lwiseSampleSize (ringCliques n₀ (r n₀) (k + 1)) (lam n₀) := by
      unfold lwiseSampleSize
      positivity
    have hc : 0 < c := by
      by_contra! h
      have hz : c = 0 := le_antisymm h hc0
      rw [hthreshold, hz, mul_zero, div_zero, mul_zero] at hm₀
      exact (not_lt_of_ge hsamp) hm₀
    have hε1 : ε < 1 := by
      have hpos : 0 < lwiseThreshold n₀ (k + 1) p := by
        have h₁ : (1 : ℝ) < n₀ := by exact_mod_cast (show 1 < n₀ by omega)
        rw [hthreshold]
        exact div_pos (mul_pos (zero_lt_one.trans h₁) (Real.log_pos h₁)) (by positivity)
      linarith [(mul_pos_iff_of_pos_right hpos).mp (hsamp.trans_lt hm₀)]
    let κ := ε / 4
    have hκ : 0 < κ := by dsimp [κ]; positivity
    obtain ⟨δ, hδ, hδ', hnear, hsym⟩ :=
      coefficient_near_half (k := k) hp₀ hp (mul_pos hκ hc)
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hU1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := hlog.eventually_ge_atTop 1
    have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 4 ≤ δ * (κ * Real.log (n : ℝ)) := by
      filter_upwards [hlog.eventually_ge_atTop (Real.log 4 / (δ * κ))] with n hn
      rw [div_le_iff₀ (mul_pos hδ hκ)] at hn
      linarith only [hn]
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨K, hKη⟩ := exists_nat_gt (3 / η)
    have hKreal : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 3 / η).trans hKη
    have hK : 0 < K := by exact_mod_cast hKreal
    have hKinv : (K : ℝ)⁻¹ < η / 3 := by
      rw [div_lt_iff₀ hη] at hKη
      rw [inv_eq_one_div, div_lt_iff₀ hKreal]
      linarith
    let B := η / (4 * K)
    have hB : 0 < B := by dsimp [B]; positivity
    have hKB : (K : ℝ) * B = η / 4 := by
      dsimp [B]
      field_simp
    let D := ((k + 1 : ℕ) : ℝ) / c
    have hD : 0 ≤ D := by dsimp [D]; positivity
    -- Each block has size of order n^β. Its expected number of successful tests grows
    -- because β exceeds the exponent in the binary testing bound.
    let β := 1 - ε / 2
    have hβ : 0 < β := by dsimp [β]; linarith
    have hβeq : ε / 2 + β = 1 := by dsimp [β]; ring
    have hpow (a : ℝ) (ha : 0 < a) :
        Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    have hgrowth : ∀ᶠ n : ℕ in atTop,
        (D * Real.log (n : ℝ) + B) * K ≤ (B / 2) * (n : ℝ) ^ (ε / 2) := by
      have hlittle := (isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have hscale : 0 < B / (2 * ((D + B) * K)) := by positivity
      filter_upwards [hU1, hlittle.def hscale] with n hlog hle
      change ‖Real.log (n : ℝ)‖ ≤ _ * ‖(n : ℝ) ^ (ε / 2)‖ at hle
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hle
      have hprod := mul_le_mul_of_nonneg_right hlog hB.le
      calc
        _ ≤ (D + B) * Real.log (n : ℝ) * K := by
          gcongr
          linarith only [hprod]
        _ ≤ _ := by linarith only [hle]
    have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ) ^ κ / 8)) < η / (4 * K) := by
      have hlim : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ κ / 8))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun n : ℕ => -((n : ℝ) ^ κ / 8)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp ((hpow κ hκ).atTop_div_const (by norm_num : 0 < (8 : ℝ)))
        exact Real.tendsto_exp_atBot.comp hneg
      exact hlim.eventually_lt_const hB
    filter_upwards [hm, eventually_ge_atTop (2 : ℕ), hU1, hlarge, hgrowth, hsmall,
      (hpow β hβ).eventually_ge_atTop 2] with n hn hn2 hU hlg hgr hsm hpow2
    have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have nOne : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    let _ : NeZero n := ⟨by omega⟩
    let a : Fin n := ⟨0, by omega⟩
    let U : ℝ := Real.log (n : ℝ)
    have hU0 : 0 ≤ U := by dsimp [U]; linarith
    have hRate' : (1 - ε) * U ≤ U := by nlinarith [mul_nonneg hε.le hU0]
    rw [lwiseSampleSize, hthreshold, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at hn
    have hRate (v : Fin n) :
        ((lam n : ℝ≥0) : ℝ) * (incident (r := r n) (L := k + 1) v).card * c ≤ (1 - ε) * U := by
      have hcount : (n : ℝ) * (incident (r := r n) (L := k + 1) v).card =
          ((k + 1 : ℕ) : ℝ) * (ringCliques n (r n) (k + 1)).card := by
        exact_mod_cast incidence_identity (r := r n) (L := k + 1) v
      apply (mul_le_mul_iff_of_pos_left npos).mp
      calc
        _ = (lam n : ℝ) * ((n : ℝ) * (incident (r := r n) (L := k + 1) v).card) * c := by ring
        _ = _ := by rw [hcount]
        _ ≤ _ := by dsimp [U]; linarith only [hn]
    let V := Finset.univ.erase a
    let w := pairWeight (n := n) (r := r n) (L := k + 1) (lam n)
    have hwdiag (i : Fin n) : w i i = 0 := by simp [w, pairWeight]
    have hwsymm (i j : Fin n) : w i j = w j i := by
      apply Finset.sum_congr rfl
      intro e _
      simp [and_left_comm, ne_comm]
    have hwdeg (i : Fin n) (_ : i ∈ V) : ∑ j ∈ V, w i j ≤ D * U := by
      have hrd := (le_div_iff₀ hc).2 ((hRate i).trans hRate')
      calc
        _ ≤ ∑ j : Fin n, w i j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => pairWeight_nonneg _ i j)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((lam n : ℝ) *
            (incident (r := r n) (L := k + 1) i).card) := pairWeight_degree _ _
        _ ≤ D * U := by
          dsimp [D]
          rw [show ((k + 1 : ℕ) : ℝ) / c * U = ((k + 1 : ℕ) : ℝ) * (U / c) by ring]
          exact mul_le_mul_of_nonneg_left hrd (Nat.cast_nonneg _)
    obtain ⟨S, hS, hScard, hShared⟩ := exists_sparse_set V w (pairWeight_nonneg _) hwdiag hwsymm
      B (D * U) hwdeg
    have hanchor : a ∉ S := fun ha => Finset.notMem_erase _ _ (hS ha)
    let M := ⌊(n : ℝ) ^ β⌋₊
    have hMle : (M : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
    have hMge : (n : ℝ) ^ β / 2 ≤ (M : ℝ) := by
      have hfloor := Nat.lt_floor_add_one ((n : ℝ) ^ β)
      linarith
    have hVcard : (V.card : ℝ) = (n : ℝ) - 1 := by
      simp [V, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
    have hnHalf : (n : ℝ) / 2 ≤ V.card := by
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hsize : K * M ≤ S.card := by
      have hpos : 0 < D * U + B := add_pos_of_nonneg_of_pos (mul_nonneg hD hU0) hB
      suffices h : ((K * M : ℕ) : ℝ) * (D * U + B) ≤ (S.card : ℝ) * (D * U + B) from
        by exact_mod_cast (mul_le_mul_iff_of_pos_right hpos).mp h
      calc
        _ ≤ ((D * U + B) * K) * (n : ℝ) ^ β := by
          rw [Nat.cast_mul]
          calc
            _ = ((D * U + B) * K) * M := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hMle (by positivity)
        _ ≤ ((B / 2) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hgr (by positivity)
        _ = (n : ℝ) / 2 * B := by
          rw [mul_assoc, ← Real.rpow_add npos, hβeq, Real.rpow_one]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hnHalf hB.le).trans hScard
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin K × Fin M) (β := S) (by simpa using hsize)
    have hεc : 0 ≤ 1 - ε + κ := by linarith
    have hbnd := finite_converse hp₀ hp (lam n) a S hanchor (ψ n) hK g hκ hU0
      hδ hδ' hlg hB.le hShared hc hRate hRate' hεc hnear hsym
    have hMq : (n : ℝ) ^ κ / 8 ≤ (M : ℝ) * (Real.exp (-((1 - ε + κ) * U)) / 4) := by
      rw [show -( (1 - ε + κ) * U) = U * (-(1 - ε + κ)) by ring,
        show Real.exp (U * (-(1 - ε + κ))) = (n : ℝ) ^ (-(1 - ε + κ)) from
          (Real.rpow_def_of_pos npos _).symm]
      calc
        _ = (n : ℝ) ^ β / 2 * ((n : ℝ) ^ (-(1 - ε + κ)) / 4) := by
          rw [div_mul_div_comm, ← Real.rpow_add npos,
            show β + -(1 - ε + κ) = κ by dsimp [β, κ]; ring]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hMge (by positivity)
    have hdecay : Real.exp (-(M : ℝ) * (Real.exp (-((1 - ε + κ) * U)) / 4)) <
        η / (4 * K) := (Real.exp_le_exp.mpr (by linarith only [hMq])).trans_lt hsm
    have hbnd' := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hdecay.le (le_refl B))
      hKreal.le) (le_refl ((K : ℝ)⁻¹))
    have hwe := (worstCaseError_mem_Icc (law := lwiseLaw (ringCliques n (r n) (k + 1))
      (lam n) p) (ψ n)).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwe), neg_sub]
    calc
      _ ≤ (K : ℝ) * (B + B) + (K : ℝ)⁻¹ := hbnd.trans hbnd'
      _ = η / 2 + (K : ℝ)⁻¹ := by rw [mul_add, hKB]; ring
      _ < η := by linarith only [hKinv, hη]

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
