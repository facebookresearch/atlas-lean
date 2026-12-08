/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Trivariate generating function for symmetric valleys in compositions

This file proves `MetaMathlibExt.symmetricValley_compositions_trivariate_genFun`: for
`F(x) = ∑ₙ ∑_{c ⊨ n} xⁿ y^ℓ⁽ᶜ⁾ p^sv⁽ᶜ⁾ d^dsv⁽ᶜ⁾` in `ℤ[y, p, d]⟦x⟧`, every coefficient agrees
with that of `1 / (1 - ∑_{1 ≤ a ≤ n} xᵃy / (1 - y²x^{a+1}Vₐ))` where
`Vₐ = ∑_{1 ≤ b < a} (pd^{a-b} - 1)x^{b-1}`.

The proof works over an arbitrary commutative ring. Writing `G_a` for the generating
function of words weighted by the valley statistics of `a :: w`, splitting off the first part
gives `F - 1 = ∑ₐ xᵃyG_a`, and splitting the futures according to whether they start with
`b a` for `b < a` (a word `b a w` has the same valleys as `a w`, since `b < a` forbids a valley
at the start) gives `G_a = F + y²x^{a+1}VₐG_a`. Hence `F(1 - S) = 1` coefficientwise and
`F = 1 / (1 - S)`.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 3.
-/

open Finset PowerSeries

namespace MetaMathlibExt

namespace symmetricValley_compositions_trivariate_genFun

/-- Trivariate weight of a word. -/
private def wt {R : Type*} [CommRing R] (y p d : R) (w : List ℕ) : R :=
  y ^ w.length * p ^ symmetricValleyCount w * d ^ symmetricValleyDepthSum w

/-- Trivariate weight of a word `v`, with valley statistics read on `a :: v`. -/
private def wtA {R : Type*} [CommRing R] (y p d : R) (a : ℕ) (v : List ℕ) : R :=
  y ^ v.length * p ^ symmetricValleyCount (a :: v) * d ^ symmetricValleyDepthSum (a :: v)

/-- The trivariate generating function over all compositions. -/
private def F {R : Type*} [CommRing R] (y p d : R) : R⟦X⟧ :=
  mk fun m => ∑ c : Composition m, wt y p d c.blocks

/-- The trivariate generating function of futures, with statistics read after `a`. -/
private def G {R : Type*} [CommRing R] (y p d : R) (a : ℕ) : R⟦X⟧ :=
  mk fun m => ∑ c : Composition m, wtA y p d a c.blocks

/-- The valley-correction sum `∑_{1 ≤ b < a} (pd^{a-b} - 1)x^{b-1}`. -/
private noncomputable def V {R : Type*} [CommRing R] (p d : R) (a : ℕ) : R⟦X⟧ :=
  ∑ b ∈ Finset.Ico 1 a, C (p * d ^ (a - b) - 1) * X ^ (b - 1)

/-- The denominator correction for first part `a`. -/
private noncomputable def Z {R : Type*} [CommRing R] (y p d : R) (a : ℕ) : R⟦X⟧ :=
  C (y ^ 2) * X ^ (a + 1) * V p d a

/-- The inverted denominator for first part `a`. -/
private noncomputable def U {R : Type*} [CommRing R] (y p d : R) (a : ℕ) : R⟦X⟧ :=
  invOfUnit (1 - Z y p d a) 1

/-- The summand for first part `a`. -/
private noncomputable def T {R : Type*} [CommRing R] (y p d : R) (a : ℕ) : R⟦X⟧ :=
  X ^ a * C y * U y p d a

/-- The inner sum, truncated to `1 ≤ a ≤ n`. -/
private noncomputable def S {R : Type*} [CommRing R] (y p d : R) (n : ℕ) : R⟦X⟧ :=
  ∑ a ∈ Finset.Icc 1 n, T y p d a

/-- The right-hand side: `1 / (1 - S)`. -/
private noncomputable def Rhs {R : Type*} [CommRing R] (y p d : R) (n : ℕ) : R⟦X⟧ :=
  invOfUnit (1 - S y p d n) 1

private theorem sv_cons3 (a b c : ℕ) (t : List ℕ) :
    symmetricValleyCount (a :: b :: c :: t) =
      symmetricValleyCount (b :: c :: t) + (if a = c ∧ b < a then 1 else 0) := by
  simp only [symmetricValleyCount]
  exact add_comm _ _

private theorem dsv_cons3 (a b c : ℕ) (t : List ℕ) :
    symmetricValleyDepthSum (a :: b :: c :: t) =
      symmetricValleyDepthSum (b :: c :: t) + (if a = c ∧ b < a then a - b else 0) := by
  simp only [symmetricValleyDepthSum]
  exact add_comm _ _

private theorem sv_nil : symmetricValleyCount [] = 0 := by simp [symmetricValleyCount]

private theorem sv_single (a : ℕ) : symmetricValleyCount [a] = 0 := by
  simp [symmetricValleyCount]

private theorem sv_pair (a b : ℕ) : symmetricValleyCount [a, b] = 0 := by
  simp [symmetricValleyCount]

private theorem dsv_nil : symmetricValleyDepthSum [] = 0 := by simp [symmetricValleyDepthSum]

private theorem dsv_single (a : ℕ) : symmetricValleyDepthSum [a] = 0 := by
  simp [symmetricValleyDepthSum]

private theorem dsv_pair (a b : ℕ) : symmetricValleyDepthSum [a, b] = 0 := by
  simp [symmetricValleyDepthSum]

/-- Prepending `b < a` before `a :: t` creates no new symmetric valley at the start. -/
private theorem sv_cons_cons_of_lt {a b : ℕ} (h : b < a) (t : List ℕ) :
    symmetricValleyCount (b :: a :: t) = symmetricValleyCount (a :: t) := by
  cases t <;> simp [symmetricValleyCount]
  omega

/-- Prepending `b < a` before `a :: t` adds no symmetric valley depth at the start. -/
private theorem dsv_cons_cons_of_lt {a b : ℕ} (h : b < a) (t : List ℕ) :
    symmetricValleyDepthSum (b :: a :: t) = symmetricValleyDepthSum (a :: t) := by
  cases t <;> simp [symmetricValleyDepthSum]
  omega

private theorem wtA_cons_cons {R : Type*} [CommRing R] (y p d : R) (a b c : ℕ)
    (t : List ℕ) :
    wtA y p d a (b :: c :: t) = wt y p d (b :: c :: t) +
      (if a = c ∧ b < a then wt y p d (b :: c :: t) * (p * d ^ (a - b) - 1) else 0) := by
  simp only [wtA, wt, sv_cons3, dsv_cons3]
  split_ifs with hp
  · obtain ⟨rfl, _⟩ := hp
    rw [pow_succ, pow_add]
    ring
  · simp only [add_zero]

private theorem wt_cons {R : Type*} [CommRing R] (y p d : R) (a : ℕ) (v : List ℕ) :
    wt y p d (a :: v) = y * wtA y p d a v := by
  simp only [wt, wtA, List.length_cons, pow_succ']
  ring

/-- For `b < a`, the word `b :: a :: t` weighs `y²` times the weight of `t` with its
statistics read on `a :: t`. -/
private theorem wtA_key {R : Type*} [CommRing R] (y p d : R) {a b : ℕ} (hlt : b < a)
    (t : List ℕ) : wt y p d (b :: a :: t) = y ^ 2 * wtA y p d a t := by
  simp only [wt, wtA, sv_cons_cons_of_lt hlt, dsv_cons_cons_of_lt hlt]
  have hlen : (b :: a :: t).length = t.length + 2 := by
    simp only [List.length_cons]
  rw [hlen, pow_add]
  ring

private theorem wtA_nil_eq {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    wtA y p d a [] = 1 := by
  simp [wtA, sv_single, dsv_single]

private theorem wt_nil_eq {R : Type*} [CommRing R] (y p d : R) : wt y p d [] = 1 := by
  simp [wt, sv_nil, dsv_nil]

private theorem wtA_single_eq {R : Type*} [CommRing R] (y p d : R) (a b : ℕ) :
    wtA y p d a [b] = wt y p d [b] := by
  simp [wtA, wt, sv_single, sv_pair, dsv_single, dsv_pair]

/-- The difference `wtA - wt` on a word starting with two parts. -/
private theorem wtA_sub_wt_cons_cons {R : Type*} [CommRing R] (y p d : R) (a b c : ℕ)
    (t : List ℕ) :
    wtA y p d a (b :: c :: t) - wt y p d (b :: c :: t) =
      if a = c ∧ b < a then y ^ 2 * (p * d ^ (a - b) - 1) * wtA y p d a t else 0 := by
  rw [wtA_cons_cons]
  split_ifs with hp
  · obtain ⟨rfl, hlt⟩ := hp
    rw [add_sub_cancel_left, wtA_key _ _ _ hlt]
    ring
  · rw [add_zero, sub_self]

private theorem wtA_sub_wt_nil {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    wtA y p d a [] - wt y p d [] = 0 := by
  rw [wtA_nil_eq, wt_nil_eq, sub_self]

private theorem wtA_sub_wt_single {R : Type*} [CommRing R] (y p d : R) (a b : ℕ) :
    wtA y p d a [b] - wt y p d [b] = 0 := by
  rw [wtA_single_eq, sub_self]

/-- If `wtA a - wt` is nonzero on `c`, then `c` starts with `b, a` for some `b < a`,
so `a :: c.blocks` starts with a symmetric valley. -/
private theorem exists_valley_of_sub_ne_zero {R : Type*} [CommRing R] (y p d : R) (a : ℕ)
    {m : ℕ} (c : Composition m)
    (hne : wtA y p d a c.blocks - wt y p d c.blocks ≠ 0) :
    ∃ b t, c.blocks = b :: a :: t ∧ b < a := by
  match hb : c.blocks with
  | [] => simp [hb, wtA_sub_wt_nil] at hne
  | [b] => simp [hb, wtA_sub_wt_single] at hne
  | b :: c :: t =>
    rw [hb, wtA_sub_wt_cons_cons] at hne
    split_ifs at hne with hp
    · obtain ⟨rfl, hlt⟩ := hp
      exact ⟨b, t, rfl, hlt⟩
    · simp at hne

private theorem coeff_F {R : Type*} [CommRing R] (y p d : R) (m : ℕ) :
    coeff m (F y p d) = ∑ c : Composition m, wt y p d c.blocks := by
  simp only [F, coeff_mk]

private theorem coeff_G {R : Type*} [CommRing R] (y p d : R) (a m : ℕ) :
    coeff m (G y p d a) = ∑ c : Composition m, wtA y p d a c.blocks := by
  simp only [G, coeff_mk]

private theorem coeff_F_zero {R : Type*} [CommRing R] (y p d : R) :
    coeff 0 (F y p d) = 1 := by
  rw [coeff_F]
  have hb : ∀ c : Composition 0, c.blocks = [] :=
    fun c => (Composition.blocks_eq_nil c).mpr rfl
  simp [hb, wt_nil_eq, composition_card]

/-- Splitting off the first part of a composition. -/
private theorem coeff_F_succ {R : Type*} [CommRing R] (y p d : R) (n : ℕ) :
    coeff (n + 1) (F y p d) =
      ∑ a ∈ Finset.Icc 1 (n + 1), y * coeff (n + 1 - a) (G y p d a) := by
  have hex : ∀ c : Composition (n + 1),
      ∃ a t, c.blocks = (a + 1) :: t ∧ a + 1 + t.sum = n + 1 := by
    intro c
    have hs := c.blocks_sum
    rcases hc : c.blocks with _ | ⟨b, t⟩
    · rw [hc] at hs; simp at hs
    · have hb : 0 < b := c.blocks_pos (by rw [hc]; exact List.mem_cons_self)
      refine ⟨b - 1, t, by rw [Nat.sub_add_cancel hb], ?_⟩
      rw [hc, List.sum_cons] at hs
      omega
  have hsplit : (∑ c : Composition (n + 1), wt y p d c.blocks)
      = ∑ ij ∈ antidiagonal n, ∑ c : Composition ij.2, wt y p d ((ij.1 + 1) :: c.blocks) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c : Composition (n + 1) => (c.blocks.headI - 1, n + 1 - c.blocks.headI))
      (t := antidiagonal n) (fun c _ => by
        obtain ⟨a, t, hc, hs⟩ := hex c
        simp only [mem_antidiagonal, hc, List.headI_cons]
        omega)]
    refine Finset.sum_congr rfl fun ij hp => ?_
    have hp' : ij.1 + ij.2 = n := mem_antidiagonal.mp hp
    refine Finset.sum_bij'
      (fun c hc => (⟨c.blocks.tail, (fun hi => c.blocks_pos (List.mem_of_mem_tail hi)), by
        obtain ⟨a, t, hct, hs⟩ := hex c
        simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
        rw [hct]
        simp only [List.tail_cons]
        omega⟩ : Composition ij.2))
      (fun c _ => (⟨(ij.1 + 1) :: c.blocks, (by
        intro _ hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact Nat.succ_pos _
        · exact c.blocks_pos hi), (by
        rw [List.sum_cons, c.blocks_sum]
        omega)⟩ : Composition (n + 1))) ?_ ?_ ?_ ?_ ?_
    · intro c _
      exact mem_univ _
    · intro c _
      simp only [mem_filter, mem_univ, true_and, List.headI_cons, Prod.ext_iff]
      omega
    · intro c hc
      obtain ⟨a, t, hct, hs⟩ := hex c
      simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
      ext1
      change (ij.1 + 1) :: c.blocks.tail = c.blocks
      rw [hct]
      simp only [List.tail_cons]
      congr 1
      omega
    · intro c _
      ext1
      change ((ij.1 + 1) :: c.blocks).tail = c.blocks
      simp only [List.tail_cons]
    · intro c hc
      obtain ⟨a, t, hct, hs⟩ := hex c
      simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
      change wt y p d c.blocks = wt y p d ((ij.1 + 1) :: c.blocks.tail)
      rw [hct]
      simp only [List.tail_cons]
      congr 2
      omega
  have hrange : (∑ ij ∈ antidiagonal n, ∑ c : Composition ij.2, wt y p d ((ij.1 + 1) :: c.blocks))
      = ∑ k ∈ Finset.range (n + 1),
        ∑ c : Composition (n - k), wt y p d ((k + 1) :: c.blocks) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n
  have hIcc : (∑ a ∈ Finset.Icc 1 (n + 1), y * coeff (n + 1 - a) (G y p d a))
      = ∑ k ∈ Finset.range (n + 1), y * coeff (n + 1 - (k + 1)) (G y p d (k + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 + 1 - 1 = n + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun k _ =>
      congrArg (fun a => y * coeff (n + 1 - a) (G y p d a)) (add_comm 1 k)
  rw [coeff_F, hsplit, hrange, hIcc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkk : n - k = n + 1 - (k + 1) := by omega
  simp only [wt_cons, ← Finset.mul_sum, coeff_G]
  rw [hkk]

/-- Coefficient of one summand of `V * G`: the shift `X^{b-1}` contributes only when
`b - 1 ≤ m - ((a+1)+1)`. -/
private theorem coeff_W_mul_G {R : Type*} [CommRing R] (y p d : R) (a m b : ℕ)
    (hb : b ∈ Finset.Ico 1 (a + 1)) :
    coeff (m - ((a + 1) + 1))
        ((C (p * d ^ ((a + 1) - b) - 1) * X ^ (b - 1)) * G y p d (a + 1)) =
      if b - 1 ≤ m - ((a + 1) + 1)
        then (p * d ^ ((a + 1) - b) - 1) *
          ∑ c : Composition (m - (a + 1) - b), wtA y p d (a + 1) c.blocks
        else 0 := by
  have hW : (C (p * d ^ ((a + 1) - b) - 1) * X ^ (b - 1)) * G y p d (a + 1)
      = X ^ (b - 1) * (C (p * d ^ ((a + 1) - b) - 1) * G y p d (a + 1)) := by
    ring
  rw [hW, coeff_X_pow_mul', coeff_C_mul, coeff_G]
  have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
  have hidx : m - ((a + 1) + 1) - (b - 1) = m - (a + 1) - b := by omega
  rw [hidx]

/-- Splitting off a symmetric valley at the start: `G = F + y²x^{a+2}·V·G`. -/
private theorem G_eq {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    G y p d (a + 1) = F y p d + Z y p d (a + 1) * G y p d (a + 1) := by
  ext m
  rw [map_add, coeff_G, coeff_F]
  suffices hdiff : (∑ c : Composition m, wtA y p d (a + 1) c.blocks) -
      (∑ c : Composition m, wt y p d c.blocks) =
      coeff m (Z y p d (a + 1) * G y p d (a + 1)) by
    rw [← hdiff]
    ring
  rw [← Finset.sum_sub_distrib]
  by_cases hm : (a + 1) + 1 ≤ m
  · have hZE : Z y p d (a + 1) * G y p d (a + 1)
        = C (y ^ 2) * (X ^ ((a + 1) + 1) * (V p d (a + 1) * G y p d (a + 1))) := by
      simp only [Z]
      ring
    have hVG : V p d (a + 1) * G y p d (a + 1)
        = ∑ b ∈ Finset.Ico 1 (a + 1),
          ((C (p * d ^ ((a + 1) - b) - 1) * X ^ (b - 1)) * G y p d (a + 1)) := by
      simp only [V, Finset.sum_mul]
    have hexpand : coeff m (Z y p d (a + 1) * G y p d (a + 1))
        = ∑ x ∈ Finset.sigma
            ((Finset.Ico 1 (a + 1)).filter (fun b => b - 1 ≤ m - ((a + 1) + 1)))
            (fun b => (Finset.univ : Finset (Composition (m - (a + 1) - b)))),
          y ^ 2 * (p * d ^ ((a + 1) - x.1) - 1) * wtA y p d (a + 1) x.2.blocks := by
      rw [hZE, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hm, hVG, map_sum, Finset.mul_sum,
        Finset.sum_sigma]
      trans ∑ b ∈ (Finset.Ico 1 (a + 1)).filter (fun b => b - 1 ≤ m - ((a + 1) + 1)),
          (y ^ 2 * ((p * d ^ ((a + 1) - b) - 1) *
            ∑ c : Composition (m - (a + 1) - b), wtA y p d (a + 1) c.blocks))
      · trans ∑ b ∈ Finset.Ico 1 (a + 1),
            (if b - 1 ≤ m - ((a + 1) + 1)
              then y ^ 2 * ((p * d ^ ((a + 1) - b) - 1) *
                ∑ c : Composition (m - (a + 1) - b), wtA y p d (a + 1) c.blocks)
              else 0)
        · refine Finset.sum_congr rfl fun b hb => ?_
          rw [coeff_W_mul_G y p d a m b hb, mul_ite, mul_zero]
        · exact (Finset.sum_filter _ _).symm
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
    rw [hexpand]
    symm
    refine Finset.sum_bij_ne_zero
      (fun x hx _ => ⟨x.1 :: (a + 1) :: x.2.blocks,
        (by
          have hB : 1 ≤ x.1 :=
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1).1
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · omega
          · rcases List.mem_cons.mp hj with rfl | hj
            · omega
            · exact x.2.blocks_pos hj),
        (by
          simp only [List.sum_cons, x.2.blocks_sum]
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico] at hx
          omega)⟩)
      (fun x _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ _ x₂ _ _ heq
      obtain ⟨b₁, t₁⟩ := x₁
      obtain ⟨b₂, t₂⟩ := x₂
      have hblocks : b₁ :: (a + 1) :: t₁.blocks = b₂ :: (a + 1) :: t₂.blocks :=
        congrArg Composition.blocks heq
      simp only [List.cons.injEq] at hblocks
      have hb : b₁ = b₂ := hblocks.1
      have ht : t₁.blocks = t₂.blocks := hblocks.2.2
      subst hb
      have ht' : t₁ = t₂ := Composition.ext ht
      subst ht'
      rfl
    · intro c _ hne
      obtain ⟨b, t, hb, hlt⟩ := exists_valley_of_sub_ne_zero y p d (a + 1) c hne
      have hb1 : 1 ≤ b := c.one_le_blocks
        (by rw [hb]; exact List.mem_cons.mpr (Or.inl rfl))
      have hs := c.blocks_sum
      rw [hb] at hs
      simp only [List.sum_cons] at hs
      have hpos : ∀ {j : ℕ}, j ∈ t → 0 < j := by
        intro j hj
        apply c.blocks_pos
        rw [hb]
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hj)))
      refine ⟨⟨b, ⟨t, hpos, (by omega : t.sum = m - (a + 1) - b)⟩⟩, ?_, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb1, hlt⟩, ?_⟩
        change b - 1 ≤ m - ((a + 1) + 1)
        omega
      · have hΔ : wtA y p d (a + 1) c.blocks - wt y p d c.blocks
            = y ^ 2 * (p * d ^ ((a + 1) - b) - 1) * wtA y p d (a + 1) t := by
          rw [hb, wtA_sub_wt_cons_cons, ite_eq_left ⟨rfl, hlt⟩]
        change y ^ 2 * (p * d ^ ((a + 1) - b) - 1) * wtA y p d (a + 1) t ≠ 0
        rw [← hΔ]
        exact hne
      · refine Composition.ext ?_
        change b :: (a + 1) :: t = c.blocks
        rw [hb]
    · intro x hx _
      have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1
      have hlt : x.1 < a + 1 := hI.2
      change y ^ 2 * (p * d ^ ((a + 1) - x.1) - 1) * wtA y p d (a + 1) x.2.blocks
          = wtA y p d (a + 1) (x.1 :: (a + 1) :: x.2.blocks) -
            wt y p d (x.1 :: (a + 1) :: x.2.blocks)
      rw [wtA_sub_wt_cons_cons, ite_eq_left ⟨rfl, hlt⟩]
  · have hZ : Z y p d (a + 1) * G y p d (a + 1)
        = X ^ ((a + 1) + 1) * (C (y ^ 2) * V p d (a + 1) * G y p d (a + 1)) := by
      simp only [Z]
      ring
    rw [hZ, coeff_X_pow_mul', ite_eq_right hm]
    refine Finset.sum_eq_zero fun d _ => ?_
    match hb : d.blocks with
    | [] => simp [wtA_sub_wt_nil]
    | [b] => simp [wtA_sub_wt_single]
    | b :: c :: t =>
      rw [wtA_sub_wt_cons_cons]
      split_ifs with hp
      · obtain ⟨rfl, hlt⟩ := hp
        exfalso
        have hs := d.blocks_sum
        rw [hb] at hs
        simp only [List.sum_cons] at hs
        have hb1 : 1 ≤ b := d.one_le_blocks
          (by rw [hb]; exact List.mem_cons.mpr (Or.inl rfl))
        omega
      · rfl

private theorem G_mul {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    G y p d (a + 1) * (1 - Z y p d (a + 1)) = F y p d := by
  have e := G_eq y p d a
  linear_combination e

private theorem coeff_zero_Z {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    coeff 0 (Z y p d a) = 0 := by
  have hZ : Z y p d a = X ^ (a + 1) * (C (y ^ 2) * V p d a) := by
    simp only [Z]
    ring
  rw [hZ, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- `1 - Z a` has constant coefficient `1`. -/
private theorem one_sub_Z_split {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    constantCoeff (1 - Z y p d a) = ((1 : Rˣ) : R) := by
  have h0 : constantCoeff (Z y p d a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_Z]
  simp [map_sub, h0]

private theorem G_eq_mul_U {R : Type*} [CommRing R] (y p d : R) (a : ℕ) :
    G y p d (a + 1) = F y p d * U y p d (a + 1) := by
  have e1 : G y p d (a + 1) * (1 - Z y p d (a + 1)) = F y p d := G_mul y p d a
  have e2 : (1 - Z y p d (a + 1)) * U y p d (a + 1) = 1 :=
    PowerSeries.mul_invOfUnit _ _ (one_sub_Z_split y p d (a + 1))
  calc G y p d (a + 1)
      = G y p d (a + 1) * ((1 - Z y p d (a + 1)) * U y p d (a + 1)) := by
        rw [e2, mul_one]
    _ = (G y p d (a + 1) * (1 - Z y p d (a + 1))) * U y p d (a + 1) := by ring
    _ = F y p d * U y p d (a + 1) := by rw [e1]

private theorem F_mul_T {R : Type*} [CommRing R] (y p d : R) (a : ℕ) (ha : 1 ≤ a) :
    F y p d * T y p d a = X ^ a * (C y * G y p d a) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : a ≠ 0)
  have e := G_eq_mul_U y p d a'
  simp only [T]
  rw [e]
  ring

/-- Coefficientwise form of `F = 1 + S·F`. -/
private theorem coeff_F_eq {R : Type*} [CommRing R] (y p d : R) (k : ℕ) :
    coeff k (F y p d) = (if k = 0 then 1 else 0) +
      ∑ a ∈ Finset.Icc 1 k, coeff k (X ^ a * (C y * G y p d a)) := by
  match k with
  | 0 =>
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [coeff_F_zero, hempty, Finset.sum_empty]
    simp
  | m + 1 =>
    rw [coeff_F_succ]
    have hne : m + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ m + 1 := (Finset.mem_Icc.mp ha).2
    rw [coeff_X_pow_mul', ite_eq_left hak, coeff_C_mul]

private theorem coeff_F_mul_S {R : Type*} [CommRing R] (y p d : R) (n k : ℕ)
    (hk : k ≤ n) :
    coeff k (F y p d * S y p d n) =
      ∑ a ∈ Finset.Icc 1 k, coeff k (X ^ a * (C y * G y p d a)) := by
  have hsum : F y p d * S y p d n = ∑ a ∈ Finset.Icc 1 n, F y p d * T y p d a := by
    simp only [S, Finset.mul_sum]
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 n := by
    intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  have hvanish : ∀ a ∈ Finset.Icc 1 n, a ∉ Finset.Icc 1 k →
      coeff k (F y p d * T y p d a) = 0 := by
    intro a ha hna
    simp only [Finset.mem_Icc] at ha hna
    have hak : k < a := by omega
    rw [F_mul_T y p d a ha.1, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hsum, map_sum, ← Finset.sum_subset hsub hvanish]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [F_mul_T y p d a (Finset.mem_Icc.mp ha).1]

private theorem coeff_zero_T {R : Type*} [CommRing R] (y p d : R) (a : ℕ) (ha : 1 ≤ a) :
    coeff 0 (T y p d a) = 0 := by
  have hT : T y p d a = X ^ a * (C y * U y p d a) := by
    simp only [T]
    ring
  rw [hT, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- `1 - S` has constant coefficient `1`. -/
private theorem one_sub_S_split {R : Type*} [CommRing R] (y p d : R) (n : ℕ) :
    constantCoeff (1 - S y p d n) = ((1 : Rˣ) : R) := by
  have h0 : constantCoeff (S y p d n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [S, map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    exact coeff_zero_T y p d a (Finset.mem_Icc.mp ha).1
  simp [map_sub, h0]

/-- Coefficientwise, `F * (1 - S) = 1` up to `n`. -/
private theorem coeff_F_mul_one_sub_S {R : Type*} [CommRing R] (y p d : R) (n k : ℕ)
    (hk : k ≤ n) :
    coeff k (F y p d * (1 - S y p d n)) = (if k = 0 then 1 else 0) := by
  have hsub : F y p d * (1 - S y p d n) = F y p d - F y p d * S y p d n := by ring
  rw [hsub, map_sub, coeff_F_eq, coeff_F_mul_S y p d n k hk, add_sub_cancel_right]

private theorem assembly {R : Type*} [CommRing R] (y p d : R) (n : ℕ) :
    coeff n (F y p d) = coeff n (Rhs y p d n) := by
  have e : F y p d = (F y p d * (1 - S y p d n)) * Rhs y p d n := by
    have hR : (1 - S y p d n) * Rhs y p d n = 1 :=
      PowerSeries.mul_invOfUnit _ _ (one_sub_S_split y p d n)
    calc F y p d = F y p d * ((1 - S y p d n) * Rhs y p d n) := by rw [hR, mul_one]
      _ = (F y p d * (1 - S y p d n)) * Rhs y p d n := by ring
  rw [e, coeff_mul]
  have hvan : (∑ ij ∈ antidiagonal n,
        coeff ij.1 (F y p d * (1 - S y p d n)) * coeff ij.2 (Rhs y p d n))
      = ∑ ij ∈ antidiagonal n, (if ij.1 = 0 then 1 else 0) * coeff ij.2 (Rhs y p d n) := by
    refine Finset.sum_congr rfl fun ij hp => ?_
    have hle : ij.1 ≤ n := by
      have hpm := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeff_F_mul_one_sub_S y p d n ij.1 hle]
  rw [hvan]
  have hrange : (∑ ij ∈ antidiagonal n, (if ij.1 = 0 then 1 else 0) * coeff ij.2 (Rhs y p d n))
      = ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then 1 else 0) * coeff (n - k) (Rhs y p d n) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n
  rw [hrange]
  simp_rw [boole_mul]
  rw [Finset.sum_ite_eq']
  simp

private theorem main {R : Type*} [CommRing R] (y p d : R) (n : ℕ) :
    coeff n (mk fun m => ∑ c : Composition m,
        y ^ c.length * p ^ symmetricValleyCount c.blocks * d ^ symmetricValleyDepthSum c.blocks :
      PowerSeries R) =
      coeff n (invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * C y * invOfUnit (1 - C (y ^ 2) * X ^ (a + 1) *
          ∑ b ∈ Finset.Ico 1 a, C (p * d ^ (a - b) - 1) * X ^ (b - 1)) 1) 1) :=
  assembly y p d n

end symmetricValley_compositions_trivariate_genFun

open symmetricValley_compositions_trivariate_genFun in
/-- **Trivariate generating function for symmetric valleys in compositions.** For a composition
$c$ write $\ell(c)$ for its number of parts, $\mathrm{sv}(c)$ for the number of symmetric
valleys and $\mathrm{dsv}(c)$ for the symmetric valley depth sum of its sequence of parts. In
the ring $\mathbb{Z}[y, p, d][[x]]$ of formal power series in $x$ whose coefficients are
polynomials in $y, p, d$ with integer coefficients,
$$
\sum_{n \ge 0} \sum_{c \models n} x^n y^{\ell(c)} p^{\mathrm{sv}(c)} d^{\mathrm{dsv}(c)} =
\frac{1}{1 - \sum_{a \ge 1} \frac{x^a y}{1 - y^2 x^{a+1}
\sum_{b=1}^{a-1} (p d^{a-b} - 1) x^{b-1}}},
$$
where $c \models n$ ranges over the compositions of $n$. Precisely: for every $n \ge 0$ the
coefficients of $x^n$ on the two sides agree when the sum over $a$ is restricted to
$1 \le a \le n$ (the terms with $a > n$ do not contribute to them). The inner sum equals
$p(x^{a-1} - d^{a-1})/(x/d - 1) - (x^{a-1} - 1)/(x - 1)$.

Corrected reading: the paper prints $(p x^{a-1} - d^{a-1})/(x/d - 1)$, with $p$ on the first
term only; that is false (at $n = 3$ it gives the composition $111$ a symmetric valley of depth
$0$). The corrected term $p(x^{a-1} - d^{a-1})/(x/d - 1)$ is the penultimate line of the
paper's proof, $x^a y^2 p d^a ((x/d)^a - x/d)/(x/d - 1)$, and agrees with the paper's
specialization $d = 1$, $(x^{a-1} - 1)(p - 1)/(x - 1)$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 3 (`integers-2026-A65-thm-3`). -/
public theorem symmetricValley_compositions_trivariate_genFun (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
          MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks :
        PowerSeries (MvPolynomial (Fin 3) ℤ)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * PowerSeries.C (MvPolynomial.X 0) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X 0 ^ 2) * X ^ (a + 1) *
            ∑ b ∈ Finset.Ico 1 a,
              PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 2 ^ (a - b) - 1) * X ^ (b - 1)) 1) 1)
    := by
  exact main _ _ _ _

end MetaMathlibExt
