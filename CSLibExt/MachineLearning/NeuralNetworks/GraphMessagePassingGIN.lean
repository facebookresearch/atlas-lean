/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
import MathlibExt.Data.Multiset.SumEncoding
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Centred GIN sum encodings of bounded multisets

This file states the centred sum-based injective encodings behind Lemma 5 and
Corollary 6 of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. The GIN update `(c, M) ↦ (1 + ε) * f c + (M.map f).sum`
adds the `(1 + ε)` self-weight with `ε` irrational, in scalar and vector form;
every pair function `g` factors through the update there. The uncentred
rational digit backbone is in `MathlibExt.Data.Multiset.SumEncoding`. If `C`
is countable then the exact 1-WL colours `WLColor C k` are countable at every
round `k`.

## Main results

- `countable_wlColor`: if `C` is countable then `WLColor C k` is countable at
  every round `k`.
- `exists_gin_sum_universal_bounded_multiset`: if `X` is countable then some
  `f : X → ℝ` makes `(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on
  `{p | p.2.card < N}` for every irrational `ε`, and every `g` into a nonempty
  `β` factors through that GIN update there.
- `exists_gin_vec_sum_universal_bounded_multiset`: if `X` is countable and
  `n ≠ 0` then some `f : X → Fin n → ℝ` makes
  `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on `{p | p.2.card < N}` for
  every irrational `ε`, and every `g` into a nonempty `β` factors through it.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u v

private theorem exists_factor_of_injOn_nonempty {α γ β : Type*}
    [Nonempty β] (s : α → γ) (S : Set α) (hs : Set.InjOn s S)
    (g : α → β) :
    ∃ φ : γ → β, ∀ x ∈ S, g x = φ (s x) := by
  classical
  have : Inhabited β := Classical.inhabited_of_nonempty inferInstance
  refine ⟨fun y => if h : ∃ x ∈ S, s x = y then g h.choose else default,
    fun x hx => ?_⟩
  have hex : ∃ x' ∈ S, s x' = s x := ⟨x, hx, rfl⟩
  simp only
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨hmem, hseq⟩ := hspec
  have heq : Classical.choose hex = x := hs hmem hx hseq
  simp only [heq]

private theorem ratSum_cast {X : Type*} (f : X → ℚ) (M : Multiset X) :
    (M.map (fun x => (f x : ℝ))).sum = (((M.map f).sum : ℚ) : ℝ) := by
  have hmm : M.map (fun x : X => (f x : ℝ)) =
      (M.map f).map Rat.cast := by
    rw [Multiset.map_map]
    rfl
  rw [hmm, ← Rat.cast_multiset_sum]

private theorem vec_sum_apply {X : Type*} {n : ℕ} (fs : X → ℝ)
    (fv : X → Fin n → ℝ) (M : Multiset X) (i : Fin n)
    (h : ∀ x, fv x i = fs x) :
    ((M.map fv).sum) i = (M.map fs).sum := by
  have hev : ∀ v : Fin n → ℝ, (Pi.evalAddMonoidHom (fun _ => ℝ) i) v = v i :=
    fun v => rfl
  have hsum := AddMonoidHom.map_multiset_sum
    (Pi.evalAddMonoidHom (fun _ => ℝ) i) (M.map fv)
  simp only [hev] at hsum
  rw [hsum]
  have hmm : (M.map fv).map (fun v : Fin n → ℝ => v i) = M.map fs := by
    have h1 : (M.map fv).map (fun v : Fin n → ℝ => v i) =
        M.map (fun x => fv x i) := Multiset.map_map _ _ _
    rw [h1]
    apply Multiset.map_congr rfl
    intro x _
    exact h x
  rw [hmm]

/-- If `C` is countable then so are the exact 1-WL colors at every round `k`:
`Countable C → Countable (WLColor C k)`. Colors are as in Xu, Hu, Leskovec and
Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem countable_wlColor {C : Type u} [Countable C] (k : ℕ) :
    Countable (WLColor C k) := by
  induction k with
  | zero =>
    change Countable C
    infer_instance
  | succ k ih =>
    have : Countable (WLColor C k) := ih
    change Countable (WLColor C k × Multiset (WLColor C k))
    infer_instance

/-- If `X` is countable then some idealized update function `f : X → ℝ` makes,
for every irrational `ε` (`Irrational ε`), the GIN update
`(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on `{p | p.2.card < N}`,
and every `g : X → Multiset X → β` with `β` nonempty factor as
`g c M = φ ((1 + ε) * f c + (M.map f).sum)` there. The GIN form of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_gin_sum_universal_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) * f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : ℝ → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) * f c + (M.map f).sum) := by
  obtain ⟨fq, hfinj, hfinjOn⟩ :=
    Multiset.exists_rat_sum_injOn_bounded_multiset (X := X) N
  have hsInj : Set.InjOn (fun M : Multiset X =>
      (M.map (fun x => (fq x : ℝ))).sum) {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    simp only at heq
    rw [ratSum_cast fq M1, ratSum_cast fq M2] at heq
    have hq : (M1.map fq).sum = (M2.map fq).sum :=
      Rat.cast_injective heq
    have heq2 : (fun M : Multiset X => (M.map fq).sum) M1 =
        (fun M : Multiset X => (M.map fq).sum) M2 := by
      simp only
      exact hq
    exact hfinjOn hM1 hM2 heq2
  have hfrinj : Function.Injective (fun x : X => (fq x : ℝ)) :=
    Function.Injective.comp Rat.cast_injective hfinj
  refine ⟨fun x => (fq x : ℝ), fun ε hε => ?_⟩
  have hgin : Set.InjOn (fun p : X × Multiset X =>
      (1 + ε) * (fq p.1 : ℝ) +
        ((p.2.map (fun x => (fq x : ℝ))).sum))
      {p | p.2.card < N} := by
    intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨c1, M1⟩
    rcases p2 with ⟨c2, M2⟩
    have hm1 : M1.card < N := hp1
    have hm2 : M2.card < N := hp2
    simp only at heq
    by_cases h : c1 = c2
    · subst h
      have hS : (M1.map (fun x : X => (fq x : ℝ))).sum =
          (M2.map (fun x : X => (fq x : ℝ))).sum :=
        add_left_cancel_iff.mp heq
      have hm1m : M1 ∈ {M : Multiset X | M.card < N} := hm1
      have hm2m : M2 ∈ {M : Multiset X | M.card < N} := hm2
      have heq2 : (fun M : Multiset X =>
          (M.map (fun x => (fq x : ℝ))).sum) M1 =
          (fun M : Multiset X =>
          (M.map (fun x => (fq x : ℝ))).sum) M2 := by
        simp only
        exact hS
      have hM : M1 = M2 := hsInj hm1m hm2m heq2
      rw [hM]
    · have hne : (fq c1 : ℝ) ≠ (fq c2 : ℝ) := fun he => h (hfrinj he)
      have hd0 : (fq c1 : ℝ) - (fq c2 : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have halg : ε * ((fq c1 : ℝ) - (fq c2 : ℝ)) =
          ((M2.map (fun x : X => (fq x : ℝ))).sum -
            (M1.map (fun x : X => (fq x : ℝ))).sum) +
            ((fq c2 : ℝ) - (fq c1 : ℝ)) := by
        linear_combination heq
      have hS1 : (M1.map (fun x : X => (fq x : ℝ))).sum =
          ((((M1.map fq).sum : ℚ)) : ℝ) := ratSum_cast fq M1
      have hS2 : (M2.map (fun x : X => (fq x : ℝ))).sum =
          ((((M2.map fq).sum : ℚ)) : ℝ) := ratSum_cast fq M2
      have hd : (fq c1 : ℝ) - (fq c2 : ℝ) =
          (((fq c1 - fq c2 : ℚ)) : ℝ) := by
        rw [Rat.cast_sub]
      have hr : ((M2.map (fun x : X => (fq x : ℝ))).sum -
          (M1.map (fun x : X => (fq x : ℝ))).sum) +
          ((fq c2 : ℝ) - (fq c1 : ℝ)) =
          (((((M2.map fq).sum - (M1.map fq).sum) +
            (fq c2 - fq c1) : ℚ)) : ℝ) := by
        rw [hS1, hS2, Rat.cast_add, Rat.cast_sub, Rat.cast_sub]
      have hdiv : ε =
          (((M2.map (fun x : X => (fq x : ℝ))).sum -
            (M1.map (fun x : X => (fq x : ℝ))).sum) +
            ((fq c2 : ℝ) - (fq c1 : ℝ))) /
            ((fq c1 : ℝ) - (fq c2 : ℝ)) :=
        (eq_div_iff hd0).mpr halg
      rw [hr, hd, ← Rat.cast_div] at hdiv
      exact False.elim (hε.ne_rat _ hdiv)
  refine ⟨hgin, ?_⟩
  intro β _ g
  obtain ⟨φ, hφ⟩ := exists_factor_of_injOn_nonempty
    (fun p : X × Multiset X => (1 + ε) * (fq p.1 : ℝ) +
      ((p.2.map (fun x => (fq x : ℝ))).sum))
    {p | p.2.card < N} hgin (fun p => g p.1 p.2)
  exact ⟨φ, fun c M hm => hφ (c, M) hm⟩

/-- If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` makes, for every irrational `ε`, the vector GIN
update `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on
`{p | p.2.card < N}`, and every `g : X → Multiset X → β` with `β` nonempty
factor as `g c M = φ ((1 + ε) • f c + (M.map f).sum)` there. The vector GIN form
of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*,
ICLR 2019. -/
theorem exists_gin_vec_sum_universal_bounded_multiset {X : Type u} [Countable X]
    (N n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) • f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : (Fin n → ℝ) → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) • f c + (M.map f).sum) := by
  obtain ⟨fs, hgin_all⟩ :=
    exists_gin_sum_universal_bounded_multiset (X := X) (N := N)
  have hi0 : 0 < n := NeZero.pos n
  set i0 : Fin n := ⟨0, hi0⟩
  refine ⟨fun (x : X) (_ : Fin n) => fs x, fun ε hε => ?_⟩
  obtain ⟨hginInj, hginUniv⟩ := hgin_all ε hε
  have happ : ∀ (c : X) (M : Multiset X),
      (((1 + ε) • ((fun x : X => fun _ : Fin n => fs x) c) +
        ((M.map (fun x : X => fun _ : Fin n => fs x)).sum)) i0) =
        (1 + ε) * fs c + ((M.map fs).sum) := by
    intro c M
    have hfv : ((fun x : X => fun _ : Fin n => fs x) c) i0 = fs c := rfl
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfv,
      vec_sum_apply fs (fun x : X => fun _ : Fin n => fs x) M i0
        (fun x => rfl)]
  have hvec : Set.InjOn (fun p : X × Multiset X =>
      (1 + ε) • ((fun x : X => fun _ : Fin n => fs x) p.1) +
        ((p.2.map (fun x : X => fun _ : Fin n => fs x)).sum))
      {p | p.2.card < N} := by
    intro p1 hp1 p2 hp2 heq
    simp only at heq
    have heq0 : ((((1 + ε) •
        ((fun x : X => fun _ : Fin n => fs x) p1.1) +
        ((p1.2.map
          (fun x : X => fun _ : Fin n => fs x)).sum)) : Fin n → ℝ) i0) =
        ((((1 + ε) • ((fun x : X => fun _ : Fin n => fs x) p2.1) +
        ((p2.2.map (fun x : X => fun _ : Fin n => fs x)).sum)) :
          Fin n → ℝ) i0) :=
      congrArg (fun v => v i0) heq
    rw [happ p1.1 p1.2, happ p2.1 p2.2] at heq0
    have heq2 : (fun p : X × Multiset X =>
        (1 + ε) * fs p.1 + ((p.2.map fs).sum)) p1 =
        (fun p : X × Multiset X =>
        (1 + ε) * fs p.1 + ((p.2.map fs).sum)) p2 := by
      simp only
      exact heq0
    exact hginInj hp1 hp2 heq2
  refine ⟨hvec, ?_⟩
  intro β _ g
  obtain ⟨φs, hφs⟩ := hginUniv g
  refine ⟨fun v => φs (v i0), fun c M hm => ?_⟩
  simp only
  rw [happ c M]
  exact hφs c M hm

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
