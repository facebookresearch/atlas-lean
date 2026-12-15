/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Rerooting

/-!
# Independence of flip-invariant statistics on edge-disjoint parts of a tree

A function of the states on a label set `S` expands in the characters `∏_{i ∈ A} σ_i`,
`A ⊆ S`; if it is unchanged when all states in `S` are flipped, only even `A` occur. For label
sets `S₁, …, S_m` no two of which are split by a common edge of the tree, the moment formula
for the leaf law makes the characters of even subsets of different `S_j` uncorrelated, so
flip-invariant statistics of different `S_j` are independent: the expectation of their product
is the product of their expectations. (This is the independence of the proximal and semi-proximal
terms in the proof of Roch–Sly's Claim 3.3, obtained here from the moment formula.)
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] [Fintype X]

-- The assignment that agrees with `σ` on `S` and is `false` elsewhere.
def projS (S : Finset X) (σ : X → Bool) : X → Bool := fun x => if x ∈ S then σ x else false

-- The patterns on `S`: assignments that are `false` off `S`.
noncomputable def patterns (S : Finset X) : Finset (X → Bool) :=
  Finset.univ.filter fun ρ => ∀ x, x ∉ S → ρ x = false

-- The character coefficients of a function of the states on `S`.
noncomputable def chiCoeff (S : Finset X) (f : (X → Bool) → ℝ) (A : Finset X) : ℝ :=
  ((2 : ℝ) ^ S.card)⁻¹ * ∑ ρ ∈ patterns S, f ρ * chi A ρ

omit [Fintype X] [DecidableEq X] in
theorem chi_mul_chi_eq_prod (A : Finset X) (σ τ : X → Bool) :
    chi A σ * chi A τ = ∏ i ∈ A, (spin (σ i) * spin (τ i)) := by
  simp only [chi, ← Finset.prod_mul_distrib]

theorem sum_chi_mul_chi_powerset (S : Finset X) (ρ σ : X → Bool) :
    ∑ A ∈ S.powerset, chi A ρ * chi A σ =
      if ∀ x ∈ S, ρ x = σ x then 2 ^ S.card else 0 := by
  simp only [chi_mul_chi_eq_prod, ← Finset.prod_one_add, one_add_spin_mul]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun x hx => by rw [ite_eq_left (h x hx).symm], Finset.prod_const]
  · push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact Finset.prod_eq_zero hx (by simp [Ne.symm hne])

/- **Character expansion.** A function of the states on `S` is the sum over `A ⊆ S` of its
coefficients times the characters `∏_{i ∈ A} σ_i`. -/
theorem eq_sum_chiCoeff (S : Finset X) {f : (X → Bool) → ℝ}
    (hf : ∀ σ σ' : X → Bool, (∀ x ∈ S, σ x = σ' x) → f σ = f σ') (σ : X → Bool) :
    f σ = ∑ A ∈ S.powerset, chiCoeff S f A * chi A σ := by
  simp only [chiCoeff, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_chi_mul_chi_powerset]
  -- only the pattern `projS S σ` survives
  rw [Finset.sum_eq_single (projS S σ)]
  · have h1 : ∀ x ∈ S, projS S σ x = σ x := fun x hx => by simp [projS, hx]
    rw [ite_eq_left h1, hf (projS S σ) σ h1]
    field_simp
  · intro ρ hρ hne
    rw [ite_eq_right, mul_zero]
    intro h
    apply hne
    funext x
    by_cases hx : x ∈ S
    · simp [projS, hx, h x hx]
    · have := (Finset.mem_filter.mp hρ).2 x hx
      simp [projS, hx, this]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [projS, hx]⟩) h

/-! ### Flip invariance -/

-- Flip all states on `S`.
def flipS (S : Finset X) (σ : X → Bool) : X → Bool := fun x => if x ∈ S then !σ x else σ x

omit [Fintype X] in
theorem flipS_flipS (S : Finset X) (σ : X → Bool) : flipS S (flipS S σ) = σ := by
  funext x; by_cases hx : x ∈ S <;> simp [flipS, hx]

omit [Fintype X] in
theorem chi_flipS {S A : Finset X} (hA : A ⊆ S) (σ : X → Bool) :
    chi A (flipS S σ) = (-1) ^ A.card * chi A σ := by
  unfold chi
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have : x ∈ S := hA hx
  cases h : σ x <;> simp [flipS, this, h, spin]

/- Flip-invariant functions have no odd character coefficients. -/
theorem chiCoeff_eq_zero_of_odd (S : Finset X) {f : (X → Bool) → ℝ}
    (hinv : ∀ σ, f (flipS S σ) = f σ) {A : Finset X} (hA : A ⊆ S) (hodd : Odd A.card) :
    chiCoeff S f A = 0 := by
  unfold chiCoeff
  have hsum : ∑ ρ ∈ patterns S, f ρ * chi A ρ = -∑ ρ ∈ patterns S, f ρ * chi A ρ := by
    have hmem : ∀ ρ ∈ patterns S, flipS S ρ ∈ patterns S := by
      intro ρ hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      simp [flipS, hx, (Finset.mem_filter.mp hρ).2 x hx]
    calc ∑ ρ ∈ patterns S, f ρ * chi A ρ
        = ∑ ρ ∈ patterns S, f (flipS S ρ) * chi A (flipS S ρ) :=
          Finset.sum_nbij' (flipS S) (flipS S) hmem hmem (fun ρ _ => flipS_flipS S ρ)
            (fun ρ _ => flipS_flipS S ρ) (fun ρ _ => by rw [flipS_flipS])
      _ = -∑ ρ ∈ patterns S, f ρ * chi A ρ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [hinv, chi_flipS hA, hodd.neg_one_pow]; ring
  have : ∑ ρ ∈ patterns S, f ρ * chi A ρ = 0 := by linarith
  rw [this, mul_zero]

/-! ### Characters of separated sets are uncorrelated -/

-- The recorded side `C` splits `S` when `S` meets both `C` and its complement.
def Splits (C S : Finset X) : Prop := (∃ x ∈ S, x ∈ C) ∧ ∃ y ∈ S, y ∉ C

omit [Fintype X] in
theorem even_inter_of_not_splits {C S A : Finset X} (h : ¬Splits C S) (hA : A ⊆ S)
    (hev : Even A.card) : Even (A ∩ C).card := by
  by_cases hin : ∀ x ∈ S, x ∈ C
  · rw [Finset.inter_eq_left.mpr fun x hx => hin x (hA hx)]; exact hev
  · push Not at hin
    obtain ⟨y, hyS, hyC⟩ := hin
    have hnone : ∀ x ∈ S, x ∉ C := fun x hxS hxC => h ⟨⟨x, hxS, hxC⟩, y, hyS, hyC⟩
    rw [show A ∩ C = ∅ from Finset.eq_empty_of_forall_notMem fun x hx =>
      hnone x (hA (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2]
    simp

omit [Fintype X] in
theorem oddW_union {E : List (Finset X × ℝ)} {A B : Finset X} (hAB : Disjoint A B)
    (h : ∀ e ∈ E, ¬(Odd (A ∩ e.1).card ∧ Odd (B ∩ e.1).card)) :
    oddW E (A ∪ B) = oddW E A + oddW E B := by
  unfold oddW
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hcard : ((A ∪ B) ∩ e.1).card = (A ∩ e.1).card + (B ∩ e.1).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hAB))]
  rw [hcard]
  have hne := h e he
  by_cases hA : Odd (A ∩ e.1).card <;> by_cases hB : Odd (B ∩ e.1).card
  · exact absurd ⟨hA, hB⟩ hne
  · have hB' := Nat.not_odd_iff_even.mp hB
    simp [hA, hA.add_even hB', hB]
  · have hA' := Nat.not_odd_iff_even.mp hA
    simp [hB, hA'.add_odd hB, hA]
  · rw [Nat.not_odd_iff_even] at hA hB
    simp [Nat.not_odd_iff_even.mpr (hA.add hB), Nat.not_odd_iff_even.mpr hA,
      Nat.not_odd_iff_even.mpr hB]

/- Under the leaf law, the characters of disjoint sets `A` (even) and `B` with no edge meeting
both oddly are uncorrelated. -/
theorem pmfExp_chi_union {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) {A B : Finset X} (hAB : Disjoint A B)
    (hA : Even A.card) (h : ∀ e ∈ utreeEdges T, ¬(Odd (A ∩ e.1).card ∧ Odd (B ∩ e.1).card)) :
    pmfExp (leafLaw T) (chi (A ∪ B)) = pmfExp (leafLaw T) (chi A) * pmfExp (leafLaw T) (chi B) := by
  have hsub : ∀ C : Finset X, C ⊆ labelSet T := fun C x _ => mem_labelSet.mpr (hL x)
  rw [pmfExp_leafLaw_chi T hT hnd _ (hsub _), pmfExp_leafLaw_chi T hT hnd _ (hsub _),
    pmfExp_leafLaw_chi T hT hnd _ (hsub _), Finset.card_union_of_disjoint hAB]
  simp only [hA, ite_true]
  by_cases hB : Even B.card
  · simp only [hA.add hB, hB, ite_true, oddW_union hAB h, neg_add, Real.exp_add]
  · have : ¬Even (A.card + B.card) := fun h' => hB ((Nat.even_add.mp h').mp hA)
    simp [this, hB]

theorem pmfExp_finset_sum {α : Type*} [Fintype α] {β : Type*} (p : PMF α) (F : Finset β)
    (g : β → α → ℝ) :
    pmfExp p (fun a => ∑ b ∈ F, g b a) = ∑ b ∈ F, pmfExp p (g b) := by
  simp only [pmfExp, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype X] in
theorem chi_union_eq_mul {A B : Finset X} (hAB : Disjoint A B) (σ : X → Bool) :
    chi (A ∪ B) σ = chi A σ * chi B σ := by
  simp only [chi, Finset.prod_union hAB]

theorem pmfExp_eq_sum_chiCoeff (p : PMF (X → Bool)) (S : Finset X) {f : (X → Bool) → ℝ}
    (hf : ∀ σ σ' : X → Bool, (∀ x ∈ S, σ x = σ' x) → f σ = f σ') :
    pmfExp p f = ∑ A ∈ S.powerset, chiCoeff S f A * pmfExp p (chi A) := by
  conv_lhs => rw [show f = fun σ => ∑ A ∈ S.powerset, chiCoeff S f A * chi A σ from
    funext (eq_sum_chiCoeff S hf)]
  rw [pmfExp_finset_sum]
  exact Finset.sum_congr rfl fun A _ => pmfExp_const_mul _ _ _

/- **Flip-invariant statistics of separated label sets are independent.** For an unrooted tree
with nonnegative branch lengths and distinct labels covering `X`, pairwise disjoint label sets
`S i` (`i ∈ s`) such that no edge splits two of them, and statistics `h i` of the states on
`S i` unchanged when all states in `S i` are flipped, the expectation of the product is the
product of the expectations. -/
theorem pmfExp_prod_of_flipInv {ι : Type*} {T : UTree X}
    (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels)
    (S : ι → Finset X) (h : ι → (X → Bool) → ℝ) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hsplit : ∀ e ∈ utreeEdges T, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬(Splits e.1 (S i) ∧ Splits e.1 (S j)))
    (hdep : ∀ i ∈ s, ∀ σ σ' : X → Bool, (∀ x ∈ S i, σ x = σ' x) → h i σ = h i σ')
    (hinv : ∀ i ∈ s, ∀ σ, h i (flipS (S i) σ) = h i σ) :
    pmfExp (leafLaw T) (fun σ => ∏ i ∈ s, h i σ) = ∏ i ∈ s, pmfExp (leafLaw T) (h i) := by
  classical
  -- strengthen: allow a character factor on a set separated from all `S i`
  suffices key : ∀ B : Finset X, (∀ i ∈ s, Disjoint B (S i)) →
      (∀ e ∈ utreeEdges T, Odd (B ∩ e.1).card → ∀ i ∈ s, ¬Splits e.1 (S i)) →
      pmfExp (leafLaw T) (fun σ => chi B σ * ∏ i ∈ s, h i σ) =
        pmfExp (leafLaw T) (chi B) * ∏ i ∈ s, pmfExp (leafLaw T) (h i) by
    have h0 := key ∅ (fun i _ => Finset.disjoint_empty_left _) (fun e _ hodd => by simp at hodd)
    have hchi0 : chi (∅ : Finset X) = fun _ => 1 := by funext σ; simp [chi]
    simp only [hchi0, one_mul, pmfExp_const] at h0
    exact h0
  induction s using Finset.induction_on with
  | empty =>
    intro B _ _
    simp only [Finset.prod_empty, mul_one]
  | insert a s ha ih =>
    intro B hBd hBodd
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j) := fun i hi j hj =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hsplit' : ∀ e ∈ utreeEdges T, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        ¬(Splits e.1 (S i) ∧ Splits e.1 (S j)) := fun e he i hi j hj =>
      hsplit e he i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hdep' : ∀ i ∈ s, ∀ σ σ' : X → Bool, (∀ x ∈ S i, σ x = σ' x) → h i σ = h i σ' :=
      fun i hi => hdep i (Finset.mem_insert_of_mem hi)
    have hinv' : ∀ i ∈ s, ∀ σ, h i (flipS (S i) σ) = h i σ :=
      fun i hi => hinv i (Finset.mem_insert_of_mem hi)
    have ih' := ih hdisj' hsplit' hdep' hinv'
    have haS := hdep a (Finset.mem_insert_self a s)
    have hainv := hinv a (Finset.mem_insert_self a s)
    -- expand `h a` in characters of even subsets of `S a`
    have hexp : ∀ σ, chi B σ * ∏ i ∈ insert a s, h i σ =
        ∑ A ∈ (S a).powerset, chiCoeff (S a) (h a) A *
          (chi (B ∪ A) σ * ∏ i ∈ s, h i σ) := by
      intro σ
      rw [Finset.prod_insert ha, eq_sum_chiCoeff (S a) haS σ, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hBA : Disjoint B A := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA)
        (hBd a (Finset.mem_insert_self a s))
      rw [chi_union_eq_mul hBA]
      ring
    simp only [hexp]
    rw [pmfExp_finset_sum]
    simp only [pmfExp_const_mul]
    rw [Finset.prod_insert ha, pmfExp_eq_sum_chiCoeff (leafLaw T) (S a) haS, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S a := Finset.mem_powerset.mp hA
    by_cases hodd : Odd A.card
    · rw [chiCoeff_eq_zero_of_odd (S a) hainv hAS hodd]; ring
    have hev : Even A.card := Nat.not_odd_iff_even.mp hodd
    have hBA : Disjoint B A :=
      Finset.disjoint_of_subset_right hAS (hBd a (Finset.mem_insert_self a s))
    -- edges meeting `A` oddly split `S a` only
    have hAodd : ∀ e ∈ utreeEdges T, Odd (A ∩ e.1).card → Splits e.1 (S a) := by
      intro e _ ho
      by_contra hns
      exact Nat.not_even_iff_odd.mpr ho (even_inter_of_not_splits hns hAS hev)
    have hBA_odd : ∀ e ∈ utreeEdges T, ¬(Odd (A ∩ e.1).card ∧ Odd (B ∩ e.1).card) := by
      rintro e he ⟨hoA, hoB⟩
      exact hBodd e he hoB a (Finset.mem_insert_self a s) (hAodd e he hoA)
    rw [ih' (B ∪ A) ?_ ?_]
    · rw [Finset.union_comm, pmfExp_chi_union hT hnd hL hBA.symm hev hBA_odd]
      ring
    · intro i hi
      refine Finset.disjoint_union_left.mpr ⟨hBd i (Finset.mem_insert_of_mem hi), ?_⟩
      exact Finset.disjoint_of_subset_left hAS
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h' => ha (h' ▸ hi)))
    · intro e he hoBA i hi
      have hcard : ((B ∪ A) ∩ e.1).card = (B ∩ e.1).card + (A ∩ e.1).card := by
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left hBA))]
      rw [hcard] at hoBA
      by_cases hoB : Odd (B ∩ e.1).card
      · exact hBodd e he hoB i (Finset.mem_insert_of_mem hi)
      · have hoA : Odd (A ∩ e.1).card := by
          have hBe : Even (B ∩ e.1).card := Nat.not_odd_iff_even.mp hoB
          rcases Nat.even_or_odd (A ∩ e.1).card with h1 | h1
          · exact absurd (hBe.add h1) (Nat.not_even_iff_odd.mpr hoBA)
          · exact h1
        intro hsi
        exact hsplit e he a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h' => ha (h' ▸ hi)) ⟨hAodd e he hoA, hsi⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
