/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Kruskal's theorem and latent class models

For a real matrix `M` with `r` rows, the Kruskal rank of `M` is the largest `I` such that every
set of `I` rows of `M` is linearly independent. Three matrices `M_1, M_2, M_3` with `r` rows (of
lengths `κ_1, κ_2, κ_3`) determine the tensor `[M_1, M_2, M_3]` with entries
`∑_i M_1(i, u) M_2(i, v) M_3(i, w)`.

**Theorem 1** (Kruskal 1977, as stated by Allman–Matias–Rhodes 2009). If the Kruskal ranks
`I_1, I_2, I_3` satisfy `I_1 + I_2 + I_3 ≥ 2r + 2`, then `[M_1, M_2, M_3]` determines the `M_j`
up to simultaneous permutation of the rows and rescaling of the rows: if
`[N_1, N_2, N_3] = [M_1, M_2, M_3]`, there are a permutation `σ` and scalars `c_j(i)` with
`c_1(i) c_2(i) c_3(i) = 1` and `N_j(i, ·) = c_j(i) M_j(σ i, ·)`.

The latent class model `M(r; k_1, …, k_p)` has a hidden variable with `r` classes and `p`
observed variables, conditionally independent given the class, with `k_j` states. Its parameters
are the class proportions `π` (a probability vector) and, for each `j`, an `r × k_j` matrix
`M_j` with stochastic rows; the joint distribution is
`P(x_1, …, x_p) = ∑_i π_i ∏_j M_j(i, x_j)`.

**Theorem 4** (Allman–Matias–Rhodes 2009). If the observed variables have a tripartition
`S_1 ⊔ S_2 ⊔ S_3` into nonempty parts with `κ_t = ∏_{j ∈ S_t} k_j` and
`min(r, κ_1) + min(r, κ_2) + min(r, κ_3) ≥ 2r + 2`, then the parameters of `M(r; k_1, …, k_p)`
are generically identifiable up to label swapping.

Generically identifiable means: identifiability holds outside the zero set of some polynomial in
the parameters that does not vanish identically on the parameter space. Theorem 4 is proved by
applying Theorem 1 to three agglomerated variables, so only Theorem 1 is stated here; the module
defines the latent class model, its coordinates and identifiability up to label swapping. The
paper's variant with fixed positive class proportions, its hidden Markov model result (Theorem 6,
whose treatment of the initial distribution is not reproduced here), and its results for random
graph mixtures and nonparametric mixtures (Theorems 7-9) are not stated.

The proof formalizes Landsberg's permutation-lemma route: contraction matrices and Sylvester's
rank inequality verify the permutation lemma separately for each factor; separating functionals
then show that the three permutations agree and that the three row scalings multiply to one.
Rhodes is used only as an independent source for the theorem statement. The proof uses the
upper-bound and row-independence components of each exact Kruskal-rank hypothesis; the final
dependence witness remains in `IsKruskalRank` because the source defines the rank exactly.

## References

* [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables* (Theorems 1 and 4)][allman2009identifiability]
* [J. M. Landsberg, *Kruskal's theorem* (Lemma 4 and Theorem 3, pp. 2–3)][landsberg2009kruskal]
* [J. A. Rhodes, *A concise proof of Kruskal's theorem on tensor decomposition* (Theorem 3,
  pp. 4–7)][rhodes2009concise]
-/

@[expose] public section

namespace KruskalPermutation

open Module

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

private lemma natCard_eq_card_filter [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Nat.card {i // P i} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of members of the family `c` that lie in `V`. -/
private noncomputable def cnt (c : ι → E) (V : Submodule K E) : ℕ := Nat.card {i // c i ∈ V}

private lemma cnt_eq [Fintype ι] (c : ι → E) (V : Submodule K E) [DecidablePred fun i => c i ∈ V] :
    cnt c V = (Finset.univ.filter fun i => c i ∈ V).card :=
  natCard_eq_card_filter _

private lemma card_filter_mem_of_le [Fintype ι] (c : ι → E) {V F : Submodule K E} (hVF : V ≤ F)
    [DecidablePred fun i => c i ∈ V] [DecidablePred fun i => c i ∈ F] :
    (Finset.univ.filter fun i => c i ∈ F).card =
      (Finset.univ.filter fun i => c i ∈ V).card +
        (Finset.univ.filter fun i => c i ∉ V ∧ c i ∈ F).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hv : c i ∈ V
      exacts [Or.inl hv, Or.inr ⟨hv, h⟩]
    · rintro (h | h)
      exacts [hVF h, h.2]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h2.1 h1

private lemma card_filter_not [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => ¬ P i).card = Fintype.card ι - (Finset.univ.filter P).card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at this
  omega

/-- The counting induction behind Kruskal's permutation lemma. -/
private theorem perm_claim [FiniteDimensional K E] [Finite ι] (c c' : ι → E)
    (hcS : ∀ i, c i ∈ Submodule.span K (Set.range c'))
    (H : ∀ f : Module.Dual K E,
      finrank K (Submodule.span K (Set.range c')) ≤ Nat.card {i // f (c' i) = 0} + 1 →
        Nat.card {i // f (c' i) = 0} ≤ Nat.card {i // f (c i) = 0}) :
    ∀ t : ℕ, ∀ V : Submodule K E, V ≤ Submodule.span K (Set.range c') →
      finrank K V + 1 + t = finrank K (Submodule.span K (Set.range c')) →
      finrank K V ≤ cnt c' V → cnt c' V ≤ cnt c V := by
  classical
  have := Fintype.ofFinite ι
  set S := Submodule.span K (Set.range c') with hS
  have hc'S : ∀ i, c' i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  intro t
  induction t with
  | zero =>
    intro V hVS hdim hV
    have hlt : V < S := lt_of_le_of_ne hVS (fun h => by rw [h] at hdim; omega)
    obtain ⟨v, hvS, hvV⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨f, hfv, hfV⟩ := Submodule.exists_le_ker_of_notMem hvV
    have hfV' : ∀ x ∈ V, f x = 0 := fun x hx => hfV hx
    have hker : V = LinearMap.ker f ⊓ S := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact le_inf (fun x hx => hfV' x hx) hVS
      · have hlt' : LinearMap.ker f ⊓ S < S := lt_of_le_of_ne inf_le_right (fun h => hfv (by
          have : v ∈ LinearMap.ker f ⊓ S := by rw [h]; exact hvS
          exact this.1))
        have := Submodule.finrank_lt_finrank_of_lt hlt'
        omega
    have key : ∀ x ∈ S, f x = 0 ↔ x ∈ V := fun x hx => by
      rw [hker]
      simp [hx]
    have e1 : (Finset.univ.filter fun i => f (c' i) = 0) = Finset.univ.filter fun i => c' i ∈ V :=
      Finset.filter_congr (fun i _ => key _ (hc'S i))
    have e2 : (Finset.univ.filter fun i => f (c i) = 0) = Finset.univ.filter fun i => c i ∈ V :=
      Finset.filter_congr (fun i _ => key _ (hcS i))
    rw [cnt_eq] at hV
    have := H f (by rw [natCard_eq_card_filter, e1]; omega)
    rw [natCard_eq_card_filter, natCard_eq_card_filter, e1, e2] at this
    rw [cnt_eq, cnt_eq]
    exact this
  | succ t ih =>
    intro V hVS hdim hV
    set O' := Finset.univ.filter fun i => c' i ∉ V with hO'
    set Oc := Finset.univ.filter fun i => c i ∉ V with hOc
    let F : ι → Submodule K E := fun i => V ⊔ K ∙ c' i
    set 𝓕 := O'.image F with h𝓕def
    have hFdim : ∀ i ∈ O', finrank K (F i) = finrank K V + 1 := fun i hi =>
      Submodule.finrank_sup_span_singleton (Finset.mem_filter.mp hi).2
    have hFS : ∀ i, F i ≤ S := fun i =>
      sup_le hVS ((Submodule.span_singleton_le_iff_mem _ _).mpr (hc'S i))
    have hVF : ∀ i, V ≤ F i := fun i => le_sup_left
    have hmemF : ∀ i, c' i ∈ F i := fun i =>
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h𝓕 : ∀ G ∈ 𝓕, V ≤ G ∧ finrank K G = finrank K V + 1 := by
      intro G hG
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG
      exact ⟨hVF i, hFdim i hi⟩
    -- the induction hypothesis on each `G ∈ 𝓕`
    have hIH : ∀ G ∈ 𝓕, cnt c' G ≤ cnt c G := by
      intro G hG
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG
      apply ih (F i) (hFS i) (by rw [hFdim i hi]; omega)
      rw [hFdim i hi]
      have : cnt c' V + 1 ≤ cnt c' (F i) := by
        rw [cnt_eq, cnt_eq, card_filter_mem_of_le c' (hVF i)]
        apply Nat.add_le_add_left
        apply Finset.card_pos.mpr
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hmemF i⟩⟩
      omega
    -- counting for `c'`
    have hsum' : 𝓕.card * cnt c' V + O'.card ≤ ∑ G ∈ 𝓕, cnt c' G := by
      have e : ∀ G ∈ 𝓕, cnt c' G = cnt c' V + (O'.filter fun i => c' i ∈ G).card := by
        intro G hG
        rw [cnt_eq, cnt_eq, card_filter_mem_of_le c' (h𝓕 G hG).1, hO', Finset.filter_filter]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      apply Nat.add_le_add_left
      have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (G : Submodule K E) i => c' i ∈ G) (s := 𝓕) (t := O')
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
      rw [hdc]
      calc O'.card = ∑ _i ∈ O', 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.card_pos.mpr
          ⟨F i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F hi, hmemF i⟩⟩
    -- counting for `c`
    have hsum : ∑ G ∈ 𝓕, cnt c G ≤ 𝓕.card * cnt c V + Oc.card := by
      have e : ∀ G ∈ 𝓕, cnt c G = cnt c V + (Oc.filter fun i => c i ∈ G).card := by
        intro G hG
        rw [cnt_eq, cnt_eq, card_filter_mem_of_le c (h𝓕 G hG).1, hOc, Finset.filter_filter]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      apply Nat.add_le_add_left
      have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (G : Submodule K E) i => c i ∈ G) (s := 𝓕) (t := Oc)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
      rw [hdc]
      calc ∑ j ∈ Oc, (𝓕.filter fun G => c j ∈ G).card ≤ ∑ _j ∈ Oc, 1 := by
            apply Finset.sum_le_sum
            intro j hj
            have hjV : c j ∉ V := (Finset.mem_filter.mp hj).2
            rw [Finset.card_le_one]
            have hG : ∀ G ∈ 𝓕.filter fun G => c j ∈ G, G = V ⊔ K ∙ c j := by
              intro G hG
              obtain ⟨hG𝓕, hjG⟩ := Finset.mem_filter.mp hG
              symm
              apply Submodule.eq_of_le_of_finrank_le
              · exact sup_le (h𝓕 G hG𝓕).1 ((Submodule.span_singleton_le_iff_mem _ _).mpr hjG)
              · rw [(h𝓕 G hG𝓕).2, Submodule.finrank_sup_span_singleton hjV]
            intro a ha b hb
            rw [hG a ha, hG b hb]
        _ = Oc.card := by simp
    have hIHsum : ∑ G ∈ 𝓕, cnt c' G ≤ ∑ G ∈ 𝓕, cnt c G := Finset.sum_le_sum hIH
    -- there are at least two `G`
    have hm : 2 ≤ 𝓕.card := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hdimS : finrank K S ≤ finrank K V + 1 := by
        by_cases hO : O'.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hO
          have hall : ∀ G ∈ 𝓕, G = F i₀ := fun G hG =>
            Finset.card_le_one.mp (by omega) G hG (F i₀) (Finset.mem_image_of_mem F hi₀)
          have hSle : S ≤ F i₀ := by
            rw [hS, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            by_cases hi : c' i ∈ V
            · exact hVF i₀ hi
            · have : F i = F i₀ := hall _ (Finset.mem_image_of_mem F
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
              exact this ▸ hmemF i
          calc finrank K S ≤ finrank K (F i₀) := Submodule.finrank_mono hSle
            _ = finrank K V + 1 := hFdim i₀ hi₀
        · have hSle : S ≤ V := by
            rw [hS, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            by_contra hi
            exact hO ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          have := Submodule.finrank_mono hSle
          omega
      omega
    have hO'c : O'.card = Fintype.card ι - cnt c' V := by
      rw [hO', card_filter_not (fun i => c' i ∈ V), cnt_eq]
    have hOcc : Oc.card = Fintype.card ι - cnt c V := by
      rw [hOc, card_filter_not (fun i => c i ∈ V), cnt_eq]
    have ha : cnt c V ≤ Fintype.card ι := by
      rw [cnt_eq]; exact Finset.card_le_univ _
    have ha' : cnt c' V ≤ Fintype.card ι := by
      rw [cnt_eq]; exact Finset.card_le_univ _
    have hfin := hsum'.trans (hIHsum.trans hsum)
    rw [hO'c, hOcc] at hfin
    by_contra hcon
    replace hcon := not_le.mp hcon
    have h1 : 𝓕.card * cnt c V + (Fintype.card ι - cnt c V) <
        𝓕.card * cnt c' V + (Fintype.card ι - cnt c' V) := by
      have : 𝓕.card * cnt c V + cnt c' V < 𝓕.card * cnt c' V + cnt c V := by nlinarith
      omega
    omega

/-- **Kruskal's permutation lemma.** If the vectors `c i` are nonzero and pairwise
non-proportional, the `c' i` span a space of dimension at least `2`, and every functional that
kills at least `dim span c' - 1` of the `c'` kills at least as many of the `c`, then the `c'` are
the `c` up to a permutation and nonzero rescaling. -/
private theorem permutation_lemma [FiniteDimensional K E] [Finite ι] (c c' : ι → E)
    (hc0 : ∀ i, c i ≠ 0)
    (hc : ∀ i j, c j ∈ K ∙ c i → i = j)
    (hdim : 2 ≤ finrank K (Submodule.span K (Set.range c')))
    (H : ∀ f : Module.Dual K E,
      finrank K (Submodule.span K (Set.range c')) ≤ Nat.card {i // f (c' i) = 0} + 1 →
        Nat.card {i // f (c' i) = 0} ≤ Nat.card {i // f (c i) = 0}) :
    ∃ σ : Equiv.Perm ι, ∃ μ : ι → K, ∀ i, μ i ≠ 0 ∧ c' i = μ i • c (σ i) := by
  classical
  have := Fintype.ofFinite ι
  set S := Submodule.span K (Set.range c') with hS
  have hc'S : ∀ i, c' i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  -- every `c i` lies in the span of the `c'`
  have hcS : ∀ i, c i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨f, hfi, hfS⟩ := Submodule.exists_le_ker_of_notMem hi
    have hf0 : ∀ j, f (c' j) = 0 := fun j => hfS (hc'S j)
    have hall : Nat.card {j // f (c' j) = 0} = Fintype.card ι := by
      rw [natCard_eq_card_filter, Finset.filter_true_of_mem (fun j _ => hf0 j), Finset.card_univ]
    have hk : finrank K S ≤ Fintype.card ι := finrank_range_le_card c'
    have := H f (by rw [hall]; omega)
    rw [hall, natCard_eq_card_filter] at this
    have hfilt : (Finset.univ.filter fun j => f (c j) = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) this)
    have hmem : i ∈ Finset.univ.filter fun j => f (c j) = 0 := by
      rw [hfilt]; exact Finset.mem_univ i
    exact hfi (Finset.mem_filter.mp hmem).2
  have claim := perm_claim c c' hcS H
  rw [← hS] at claim
  -- no `c' i` is zero
  have hc'0 : ∀ i, c' i ≠ 0 := by
    have h0 := claim (finrank K S - 1) ⊥ bot_le (by rw [finrank_bot]; omega)
      (by rw [finrank_bot]; exact Nat.zero_le _)
    intro i hi
    have hpos : 0 < cnt c' (⊥ : Submodule K E) := by
      rw [cnt_eq]
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have hz : cnt c (⊥ : Submodule K E) = 0 := by
      rw [cnt_eq]
      simp [hc0]
    omega
  -- the line through each `c' i` contains exactly one `c'` and one `c`
  have hline : ∀ i, cnt c' (K ∙ c' i) ≤ cnt c (K ∙ c' i) := fun i =>
    claim (finrank K S - 2) _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (hc'S i))
      (by rw [finrank_span_singleton (hc'0 i)]; omega)
      (by
        rw [finrank_span_singleton (hc'0 i), cnt_eq]
        exact Finset.card_pos.mpr ⟨i, by simp [Submodule.mem_span_singleton_self]⟩)
  have hcle : ∀ i, cnt c (K ∙ c' i) ≤ 1 := by
    intro i
    rw [cnt_eq, Finset.card_le_one]
    intro a ha b hb
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp ha).2
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hb).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hc0 a (by rw [← hx, zero_smul])
    apply hc
    refine Submodule.mem_span_singleton.mpr ⟨y * x⁻¹, ?_⟩
    rw [← hx, ← hy, smul_smul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have hex : ∀ i, ∃ j, c j ∈ K ∙ c' i := by
    intro i
    have h1 : 1 ≤ cnt c (K ∙ c' i) := by
      refine le_trans ?_ (hline i)
      rw [cnt_eq]
      exact Finset.card_pos.mpr ⟨i, by simp [Submodule.mem_span_singleton_self]⟩
    rw [cnt_eq] at h1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have huniq : ∀ i i', c' i' ∈ K ∙ c' i → i' = i := by
    intro i i' h
    have h1 : cnt c' (K ∙ c' i) ≤ 1 := (hline i).trans (hcle i)
    rw [cnt_eq, Finset.card_le_one] at h1
    exact h1 i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.mem_span_singleton_self _⟩)
  choose σ hσ using hex
  -- each `c (σ i)` is a nonzero multiple of `c' i`
  have hmul : ∀ i, ∃ a : K, a ≠ 0 ∧ a • c' i = c (σ i) := by
    intro i
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hσ i)
    refine ⟨a, ?_, ha⟩
    rintro rfl
    exact hc0 (σ i) (by rw [← ha, zero_smul])
  choose a ha0 ha using hmul
  have hinj : Function.Injective σ := by
    intro i i' h
    refine (huniq i i' ?_).symm
    refine Submodule.mem_span_singleton.mpr ⟨(a i')⁻¹ * a i, ?_⟩
    rw [mul_smul, ha i, h, ← ha i', smul_smul, inv_mul_cancel₀ (ha0 i'), one_smul]
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), fun i => (a i)⁻¹,
    fun i => ⟨inv_ne_zero (ha0 i), ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  rw [← ha i, smul_smul, inv_mul_cancel₀ (ha0 i), one_smul]

end KruskalPermutation

open Matrix

namespace WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

variable {r : ℕ}

/-- **The tensor of three row families.** For matrices `M₁`, `M₂`, and `M₃` with the same `r`
rows, the `(u, v, w)` entry of `[M₁, M₂, M₃]` is
`∑ i, M₁ i u * M₂ i v * M₃ i w`.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§4, p. 11)][allman2009identifiability]. -/
noncomputable def tensorEntry {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ)
    (M₂ : Fin r → Fin κ₂ → ℝ) (M₃ : Fin r → Fin κ₃ → ℝ)
    (u : Fin κ₁) (v : Fin κ₂) (w : Fin κ₃) : ℝ :=
  ∑ i, M₁ i u * M₂ i v * M₃ i w

/-- **Exact row Kruskal rank.** `M` (with `r` rows) has Kruskal rank exactly `I` when `I ≤ r`,
every set of `I` rows is linearly independent, and, if `I < r`, some set of `I + 1` rows is
linearly dependent.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§4, p. 11)][allman2009identifiability]. -/
def IsKruskalRank {κ : ℕ} (M : Fin r → Fin κ → ℝ) (I : ℕ) : Prop :=
  I ≤ r ∧ (∀ s : Finset (Fin r), s.card = I → LinearIndependent ℝ fun i : s => M i) ∧
    (I < r → ∃ s : Finset (Fin r), s.card = I + 1 ∧ ¬ LinearIndependent ℝ fun i : s => M i)

private lemma IsKruskalRank.linearIndependent_of_card_le {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) {s : Finset (Fin r)} (hs : s.card ≤ I) :
    LinearIndependent ℝ fun i : s => M i := by
  classical
  obtain ⟨t, hst, htc⟩ := Finset.exists_superset_card_eq hs (by simpa using h.1)
  exact (h.2.1 t htc).comp (fun i : s => (⟨i.1, hst i.2⟩ : t))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

private lemma IsKruskalRank.min_le_finrank_span {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) (U : Finset (Fin r)) :
    min U.card I ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : U => M i)) := by
  classical
  obtain ⟨t, htU, htc⟩ := Finset.exists_subset_card_eq (min_le_left U.card I)
  have hli := h.linearIndependent_of_card_le (s := t) (by omega)
  rw [← htc]
  calc t.card = Fintype.card t := (Fintype.card_coe t).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : t => M i)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, htU i.2⟩, rfl⟩))

/-- The contraction `∑_i y_i M₁(i, ·) ⊗ M₂(i, ·)` as a `κ₁ × κ₂` matrix. -/
private noncomputable def contr {κ₁ κ₂ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (y : Fin r → ℝ) : Matrix (Fin κ₁) (Fin κ₂) ℝ :=
  (Matrix.of M₁)ᵀ * Matrix.diagonal y * Matrix.of M₂

private lemma contr_apply {κ₁ κ₂ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (y : Fin r → ℝ) (u : Fin κ₁) (v : Fin κ₂) :
    contr M₁ M₂ y u v = ∑ i, M₁ i u * y i * M₂ i v := by
  simp [contr, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']

private lemma rank_contr_le {κ₁ κ₂ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (y : Fin r → ℝ) :
    (contr M₁ M₂ y).rank ≤ (Finset.univ.filter fun i => y i ≠ 0).card := by
  classical
  unfold contr
  calc _ ≤ ((Matrix.of M₁)ᵀ * Matrix.diagonal y).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (Matrix.diagonal y).rank := Matrix.rank_mul_le_right _ _
    _ = _ := by rw [Matrix.rank_diagonal, Fintype.card_subtype]

private lemma rank_contr_ge {κ₁ κ₂ : ℕ} {M₁ : Fin r → Fin κ₁ → ℝ} {M₂ : Fin r → Fin κ₂ → ℝ}
    {I₁ I₂ : ℕ} (h₁ : IsKruskalRank M₁ I₁) (h₂ : IsKruskalRank M₂ I₂) (y : Fin r → ℝ) :
    min (Finset.univ.filter fun i => y i ≠ 0).card I₁ +
      min (Finset.univ.filter fun i => y i ≠ 0).card I₂ ≤
      (contr M₁ M₂ y).rank + (Finset.univ.filter fun i => y i ≠ 0).card := by
  classical
  set U := Finset.univ.filter fun i => y i ≠ 0 with hU
  let A : Matrix U (Fin κ₁) ℝ := Matrix.of fun i u => M₁ i u
  let B : Matrix U (Fin κ₂) ℝ := Matrix.of fun i v => M₂ i v
  let yU : U → ℝ := fun i => y i
  have hcontr : contr M₁ M₂ y = Aᵀ * (Matrix.diagonal yU * B) := by
    ext u v
    rw [contr_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, A, B, yU, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_coe_sort U (fun i => M₁ i u * (y i * M₂ i v)), hU,
      Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _ hi h0
      apply hi
      rw [h0]
      ring
  have hsyl := Matrix.rank_mul_ge Aᵀ (Matrix.diagonal yU * B)
  have hdet : IsUnit (Matrix.diagonal yU).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact (Finset.mem_filter.mp i.2).2
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, Matrix.rank_transpose,
    ← hcontr, Fintype.card_coe] at hsyl
  have hA : min U.card I₁ ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact h₁.min_le_finrank_span U
  have hB : min U.card I₂ ≤ B.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact h₂.min_le_finrank_span U
  omega

private lemma tensorEntry_slice {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (f : Module.Dual ℝ (Fin κ₃ → ℝ)) (u : Fin κ₁) (v : Fin κ₂) :
    f (fun w => tensorEntry M₁ M₂ M₃ u v w) = ∑ i, M₁ i u * M₂ i v * f (M₃ i) := by
  have h : (fun w => tensorEntry M₁ M₂ M₃ u v w) = ∑ i, (M₁ i u * M₂ i v) • M₃ i := by
    funext w
    simp [tensorEntry, Finset.sum_apply, smul_eq_mul]
  rw [h, map_sum]
  simp [map_smul, smul_eq_mul]

private lemma contr_dual {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (f : Module.Dual ℝ (Fin κ₃ → ℝ)) :
    contr M₁ M₂ (fun i => f (M₃ i)) =
      Matrix.of fun u v => f (fun w => tensorEntry M₁ M₂ M₃ u v w) := by
  ext u v
  rw [contr_apply, Matrix.of_apply, tensorEntry_slice]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma double_slice {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (f : Module.Dual ℝ (Fin κ₃ → ℝ))
    (g : Module.Dual ℝ (Fin κ₂ → ℝ)) (u : Fin κ₁) :
    g (fun v => f (fun w => tensorEntry M₁ M₂ M₃ u v w)) =
      ∑ i, M₁ i u * g (M₂ i) * f (M₃ i) := by
  have h : (fun v => f (fun w => tensorEntry M₁ M₂ M₃ u v w)) =
      ∑ i, (M₁ i u * f (M₃ i)) • M₂ i := by
    funext v
    rw [tensorEntry_slice]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma tensorEntry_rotate {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (u : Fin κ₁) (v : Fin κ₂) (w : Fin κ₃) :
    tensorEntry M₂ M₃ M₁ v w u = tensorEntry M₁ M₂ M₃ u v w := by
  unfold tensorEntry
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma tensorEntry_swap {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (u : Fin κ₁) (v : Fin κ₂) (w : Fin κ₃) :
    tensorEntry M₂ M₁ M₃ v u w = tensorEntry M₁ M₂ M₃ u v w := by
  unfold tensorEntry
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma IsKruskalRank.le_finrank_span {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) : I ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range M)) := by
  classical
  obtain ⟨t, -, htc⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r))) (by simpa using h.1)
  have hli := h.2.1 t htc
  calc I = Fintype.card t := by simp [htc]
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : t => M i)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩))

private lemma IsKruskalRank.notMem_span {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S)
    (hcard : S.card + 1 ≤ I) : M j ∉ Submodule.span ℝ (M '' (S : Set (Fin r))) := by
  classical
  have hli : LinearIndepOn ℝ M ((insert j S : Finset (Fin r)) : Set (Fin r)) :=
    h.linearIndependent_of_card_le (by rw [Finset.card_insert_of_notMem hj]; exact hcard)
  rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hj)] at hli
  exact hli.2

private lemma IsKruskalRank.ne_zero {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) (hI : 1 ≤ I) (i : Fin r) : M i ≠ 0 := by
  have := h.notMem_span (j := i) (S := ∅) (by simp) (by simpa using hI)
  intro h0
  apply this
  rw [h0]
  exact Submodule.zero_mem _

private lemma IsKruskalRank.eq_of_mem_span_singleton {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) (hI : 2 ≤ I) {i j : Fin r} (hji : M j ∈ ℝ ∙ M i) : i = j := by
  classical
  by_contra hij
  have := h.notMem_span (j := j) (S := {i}) (by simpa [eq_comm] using hij) (by simpa using hI)
  apply this
  simpa using hji

private lemma IsKruskalRank.exists_dual {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S)
    (hcard : S.card + 1 ≤ I) :
    ∃ f : Module.Dual ℝ (Fin κ → ℝ), f (M j) ≠ 0 ∧ ∀ i ∈ S, f (M i) = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem (h.notMem_span hj hcard)
  exact ⟨f, hf, fun i hi => hle (Submodule.subset_span ⟨i, hi, rfl⟩)⟩

/-- Kruskal's theorem for the third factor: under Kruskal's condition, `N₃` is a row
permutation and nonzero row rescaling of `M₃`. -/
private theorem kruskal_mode3 {κ₁ κ₂ κ₃ : ℕ} {M₁ : Fin r → Fin κ₁ → ℝ} {M₂ : Fin r → Fin κ₂ → ℝ}
    {M₃ : Fin r → Fin κ₃ → ℝ} {I₁ I₂ I₃ : ℕ} (h₁ : IsKruskalRank M₁ I₁)
    (h₂ : IsKruskalRank M₂ I₂) (h₃ : IsKruskalRank M₃ I₃) (hsum : 2 * r + 2 ≤ I₁ + I₂ + I₃)
    {N₁ : Fin r → Fin κ₁ → ℝ} {N₂ : Fin r → Fin κ₂ → ℝ} {N₃ : Fin r → Fin κ₃ → ℝ}
    (hsame : ∀ u v w, tensorEntry N₁ N₂ N₃ u v w = tensorEntry M₁ M₂ M₃ u v w) :
    ∃ σ : Equiv.Perm (Fin r), ∃ c : Fin r → ℝ, ∀ i, c i ≠ 0 ∧ N₃ i = c i • M₃ (σ i) := by
  classical
  have hI₁ := h₁.1
  have hI₂ := h₂.1
  have hI₃ := h₃.1
  have hcontr : ∀ f : Module.Dual ℝ (Fin κ₃ → ℝ),
      contr N₁ N₂ (fun i => f (N₃ i)) = contr M₁ M₂ (fun i => f (M₃ i)) := by
    intro f
    rw [contr_dual, contr_dual]
    ext u v
    simp only [Matrix.of_apply]
    congr 1
    funext w
    exact hsame u v w
  have hcomp : ∀ f : Module.Dual ℝ (Fin κ₃ → ℝ),
      min (Finset.univ.filter fun i => f (M₃ i) ≠ 0).card I₁ +
        min (Finset.univ.filter fun i => f (M₃ i) ≠ 0).card I₂ ≤
        (Finset.univ.filter fun i => f (N₃ i) ≠ 0).card +
          (Finset.univ.filter fun i => f (M₃ i) ≠ 0).card := by
    intro f
    have h1 := rank_contr_ge h₁ h₂ (fun i => f (M₃ i))
    have h2 := rank_contr_le N₁ N₂ (fun i => f (N₃ i))
    rw [hcontr] at h2
    omega
  have hcardle : ∀ f : Module.Dual ℝ (Fin κ₃ → ℝ),
      (Finset.univ.filter fun i => f (M₃ i) ≠ 0).card ≤ r := fun f => by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i => f (M₃ i) ≠ 0)
  have hspan : Submodule.span ℝ (Set.range M₃) ≤ Submodule.span ℝ (Set.range N₃) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hi
    obtain ⟨f, hfi, hfS⟩ := Submodule.exists_le_ker_of_notMem hi
    have hN : (Finset.univ.filter fun j => f (N₃ j) ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      exact not_not.mpr (hfS (Submodule.subset_span ⟨j, rfl⟩))
    have hc := hcomp f
    rw [hN] at hc
    have hpos : 0 < (Finset.univ.filter fun j => f (M₃ j) ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, by simpa using hfi⟩
    have := hcardle f
    omega
  have hrank : I₃ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range N₃)) :=
    h₃.le_finrank_span.trans (Submodule.finrank_mono hspan)
  have H : ∀ f : Module.Dual ℝ (Fin κ₃ → ℝ),
      Module.finrank ℝ (Submodule.span ℝ (Set.range N₃)) ≤ Nat.card {i // f (N₃ i) = 0} + 1 →
        Nat.card {i // f (N₃ i) = 0} ≤ Nat.card {i // f (M₃ i) = 0} := by
    intro f hf
    rw [KruskalPermutation.natCard_eq_card_filter] at hf ⊢
    rw [KruskalPermutation.natCard_eq_card_filter]
    have e1 : (Finset.univ.filter fun i => f (N₃ i) = 0).card +
        (Finset.univ.filter fun i => f (N₃ i) ≠ 0).card = r := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun i => f (N₃ i) = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have e2 : (Finset.univ.filter fun i => f (M₃ i) = 0).card +
        (Finset.univ.filter fun i => f (M₃ i) ≠ 0).card = r := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun i => f (M₃ i) = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hc := hcomp f
    have := hcardle f
    omega
  obtain ⟨σ, μ, hμ⟩ := KruskalPermutation.permutation_lemma (K := ℝ) M₃ N₃ (h₃.ne_zero (by omega))
    (fun i j hji => h₃.eq_of_mem_span_singleton (by omega) hji) (by omega) H
  exact ⟨σ, μ, hμ⟩

/-- Under Kruskal's condition, the row permutations found for the first and third factors
agree. -/
private lemma perm_agree {κ₁ κ₂ κ₃ : ℕ} {M₁ : Fin r → Fin κ₁ → ℝ} {M₂ : Fin r → Fin κ₂ → ℝ}
    {M₃ : Fin r → Fin κ₃ → ℝ} {I₁ I₂ I₃ : ℕ} (h₁ : IsKruskalRank M₁ I₁)
    (h₂ : IsKruskalRank M₂ I₂) (h₃ : IsKruskalRank M₃ I₃) (hsum : 2 * r + 2 ≤ I₁ + I₂ + I₃)
    {N₁ : Fin r → Fin κ₁ → ℝ} {N₂ : Fin r → Fin κ₂ → ℝ} {N₃ : Fin r → Fin κ₃ → ℝ}
    (hsame : ∀ u v w, tensorEntry N₁ N₂ N₃ u v w = tensorEntry M₁ M₂ M₃ u v w)
    {σ₁ σ₂ σ₃ : Equiv.Perm (Fin r)} {c₁ c₂ c₃ : Fin r → ℝ}
    (hc₁ : ∀ i, c₁ i ≠ 0 ∧ N₁ i = c₁ i • M₁ (σ₁ i))
    (hc₂ : ∀ i, c₂ i ≠ 0 ∧ N₂ i = c₂ i • M₂ (σ₂ i))
    (hc₃ : ∀ i, c₃ i ≠ 0 ∧ N₃ i = c₃ i • M₃ (σ₃ i)) (i₀ : Fin r) :
    σ₁ i₀ = σ₃ i₀ := by
  classical
  have hI₁ := h₁.1
  have hI₂ := h₂.1
  have hI₃ := h₃.1
  by_contra hne
  set j₀ := σ₃ i₀ with hj₀
  set j₁ := σ₁ i₀ with hj₁
  -- a set `S` of `I₃ - 1` rows containing `j₁` but not `j₀`
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ.erase j₀).erase j₁) (n := I₃ - 2) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega)
  have hj₁T : j₁ ∉ T := fun h => by simpa using hTsub h
  have hj₀T : j₀ ∉ T := fun h => by simpa using (Finset.mem_erase.mp (hTsub h)).2
  set S := insert j₁ T with hSdef
  have hj₀S : j₀ ∉ S := by
    rw [hSdef, Finset.mem_insert, not_or]
    exact ⟨fun h => hne h.symm, hj₀T⟩
  have hScard : S.card = I₃ - 1 := by
    rw [hSdef, Finset.card_insert_of_notMem hj₁T, hTcard]
    omega
  obtain ⟨f, hf0, hfS⟩ := h₃.exists_dual hj₀S (by omega)
  -- the rows where `f` does not vanish avoid `S`
  set U := Finset.univ.filter fun j => f (M₃ j) ≠ 0 with hU
  have hUS : ∀ j ∈ U, j ∉ S := fun j hj hjS => (Finset.mem_filter.mp hj).2 (hfS j hjS)
  have hUcard : U.card + S.card ≤ r := by
    have : Disjoint U S := Finset.disjoint_left.mpr hUS
    have := Finset.card_union_of_disjoint this
    have hle := Finset.card_le_univ (U ∪ S)
    rw [Fintype.card_fin] at hle
    omega
  have hj₀U : j₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩
  have hj₁U : j₁ ∉ U := fun h => hUS j₁ h (Finset.mem_insert_self _ _)
  -- a functional `g` on the second factor isolating the term of `i₀`
  set W := (Finset.univ.filter fun i => i ≠ i₀ ∧ f (M₃ (σ₃ i)) ≠ 0).image σ₂ with hW
  have hσ₂W : σ₂ i₀ ∉ W := by
    rw [hW, Finset.mem_image]
    rintro ⟨i, hi, hii⟩
    exact (Finset.mem_filter.mp hi).2.1 (σ₂.injective hii)
  have hWcard : W.card + 1 ≤ I₂ := by
    have h1 : W.card ≤ (U.erase j₀).card := by
      refine (Finset.card_image_le).trans ?_
      refine Finset.card_le_card_of_injOn σ₃ ?_ σ₃.injective.injOn
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun h => hi'.1 (σ₃.injective h),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩⟩
    rw [Finset.card_erase_of_mem hj₀U] at h1
    have : 1 ≤ U.card := Finset.card_pos.mpr ⟨j₀, hj₀U⟩
    omega
  obtain ⟨g, hg0, hgW⟩ := h₂.exists_dual hσ₂W hWcard
  -- the two decompositions give the same contraction against `g` and `f`
  have hid : ∀ u, ∑ j, M₁ j u * g (M₂ j) * f (M₃ j) = ∑ i, N₁ i u * g (N₂ i) * f (N₃ i) := by
    intro u
    rw [← double_slice, ← double_slice]
    congr 1
    funext v
    congr 1
    funext w
    exact (hsame u v w).symm
  set d := c₁ i₀ * (c₂ i₀ * g (M₂ (σ₂ i₀))) * (c₃ i₀ * f (M₃ j₀)) with hd
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (hc₁ i₀).1 (mul_ne_zero (hc₂ i₀).1 hg0))
      (mul_ne_zero (hc₃ i₀).1 hf0)
  have hR : ∀ u, ∑ i, N₁ i u * g (N₂ i) * f (N₃ i) = d * M₁ j₁ u := by
    intro u
    rw [Finset.sum_eq_single i₀]
    · rw [(hc₁ i₀).2, (hc₂ i₀).2, (hc₃ i₀).2, map_smul, map_smul, Pi.smul_apply, hd, hj₁, hj₀]
      simp only [smul_eq_mul]
      ring
    · intro i _ hi
      rw [(hc₂ i).2, (hc₃ i).2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      by_cases hy : f (M₃ (σ₃ i)) = 0
      · rw [hy]
        ring
      · have : g (M₂ (σ₂ i)) = 0 :=
          hgW _ (Finset.mem_image_of_mem σ₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hy⟩))
        rw [this]
        ring
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hvec : d • M₁ j₁ = ∑ j ∈ U, (g (M₂ j) * f (M₃ j)) • M₁ j := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← hR u, ← hid u, hU, Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _ hj h0
      apply hj
      rw [h0]
      ring
  have hmem : M₁ j₁ ∈ Submodule.span ℝ (M₁ '' (U : Set (Fin r))) := by
    have : d • M₁ j₁ ∈ Submodule.span ℝ (M₁ '' (U : Set (Fin r))) := by
      rw [hvec]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    exact (Submodule.smul_mem_iff _ hd0).mp this
  exact h₁.notMem_span hj₁U (by omega) hmem

/-- Once the three permutations agree, the three scalings multiply to `1`. -/
private lemma scale_one {κ₁ κ₂ κ₃ : ℕ} {M₁ : Fin r → Fin κ₁ → ℝ} {M₂ : Fin r → Fin κ₂ → ℝ}
    {M₃ : Fin r → Fin κ₃ → ℝ} {I₁ I₂ I₃ : ℕ} (h₁ : IsKruskalRank M₁ I₁)
    (h₂ : IsKruskalRank M₂ I₂) (h₃ : IsKruskalRank M₃ I₃) (hsum : 2 * r + 2 ≤ I₁ + I₂ + I₃)
    {N₁ : Fin r → Fin κ₁ → ℝ} {N₂ : Fin r → Fin κ₂ → ℝ} {N₃ : Fin r → Fin κ₃ → ℝ}
    (hsame : ∀ u v w, tensorEntry N₁ N₂ N₃ u v w = tensorEntry M₁ M₂ M₃ u v w)
    {σ : Equiv.Perm (Fin r)} {c₁ c₂ c₃ : Fin r → ℝ}
    (hc₁ : ∀ i, N₁ i = c₁ i • M₁ (σ i)) (hc₂ : ∀ i, N₂ i = c₂ i • M₂ (σ i))
    (hc₃ : ∀ i, N₃ i = c₃ i • M₃ (σ i)) (i₀ : Fin r) :
    c₁ i₀ * c₂ i₀ * c₃ i₀ = 1 := by
  classical
  have hI₁ := h₁.1
  have hI₂ := h₂.1
  have hI₃ := h₃.1
  set j₀ := σ i₀ with hj₀
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase j₀) (n := I₃ - 1) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega)
  have hj₀S : j₀ ∉ S := fun h => by simpa using hSsub h
  obtain ⟨f, hf0, hfS⟩ := h₃.exists_dual hj₀S (by omega)
  set U := Finset.univ.filter fun j => f (M₃ j) ≠ 0 with hU
  have hUS : ∀ j ∈ U, j ∉ S := fun j hj hjS => (Finset.mem_filter.mp hj).2 (hfS j hjS)
  have hUcard : U.card + S.card ≤ r := by
    have : Disjoint U S := Finset.disjoint_left.mpr hUS
    have := Finset.card_union_of_disjoint this
    have hle := Finset.card_le_univ (U ∪ S)
    rw [Fintype.card_fin] at hle
    omega
  have hj₀U : j₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩
  have hj₀E : j₀ ∉ U.erase j₀ := Finset.notMem_erase _ _
  have hEcard : (U.erase j₀).card + 1 ≤ I₂ := by
    rw [Finset.card_erase_of_mem hj₀U]
    have : 1 ≤ U.card := Finset.card_pos.mpr ⟨j₀, hj₀U⟩
    omega
  obtain ⟨g, hg0, hgE⟩ := h₂.exists_dual hj₀E hEcard
  have hid : ∀ u, ∑ j, M₁ j u * g (M₂ j) * f (M₃ j) = ∑ i, N₁ i u * g (N₂ i) * f (N₃ i) := by
    intro u
    rw [← double_slice, ← double_slice]
    congr 1
    funext v
    congr 1
    funext w
    exact (hsame u v w).symm
  have hvanish : ∀ j, j ≠ j₀ → g (M₂ j) * f (M₃ j) = 0 := by
    intro j hj
    by_cases hy : f (M₃ j) = 0
    · rw [hy, mul_zero]
    · rw [hgE j (Finset.mem_erase.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩),
        zero_mul]
  have hL : ∀ u, ∑ j, M₁ j u * g (M₂ j) * f (M₃ j) = M₁ j₀ u * (g (M₂ j₀) * f (M₃ j₀)) := by
    intro u
    rw [Finset.sum_eq_single j₀]
    · ring
    · intro j _ hj
      rw [mul_assoc, hvanish j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hR : ∀ u, ∑ i, N₁ i u * g (N₂ i) * f (N₃ i) =
      c₁ i₀ * c₂ i₀ * c₃ i₀ * (M₁ j₀ u * (g (M₂ j₀) * f (M₃ j₀))) := by
    intro u
    rw [Finset.sum_eq_single i₀]
    · rw [hc₁ i₀, hc₂ i₀, hc₃ i₀, map_smul, map_smul, Pi.smul_apply, hj₀]
      simp only [smul_eq_mul]
      ring
    · intro i _ hi
      rw [hc₁ i, hc₂ i, hc₃ i, map_smul, map_smul, Pi.smul_apply]
      simp only [smul_eq_mul]
      have := hvanish (σ i) (fun h => hi (σ.injective h))
      calc c₁ i * M₁ (σ i) u * (c₂ i * g (M₂ (σ i))) * (c₃ i * f (M₃ (σ i)))
          = c₁ i * M₁ (σ i) u * c₂ i * c₃ i * (g (M₂ (σ i)) * f (M₃ (σ i))) := by ring
        _ = 0 := by rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hne : M₁ j₀ ≠ 0 := h₁.ne_zero (by omega) j₀
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
  have key := hid u
  rw [hL u, hR u] at key
  have hgf : g (M₂ j₀) * f (M₃ j₀) ≠ 0 := mul_ne_zero hg0 hf0
  have h2 : (c₁ i₀ * c₂ i₀ * c₃ i₀ - 1) * (M₁ j₀ u * (g (M₂ j₀) * f (M₃ j₀))) = 0 := by
    linear_combination -key
  rcases mul_eq_zero.mp h2 with h | h
  · linear_combination h
  · exact absurd h (mul_ne_zero hu hgf)

/-- **Kruskal's theorem** (Allman–Matias–Rhodes 2009, Theorem 1). Let `M_1, M_2, M_3` be real
matrices with `r` rows and Kruskal ranks exactly `I_1, I_2, I_3`, with
`I_1 + I_2 + I_3 ≥ 2r + 2`. If real matrices `N_1, N_2, N_3` of the same shapes give the same
tensor, then there are a permutation `σ` of the rows and scalars `c_1, c_2, c_3` with
`c_1(i) c_2(i) c_3(i) = 1` and `N_j(i, ·) = c_j(i) M_j(σ i, ·)` for every row `i` and every `j`.

Source: E. S. Allman, C. Matias and J. A. Rhodes, Ann. Statist. 37 (2009) 3099-3132, Theorem 1
(Kruskal 1977). -/
theorem kruskal_theorem {κ₁ κ₂ κ₃ : ℕ} (M₁ : Fin r → Fin κ₁ → ℝ)
    (M₂ : Fin r → Fin κ₂ → ℝ) (M₃ : Fin r → Fin κ₃ → ℝ) {I₁ I₂ I₃ : ℕ}
    (h₁ : IsKruskalRank M₁ I₁) (h₂ : IsKruskalRank M₂ I₂) (h₃ : IsKruskalRank M₃ I₃)
    (hsum : 2 * r + 2 ≤ I₁ + I₂ + I₃) (N₁ : Fin r → Fin κ₁ → ℝ) (N₂ : Fin r → Fin κ₂ → ℝ)
    (N₃ : Fin r → Fin κ₃ → ℝ)
    (hsame : ∀ u v w, tensorEntry N₁ N₂ N₃ u v w = tensorEntry M₁ M₂ M₃ u v w) :
    ∃ σ : Equiv.Perm (Fin r), ∃ c₁ c₂ c₃ : Fin r → ℝ, (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      ∀ i, (∀ u, N₁ i u = c₁ i * M₁ (σ i) u) ∧ (∀ v, N₂ i v = c₂ i * M₂ (σ i) v) ∧
        ∀ w, N₃ i w = c₃ i * M₃ (σ i) w := by
  obtain ⟨σ₃, c₃, hc₃⟩ := kruskal_mode3 h₁ h₂ h₃ hsum hsame
  obtain ⟨σ₁, c₁, hc₁⟩ := kruskal_mode3 h₂ h₃ h₁ (by omega) (N₁ := N₂) (N₂ := N₃) (N₃ := N₁)
    (fun v w u => (tensorEntry_rotate N₁ N₂ N₃ u v w).trans
      ((hsame u v w).trans (tensorEntry_rotate M₁ M₂ M₃ u v w).symm))
  obtain ⟨σ₂, c₂, hc₂⟩ := kruskal_mode3 h₃ h₁ h₂ (by omega) (N₁ := N₃) (N₂ := N₁) (N₃ := N₂)
    (fun w u v => (tensorEntry_rotate N₂ N₃ N₁ v w u).trans
      ((tensorEntry_rotate N₁ N₂ N₃ u v w).trans ((hsame u v w).trans
        ((tensorEntry_rotate M₁ M₂ M₃ u v w).symm.trans
          (tensorEntry_rotate M₂ M₃ M₁ v w u).symm))))
  have hσ₁ : ∀ i, σ₁ i = σ₃ i := perm_agree h₁ h₂ h₃ hsum hsame hc₁ hc₂ hc₃
  have hσ₂ : ∀ i, σ₂ i = σ₃ i := perm_agree h₂ h₁ h₃ (by omega) (N₁ := N₂) (N₂ := N₁)
    (N₃ := N₃) (fun v u w => (tensorEntry_swap N₁ N₂ N₃ u v w).trans
      ((hsame u v w).trans (tensorEntry_swap M₁ M₂ M₃ u v w).symm))
    hc₂ hc₁ hc₃
  have hN₁ : ∀ i, N₁ i = c₁ i • M₁ (σ₃ i) := fun i => by rw [(hc₁ i).2, hσ₁]
  have hN₂ : ∀ i, N₂ i = c₂ i • M₂ (σ₃ i) := fun i => by rw [(hc₂ i).2, hσ₂]
  have hN₃ : ∀ i, N₃ i = c₃ i • M₃ (σ₃ i) := fun i => (hc₃ i).2
  refine ⟨σ₃, c₁, c₂, c₃, scale_one h₁ h₂ h₃ hsum hsame hN₁ hN₂ hN₃, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro u
    rw [hN₁ i]
    rfl
  · intro v
    rw [hN₂ i]
    rfl
  · intro w
    rw [hN₃ i]
    rfl

/-- **Parameters of a finite latent-class model.** A point of `M(r; k₁, …, kₚ)` consists of
nonnegative class proportions `π` summing to one and, for every observed variable `j`, a matrix
`M j` whose `r` nonnegative rows of length `k j` each sum to one. Allman–Matias–Rhodes take the
class proportions in `(0, 1)^r`; this structure permits zero proportions while retaining
normalization.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§3, (1), pp. 9–10)][allman2009identifiability]. -/
structure LatentClassParams (r p : ℕ) (k : Fin p → ℕ) where
  /-- The class proportions. -/
  π : Fin r → ℝ
  /-- The conditional distribution of observed variable `j` given each class. -/
  M : (j : Fin p) → Fin r → Fin (k j) → ℝ
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  M_nonneg : ∀ j i u, 0 ≤ M j i u
  M_sum : ∀ j i, ∑ u, M j i u = 1

namespace LatentClassParams

variable {p : ℕ} {k : Fin p → ℕ}

/-- **Joint distribution of a latent-class parameter.** At an observed state `x`,
`P.joint x = ∑ i, P.π i * ∏ j, P.M j i (x j)`.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§3, (1), pp. 9–10)][allman2009identifiability]. -/
noncomputable def joint (P : LatentClassParams r p k) (x : (j : Fin p) → Fin (k j)) : ℝ :=
  ∑ i, P.π i * ∏ j, P.M j i (x j)

/-- **Coordinates of a latent-class parameter.** This function records the `r` class proportions
and every conditional probability `P.M j i u` in one real-valued coordinate family.

Source: introduced here. -/
def coords (P : LatentClassParams r p k) : Fin r ⊕ (Σ j : Fin p, Fin r × Fin (k j)) → ℝ :=
  Sum.elim P.π fun e => P.M e.1 e.2.1 e.2.2

/-- **Identifiability up to label swapping at a parameter.** `P` is identifiable when every
`P'` with the same joint distribution is obtained by one permutation `σ` of the `r` classes:
`P'.π i = P.π (σ i)` and `P'.M j i u = P.M j (σ i) u` for all `i`, `j`, and `u`.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§2, p. 3; §3, p. 10)][allman2009identifiability]. -/
def IsIdentifiableAt (P : LatentClassParams r p k) : Prop :=
  ∀ P' : LatentClassParams r p k, P'.joint = P.joint →
    ∃ σ : Equiv.Perm (Fin r), ∀ i, P'.π i = P.π (σ i) ∧ ∀ j u, P'.M j i u = P.M j (σ i) u

end LatentClassParams

end WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted
