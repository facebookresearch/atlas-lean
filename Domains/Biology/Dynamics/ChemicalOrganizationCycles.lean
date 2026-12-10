/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycles in chemical organizations

A set of species is closed when no reaction it supports produces a species outside it, and
self-maintaining when a strictly positive flux keeps every species from depleting; a closed
self-maintaining set is an organization. A reactive set meets each of its species in some
reaction it supports, and a cycle is a set of species joined in a directed causal loop. A
reactive semi-self-maintaining set strictly above a closed set always holds a new cycle, so
reactive organizations differ by cycles; species-set inclusion of reactive organizations
holds exactly when cycle-set inclusion holds, and every nonminimal reactive organization
contains a cycle.

Source: P. Kreyssig, G. Escuela, B. Reynaert, T. Veloz, B. Ibrahim, P. Dittrich, "Cycles
and the qualitative evolution of chemical systems", PLoS ONE (2012), Methods (closure,
self-maintenance, organizations, reactive sets) and Results (Definition 1, Lemma 1 with
proof, Corollary 1), https://doi.org/10.1371/journal.pone.0045772.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalOrganizationCyclesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The support of reaction `r`: the species occurring in its source complex. -/
def Support {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (r : ρ) : Finset S :=
  Finset.univ.filter (fun s => N.src r s ≠ 0)

/-- The product set of reaction `r`: the species occurring in its product complex. -/
def Products {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (r : ρ) : Finset S :=
  Finset.univ.filter (fun s => N.prod r s ≠ 0)

/-- The reactions `R_A`: those whose support is contained in `A`. -/
def ReactionsOn {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Finset ρ :=
  Finset.univ.filter (fun r => Support N r ⊆ A)

/-- `A` is closed: every reaction of `R_A` produces only species of `A`. -/
def IsClosed {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ r ∈ ReactionsOn N A, Products N r ⊆ A

/-- `A` is semi-self-maintaining: every species of `A` consumed by some reaction of `R_A`
is produced by some reaction of `R_A`. -/
def IsSemiSelfMaintaining {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ s ∈ A, (∃ r ∈ ReactionsOn N A, s ∈ Support N r) →
    ∃ r ∈ ReactionsOn N A, s ∈ Products N r

/-- `A` is self-maintaining: there is a flux vector `v`, strictly positive on `R_A`, under
which no species of `A` is depleted (`S v ≥ 0` for the stoichiometric matrix `S` of `R_A`
restricted to `A`). -/
def IsSelfMaintaining {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∃ v : ρ → ℝ, (∀ r ∈ ReactionsOn N A, 0 < v r) ∧
    ∀ a ∈ A, 0 ≤ ∑ r ∈ ReactionsOn N A, ((N.prod r a : ℝ) - (N.src r a : ℝ)) * v r

/-- `A` is an organization: a closed self-maintaining set. -/
def IsOrganization {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  IsClosed N A ∧ IsSelfMaintaining N A

/-- `A` is reactive: every species of `A` occurs in some reaction of `R_A`. -/
def IsReactive {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ s ∈ A, ∃ r ∈ ReactionsOn N A, s ∈ (Support N r ∪ Products N r)

/-- Species `a` is directly causally connected to `b`: some reaction has `a` in its support
and `b` in its product. -/
def CausallyConnected {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    (a b : S) : Prop :=
  ∃ r, a ∈ Support N r ∧ b ∈ Products N r

/-- `C` is a cycle: its species are exactly the vertices of a directed causal loop
`a₁ → a₂ → ⋯ → aₙ → a₁` (`n = 1` allowed, as a self-loop); the `aᵢ` need not be distinct. -/
def IsCycle {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (C : Finset S) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → S),
    (∀ s, s ∈ C ↔ ∃ i, a i = s) ∧
    ∀ i, CausallyConnected N (a i)
      (a ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)

/-- The set of cycles contained in `A`. -/
def CyclesIn {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (A : Finset S) :
    Set (Finset S) :=
  {C | IsCycle N C ∧ C ⊆ A}

private theorem cycle_of_repeat {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    (x : ℕ → S) (T : Finset S) (hxT : ∀ k, x k ∈ T)
    (hxC : ∀ k, CausallyConnected N (x (k + 1)) (x k)) {i j : ℕ} (hij : i < j)
    (hrep : x i = x j) : ∃ C, IsCycle N C ∧ C ⊆ T := by
  classical
  set n : ℕ := j - i - 1 with hn
  have hji : j - i = n + 1 := by omega
  refine ⟨Finset.univ.image (fun k : Fin (n + 1) => x (j - k.val)),
    ⟨n, (fun k => x (j - k.val)), ?_, ?_⟩, ?_⟩
  · intro s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  · intro k
    change CausallyConnected N (x (j - k.val)) (x (j - ((k.val + 1) % (n + 1))))
    have hle : k.val + 1 ≤ n + 1 := k.isLt
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : j - k.val = (j - (k.val + 1)) + 1 := by omega
      rw [h1]
      exact hxC _
    · have harg : j - k.val = i + 1 := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, harg, ← hrep]
      exact hxC i
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨k, rfl⟩ := hs
    exact hxT _

private theorem pred_in_sdiff {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    [Fintype ρ] [DecidableEq S] {A B : Finset S} (hBreact : IsReactive N B)
    (hBsemi : IsSemiSelfMaintaining N B) (hAclosed : IsClosed N A) {x : S}
    (hx : x ∈ B \ A) : ∃ y, y ∈ B \ A ∧ CausallyConnected N y x := by
  have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
  have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
  obtain ⟨r, hrB, hmem⟩ := hBreact x hxB
  have hprod : ∃ r ∈ ReactionsOn N B, x ∈ Products N r := by
    rcases Finset.mem_union.mp hmem with hsup | hprod
    · exact hBsemi x hxB ⟨r, hrB, hsup⟩
    · exact ⟨r, hrB, hprod⟩
  obtain ⟨r, hrB, hxprod⟩ := hprod
  have hrBsub : Support N r ⊆ B := (Finset.mem_filter.mp hrB).2
  have hrA : r ∉ ReactionsOn N A := by
    intro hr
    exact hxA (hAclosed r hr hxprod)
  have hsubA : ¬ Support N r ⊆ A := by
    intro hsub
    exact hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub⟩)
  obtain ⟨y, hyr, hyA⟩ := Finset.not_subset.mp hsubA
  exact ⟨y, Finset.mem_sdiff.mpr ⟨hrBsub hyr, hyA⟩, r, hyr, hxprod⟩

private theorem exists_cycle_in_sdiff {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    [Fintype ρ] [DecidableEq S] {A B : Finset S} (hBreact : IsReactive N B)
    (hBsemi : IsSemiSelfMaintaining N B) (hAclosed : IsClosed N A) (hsub : A ⊂ B) :
    ∃ C, IsCycle N C ∧ C ⊆ B \ A := by
  obtain ⟨x0, hx0B, hx0A⟩ := Finset.exists_of_ssubset hsub
  have hpred : ∀ x : S, ∃ y, x ∈ B \ A → y ∈ B \ A ∧ CausallyConnected N y x := by
    intro x
    by_cases hx : x ∈ B \ A
    · obtain ⟨y, hyT, hyC⟩ := pred_in_sdiff N hBreact hBsemi hAclosed hx
      exact ⟨y, fun _ => ⟨hyT, hyC⟩⟩
    · exact ⟨x, fun hxT => absurd hxT hx⟩
  choose f hf using hpred
  set T : Finset S := B \ A with hT
  have hx0T : x0 ∈ T := Finset.mem_sdiff.mpr ⟨hx0B, hx0A⟩
  have hall : ∀ k, (f^[k] x0) ∈ T := by
    intro k
    induction k with
    | zero => exact hx0T
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hf _ ih).1
  have hedge : ∀ k, CausallyConnected N (f^[k + 1] x0) (f^[k] x0) := by
    intro k
    rw [Function.iterate_succ_apply']
    exact (hf _ (hall k)).2
  have hcard : T.card < (Finset.univ : Finset (Fin (T.card + 1))).card := by simp
  obtain ⟨p, -, q, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun k : Fin (T.card + 1) => f^[k.val] x0) (fun k _ => hall _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : p.val < q.val := hlt
    have heq' : (fun k => f^[k] x0) p.val = (fun k => f^[k] x0) q.val := heq
    exact cycle_of_repeat N (fun k => f^[k] x0) T hall hedge hlt' heq'
  · have hgt' : q.val < p.val := hgt
    have heq' : (fun k => f^[k] x0) q.val = (fun k => f^[k] x0) p.val := heq.symm
    exact cycle_of_repeat N (fun k => f^[k] x0) T hall hedge hgt' heq'

private theorem isSelfMaintaining_isSemiSelfMaintaining {S ρ : Type*} (N : ReactionNetwork S ρ)
    [Fintype S] [Fintype ρ] [DecidableEq S] {A : Finset S}
    (h : IsSelfMaintaining N A) : IsSemiSelfMaintaining N A := by
  intro s hsA hcons
  obtain ⟨r0, hr0, hsup0⟩ := hcons
  by_contra hcon
  have hno : ∀ r ∈ ReactionsOn N A, s ∉ Products N r := by
    intro r hr hprod
    exact hcon ⟨r, hr, hprod⟩
  obtain ⟨v, hvpos, hnonneg⟩ := h
  have hsum := hnonneg s hsA
  have hneg : ∑ r ∈ ReactionsOn N A, ((N.prod r s : ℝ) - (N.src r s : ℝ)) * v r < 0 := by
    have hsrc0 : N.src r0 s ≠ 0 := by
      simpa [Support] using hsup0
    have hprod0 : N.prod r0 s = 0 := by
      simpa [Products] using hno r0 hr0
    have hsrcpos : (0 : ℝ) < N.src r0 s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsrc0)
    have hv0 : 0 < v r0 := hvpos r0 hr0
    have hterm0 : ((N.prod r0 s : ℝ) - (N.src r0 s : ℝ)) * v r0 < 0 := by
      have heq : ((N.prod r0 s : ℝ) - (N.src r0 s : ℝ)) * v r0
          = -((N.src r0 s : ℝ) * v r0) := by
        rw [hprod0]
        ring
      rw [heq]
      exact neg_neg_of_pos (mul_pos hsrcpos hv0)
    have hle : ∀ r ∈ ReactionsOn N A,
        ((N.prod r s : ℝ) - (N.src r s : ℝ)) * v r ≤ 0 := by
      intro r hr
      have hprod0 : N.prod r s = 0 := by
        simpa [Products] using hno r hr
      have hsrcnn : (0 : ℝ) ≤ N.src r s := Nat.cast_nonneg _
      have hvnn : (0 : ℝ) ≤ v r := le_of_lt (hvpos r hr)
      have heq : ((N.prod r s : ℝ) - (N.src r s : ℝ)) * v r
          = -((N.src r s : ℝ) * v r) := by
        rw [hprod0]
        ring
      rw [heq]
      exact neg_nonpos.mpr (mul_nonneg hsrcnn hvnn)
    have hlt : ∃ r ∈ ReactionsOn N A,
        ((N.prod r s : ℝ) - (N.src r s : ℝ)) * v r < 0 := ⟨r0, hr0, hterm0⟩
    have h := Finset.sum_lt_sum hle hlt
    simpa [Finset.sum_const_zero] using h
  linarith

private theorem isClosed_inter {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    [Fintype ρ] [DecidableEq S] {A B : Finset S} (hA : IsClosed N A) (hB : IsClosed N B) :
    IsClosed N (A ∩ B) := by
  intro r hr
  have hsub : Support N r ⊆ A ∩ B := (Finset.mem_filter.mp hr).2
  have hrA : r ∈ ReactionsOn N A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub.trans Finset.inter_subset_left⟩
  have hrB : r ∈ ReactionsOn N B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub.trans Finset.inter_subset_right⟩
  exact Finset.subset_inter (hA r hrA) (hB r hrB)

private theorem isCycle_nonempty {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    {C : Finset S} (h : IsCycle N C) : C.Nonempty := by
  obtain ⟨n, a, hmem, -⟩ := h
  exact ⟨a 0, (hmem _).mpr ⟨0, rfl⟩⟩

private theorem cycle_in_sdiff_not_subset {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    [DecidableEq S] {C A B : Finset S} (hcyc : IsCycle N C) (hsub : C ⊆ B \ A) :
    ¬ C ⊆ A := by
  intro h
  obtain ⟨x, hxC⟩ := isCycle_nonempty N hcyc
  exact (Finset.mem_sdiff.mp (hsub hxC)).2 (h hxC)

/-- **Cycles are necessary.** If `B` is a reactive semi-self-maintaining set that strictly
contains a closed set `A`, then `B \ A` contains a cycle. **Organizations differ by
cycles.** If `O1 ⊂ O2` are reactive organizations, then `O2` contains a cycle not contained
in `O1`. **Organizations are ordered like their cycle sets.** For reactive organizations,
species-set inclusion holds exactly when cycle-set inclusion holds. **Nonminimal
organizations contain a cycle.** Every reactive organization strictly above some closed set contains
a cycle. The source states this as "every reactive organization other than the smallest one"; the
two forms agree because the smallest organization is the closure of the inflow, a closed set, but
this declaration does not prove that identification.

Species and reactions range over finite types (`[Fintype S]`, `[Fintype ρ]`), and species
have decidable equality (`[DecidableEq S]`).

Source: P. Kreyssig, G. Escuela, B. Reynaert, T. Veloz, B. Ibrahim, P. Dittrich, "Cycles
and the qualitative evolution of chemical systems", PLoS ONE (2012), Methods (closure,
self-maintenance, organizations, reactive sets) and Results (Definition 1, Lemma 1 with
proof, Corollary 1), https://doi.org/10.1371/journal.pone.0045772. -/
public theorem cycles_necessary_and_organizations_ordered_by_cycles
    {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ] [DecidableEq S] :
    (∀ (A B : Finset S), IsReactive N B → IsSemiSelfMaintaining N B → IsClosed N A →
      A ⊂ B → ∃ C, IsCycle N C ∧ C ⊆ (B \ A)) ∧
    (∀ (O1 O2 : Finset S), IsReactive N O1 → IsOrganization N O1 → IsReactive N O2 →
      IsOrganization N O2 → O1 ⊂ O2 → ∃ C, IsCycle N C ∧ C ⊆ O2 ∧ ¬(C ⊆ O1)) ∧
    (∀ (O1 O2 : Finset S), IsReactive N O1 → IsOrganization N O1 → IsReactive N O2 →
      IsOrganization N O2 → (O1 ⊆ O2 ↔ CyclesIn N O1 ⊆ CyclesIn N O2)) ∧
    (∀ (O : Finset S), IsReactive N O → IsOrganization N O →
      (∃ A, IsClosed N A ∧ A ⊂ O) → ∃ C, IsCycle N C ∧ C ⊆ O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hBr hBs hAc hsub
    exact exists_cycle_in_sdiff N hBr hBs hAc hsub
  · intro O1 O2 hR1 hO1 hR2 hO2 hsub
    obtain ⟨C, hcyc, hCO⟩ :=
      exists_cycle_in_sdiff N hR2 (isSelfMaintaining_isSemiSelfMaintaining N hO2.2) hO1.1 hsub
    exact ⟨C, hcyc, hCO.trans Finset.sdiff_subset, cycle_in_sdiff_not_subset N hcyc hCO⟩
  · intro O1 O2 hR1 hO1 hR2 hO2
    constructor
    · intro hsub C hC
      exact ⟨hC.1, hC.2.trans hsub⟩
    · intro hcycsub
      by_contra hcon
      rw [Finset.not_subset] at hcon
      obtain ⟨s, hs1, hs2⟩ := hcon
      have hinter : O1 ∩ O2 ⊂ O1 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro heq
        apply hs2
        have hsI : s ∈ O1 ∩ O2 := by rw [heq]; exact hs1
        exact (Finset.mem_inter.mp hsI).2
      obtain ⟨C, hcyc, hCd⟩ := exists_cycle_in_sdiff N hR1
        (isSelfMaintaining_isSemiSelfMaintaining N hO1.2)
        (isClosed_inter N hO1.1 hO2.1) hinter
      have hC1 : C ∈ CyclesIn N O1 := ⟨hcyc, hCd.trans Finset.sdiff_subset⟩
      have hC2 := hcycsub hC1
      have hCO2 : C ⊆ O2 := hC2.2
      have hCdiff : C ⊆ O1 \ O2 := by
        intro x hx
        have hxI := hCd hx
        rw [Finset.mem_sdiff] at hxI ⊢
        refine ⟨hxI.1, ?_⟩
        intro hxO2
        exact hxI.2 (Finset.mem_inter.mpr ⟨hxI.1, hxO2⟩)
      exact cycle_in_sdiff_not_subset N hcyc hCdiff hCO2
  · intro O hR hO hA
    obtain ⟨A, hAc, hsub⟩ := hA
    obtain ⟨C, hcyc, hCO⟩ := exists_cycle_in_sdiff N hR
      (isSelfMaintaining_isSemiSelfMaintaining N hO.2) hAc hsub
    exact ⟨C, hcyc, hCO.trans Finset.sdiff_subset⟩

end WantedExt.Biology.ChemicalOrganizationCyclesWanted
