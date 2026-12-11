/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Order.Prod.Lex.Basic

/-!
# Strict encompassment of finite first-order terms is well-founded

For finite ranked terms `s`, `t` with variables, `s` **encompasses** `t`
(`MathlibExt.Logic.StrictEncompassmentWanted.Encompasses`) when some subterm of
`s` (`MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm`, the root allowed)
is an instance of `t` under simultaneous substitution for variables. **Strict**
encompassment (`MathlibExt.Logic.StrictEncompassmentWanted.StrictEncompasses`)
holds when `s` encompasses `t` but `t` does not encompass `s`.

The main result,
`MathlibExt.Logic.StrictEncompassmentWanted.strictEncompasses_transitive_irreflexive_wellFounded`,
states that strict encompassment of `FirstOrder.Language.Term` is transitive,
irreflexive and well-founded. Encompassment is transitive, and the strict part
of a transitive relation is transitive and irreflexive, so reflexivity is never
needed. For well-foundedness, every strict step
`MathlibExt.Logic.StrictEncompassmentWanted.StrictEncompasses s t` strictly
decreases the lexicographic measure
`MathlibExt.Logic.StrictEncompassmentWanted.encompassMeasure s`, the pair of
the node count (`MathlibExt.Logic.StrictEncompassmentWanted.termSize`, private)
and the node count minus the number of distinct variables
(`FirstOrder.Language.Term.varFinset`): substitution never decreases node
count, so a strict step either drops the node count or, at equal node count,
goes through the root with single-node images while the encompassed term gains
a distinct variable — for otherwise the variable images would be injective on
the support with no constant image, and the inverse substitution would exhibit
the reverse encompassment.

## Main results

* `MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm`
* `MathlibExt.Logic.StrictEncompassmentWanted.Encompasses`
* `MathlibExt.Logic.StrictEncompassmentWanted.StrictEncompasses`
* `MathlibExt.Logic.StrictEncompassmentWanted.strictEncompasses_transitive_irreflexive_wellFounded`

Private helpers: `MathlibExt.Logic.StrictEncompassmentWanted.termSize`,
`MathlibExt.Logic.StrictEncompassmentWanted.subst_subst`,
`MathlibExt.Logic.StrictEncompassmentWanted.isSubterm_refl`,
`MathlibExt.Logic.StrictEncompassmentWanted.isSubterm_trans`,
`MathlibExt.Logic.StrictEncompassmentWanted.isSubterm_subst`,
`MathlibExt.Logic.StrictEncompassmentWanted.encompasses_trans`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_ge_one`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_func_lt`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_subst_ge`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_subterm_le`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_le_of_encompasses`,
`MathlibExt.Logic.StrictEncompassmentWanted.isSubterm_eq_of_size_eq`,
`MathlibExt.Logic.StrictEncompassmentWanted.termSize_subst_eq_of_mem`,
`MathlibExt.Logic.StrictEncompassmentWanted.card_varFinset_le_termSize`,
`MathlibExt.Logic.StrictEncompassmentWanted.varFinset_subst`,
`MathlibExt.Logic.StrictEncompassmentWanted.size_eq_one_eq_var`,
`MathlibExt.Logic.StrictEncompassmentWanted.varImage`,
`MathlibExt.Logic.StrictEncompassmentWanted.varImage_spec`,
`MathlibExt.Logic.StrictEncompassmentWanted.varImage_eq`,
`MathlibExt.Logic.StrictEncompassmentWanted.subst_eq_self_of_mem`,
`MathlibExt.Logic.StrictEncompassmentWanted.card_varFinset_lt_of_not_encompasses`,
`MathlibExt.Logic.StrictEncompassmentWanted.strict_step_size_or_card`,
`MathlibExt.Logic.StrictEncompassmentWanted.encompassMeasure`.

## References

* U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §4.6, p. 124,
  definition and Lemma 4.32; positions and substitutions: §3.1, pp. 47–48.
  https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf
-/

@[expose] public section

namespace MathlibExt.Logic.StrictEncompassmentWanted

/-- `t` occurs as a subterm of `s`, including at the root. -/
def IsSubterm {L : FirstOrder.Language} {α : Type*} (t : L.Term α) : L.Term α → Prop
  | .var x => t = .var x
  | .func f ts => t = .func f ts ∨ ∃ i, IsSubterm t (ts i)

/-- A subterm of `s` is an instance of `t` under simultaneous substitution for variables. -/
def Encompasses {L : FirstOrder.Language} {α : Type*} (s t : L.Term α) : Prop :=
  ∃ σ : α → L.Term α, IsSubterm (t.subst σ) s

/-- `s` encompasses `t`, but `t` does not encompass `s`. -/
def StrictEncompasses {L : FirstOrder.Language} {α : Type*} (s t : L.Term α) : Prop :=
  Encompasses s t ∧ ¬ Encompasses t s

/-- Node count of a term: variables count one, function applications count one
plus the node counts of the arguments. -/
@[simp] private def termSize {L : FirstOrder.Language} {α : Type*} : L.Term α → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

/-- Successive substitutions compose: substituting `σ` then `τ` is substituting
each variable for its `σ`-image with `τ` applied. -/
private theorem subst_subst {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t with
  | var x => simp only [FirstOrder.Language.Term.subst]
  | func f ts ih => simp only [FirstOrder.Language.Term.subst, ih]

/-- Every term is a subterm of itself, at the root. -/
private theorem isSubterm_refl {L : FirstOrder.Language} {α : Type*} (t : L.Term α) :
    IsSubterm t t := by
  cases t with
  | var x => rfl
  | func f ts => exact Or.inl rfl

/-- Subterm occurrence is transitive. -/
private theorem isSubterm_trans {L : FirstOrder.Language} {α : Type*}
    {a b c : L.Term α} (hab : IsSubterm a b) (hbc : IsSubterm b c) :
    IsSubterm a c := by
  induction c generalizing a b with
  | var x =>
      simp only [IsSubterm] at hbc
      subst hbc
      exact hab
  | func f ts ih =>
      simp only [IsSubterm] at hbc
      rcases hbc with rfl | ⟨i, hi⟩
      · exact hab
      · exact Or.inr ⟨i, ih i hab hi⟩

/-- A subterm occurrence survives substitution on both sides. -/
private theorem isSubterm_subst {L : FirstOrder.Language} {α β : Type*}
    {a t : L.Term α} (σ : α → L.Term β) (h : IsSubterm a t) :
    IsSubterm (a.subst σ) (t.subst σ) := by
  induction t generalizing a with
  | var x =>
      simp only [IsSubterm] at h
      subst h
      exact isSubterm_refl _
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.subst, IsSubterm] at h ⊢
      rcases h with rfl | ⟨i, hi⟩
      · simp
      · exact Or.inr ⟨i, ih i hi⟩

/-- Encompassment is transitive: follow the two witnessing positions
successively and compose the substitutions. -/
private theorem encompasses_trans {L : FirstOrder.Language} {α : Type*}
    {s t u : L.Term α} (hst : Encompasses s t) (htu : Encompasses t u) :
    Encompasses s u := by
  obtain ⟨σ, hσ⟩ := hst
  obtain ⟨τ, hτ⟩ := htu
  refine ⟨fun x => (τ x).subst σ, ?_⟩
  rw [← subst_subst]
  exact isSubterm_trans (isSubterm_subst σ hτ) hσ

/-- Every term has at least one node. -/
private theorem termSize_ge_one {L : FirstOrder.Language} {α : Type*} (t : L.Term α) :
    1 ≤ termSize t := by
  cases t <;> simp only [termSize] <;> omega

/-- An argument of a function application is smaller than the application. -/
private theorem termSize_func_lt {L : FirstOrder.Language} {α : Type*} {l : ℕ}
    (f : L.Functions l) (ts : Fin l → L.Term α) (i : Fin l) :
    termSize (ts i) < termSize (FirstOrder.Language.Term.func f ts) := by
  simp only [termSize]
  have h : termSize (ts i) ≤ ∑ j, termSize (ts j) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (termSize (ts j)))
      (Finset.mem_univ i)
  omega

/-- Substitution never decreases node count. -/
private theorem termSize_subst_ge {L : FirstOrder.Language} {α β : Type*}
    (t : L.Term α) (σ : α → L.Term β) : termSize t ≤ termSize (t.subst σ) := by
  induction t with
  | var x => simpa [FirstOrder.Language.Term.subst] using termSize_ge_one (σ x)
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.subst, termSize]
      have hle : ∑ i, termSize (ts i) ≤ ∑ i, termSize ((ts i).subst σ) :=
        Finset.sum_le_sum (fun (i) (_ : i ∈ Finset.univ) => ih i)
      omega

/-- A subterm has no more nodes than the term it occurs in. -/
private theorem termSize_subterm_le {L : FirstOrder.Language} {α : Type*}
    {u s : L.Term α} (h : IsSubterm u s) : termSize u ≤ termSize s := by
  induction s generalizing u with
  | var x =>
      simp only [IsSubterm] at h
      subst h
      exact le_rfl
  | func f ts ih =>
      simp only [IsSubterm] at h
      rcases h with rfl | ⟨i, hi⟩
      · exact le_rfl
      · exact (ih i hi).trans (termSize_func_lt f ts i).le

/-- Encompassment never increases node count. -/
private theorem termSize_le_of_encompasses {L : FirstOrder.Language} {α : Type*}
    {s t : L.Term α} (h : Encompasses s t) : termSize t ≤ termSize s := by
  obtain ⟨σ, hσ⟩ := h
  exact (termSize_subst_ge t σ).trans (termSize_subterm_le hσ)

/-- A subterm with as many nodes as the term it occurs in is the term itself:
a proper subterm has fewer nodes, so the occurrence is at the root. -/
private theorem isSubterm_eq_of_size_eq {L : FirstOrder.Language} {α : Type*}
    {u s : L.Term α} (h : IsSubterm u s) (heq : termSize u = termSize s) :
    u = s := by
  induction s generalizing u with
  | var x =>
      simp only [IsSubterm] at h
      exact h
  | func f ts _ih =>
      simp only [IsSubterm] at h
      rcases h with rfl | ⟨i, hi⟩
      · rfl
      · have hle : termSize u ≤ termSize (ts i) := termSize_subterm_le hi
        have hlt : termSize (ts i) < termSize (FirstOrder.Language.Term.func f ts) :=
          termSize_func_lt f ts i
        omega

/-- If substitution preserves node count, every occurring variable maps to a
single-node term: a larger image would strictly grow the count. -/
private theorem termSize_subst_eq_of_mem {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] {t : L.Term α} {σ : α → L.Term β}
    (heq : termSize (t.subst σ) = termSize t) {x : α} (hx : x ∈ t.varFinset) :
    termSize (σ x) = 1 := by
  induction t with
  | var y =>
      simp only [FirstOrder.Language.Term.subst, termSize] at heq
      simp only [FirstOrder.Language.Term.varFinset, Finset.mem_singleton] at hx
      subst hx
      exact heq
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.subst, termSize] at heq
      have hle : ∀ (i) (_ : i ∈ Finset.univ),
          termSize (ts i) ≤ termSize ((ts i).subst σ) :=
        fun i _ => termSize_subst_ge _ _
      have heq' : ∑ i, termSize (ts i) = ∑ i, termSize ((ts i).subst σ) := by omega
      have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq'
      simp only [FirstOrder.Language.Term.varFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hx
      obtain ⟨i, hxi⟩ := hx
      exact ih i (hall i (Finset.mem_univ i)).symm hxi

/-- The variables of a substituted term are the variables of the images of the
variables of the original term. -/
private theorem varFinset_subst {L : FirstOrder.Language} {α β : Type*} [DecidableEq α]
    [DecidableEq β] (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion (fun x => (σ x).varFinset) := by
  induction t with
  | var x => simp
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.subst, FirstOrder.Language.Term.varFinset, ih]
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, x, hxi, hy⟩
        exact ⟨x, ⟨i, hxi⟩, hy⟩
      · rintro ⟨x, ⟨i, hxi⟩, hy⟩
        exact ⟨i, x, hxi, hy⟩

/-- A single-node term containing a variable is that variable: the only other
single-node terms are nullary function applications, which contain no variable
because some argument would have to contain it while the node count forces
every argument to have zero nodes. -/
private theorem size_eq_one_eq_var {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {u : L.Term α} (h : termSize u = 1) {y : α} (hy : y ∈ u.varFinset) :
    u = FirstOrder.Language.Term.var y := by
  cases u with
  | var x =>
      simp only [FirstOrder.Language.Term.varFinset, Finset.mem_singleton] at hy
      subst hy
      rfl
  | func f ts =>
      simp only [FirstOrder.Language.Term.varFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hy
      obtain ⟨i, _⟩ := hy
      simp only [termSize] at h
      have hsum : ∑ j, termSize (ts j) = 0 := by omega
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp hsum i
          (Finset.mem_univ i)
      have h1 := termSize_ge_one (ts i)
      omega

/-- A term has at least as many nodes as distinct variables. -/
private theorem card_varFinset_le_termSize {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] (t : L.Term α) : t.varFinset.card ≤ termSize t := by
  induction t with
  | var x => simp
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.varFinset, termSize]
      have h1 : (Finset.univ.biUnion fun i => (ts i).varFinset).card ≤
          ∑ i, ((ts i).varFinset).card := Finset.card_biUnion_le
      have h2 : ∑ i, ((ts i).varFinset).card ≤ ∑ i, termSize (ts i) :=
        Finset.sum_le_sum (fun (i) (_ : i ∈ Finset.univ) => ih i)
      omega

open scoped Classical in
/-- The variable `σ x` maps to when that image is a variable, and `x` itself
otherwise. -/
private noncomputable def varImage {L : FirstOrder.Language} {α : Type*}
    (σ : α → L.Term α) (x : α) : α :=
  if h : ∃ y, σ x = FirstOrder.Language.Term.var y then h.choose else x

/-- When `σ x` is a variable, it is the `varImage` variable. -/
private theorem varImage_spec {L : FirstOrder.Language} {α : Type*}
    (σ : α → L.Term α) (x : α) (h : ∃ y, σ x = FirstOrder.Language.Term.var y) :
    σ x = FirstOrder.Language.Term.var (varImage σ x) := by
  simp only [varImage, dite_eq_left h]
  exact h.choose_spec

/-- The `varImage` of `x` is the variable `σ x` is equal to. -/
private theorem varImage_eq {L : FirstOrder.Language} {α : Type*}
    (σ : α → L.Term α) {x y : α}
    (h : σ x = FirstOrder.Language.Term.var y) : varImage σ x = y := by
  have hex : ∃ y, σ x = FirstOrder.Language.Term.var y := ⟨y, h⟩
  simp only [varImage, dite_eq_left hex]
  have hc := hex.choose_spec
  have hy : y = hex.choose := by
    have h2 := h.symm.trans hc
    simpa using h2
  exact hy.symm

/-- Substituting variables for the occurring variables, each for itself, fixes
the term. -/
private theorem subst_eq_self_of_mem {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {t : L.Term α} {f : α → L.Term α}
    (h : ∀ x ∈ t.varFinset, f x = FirstOrder.Language.Term.var x) :
    t.subst f = t := by
  induction t with
  | var x =>
      simp only [FirstOrder.Language.Term.subst]
      exact h x (by simp)
  | func g ts ih =>
      simp only [FirstOrder.Language.Term.subst]
      refine congrArg _ (funext fun i => ih i fun x hx => h x ?_)
      simp only [FirstOrder.Language.Term.varFinset]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

open scoped Classical in
/-- At equal node count, strictness forces the encompassed term to gain a
distinct variable: if `s` is the `σ`-instance of `t` with single-node images
and `t` does not encompass `s`, then `s` has fewer distinct variables than `t`.
Otherwise the variable images would be injective on the variables of `t` with
no constant image, and the inverse substitution would exhibit `t` as an
instance of `s`. -/
private theorem card_varFinset_lt_of_not_encompasses {L : FirstOrder.Language}
    {α : Type*} [DecidableEq α] {s t : L.Term α} {σ : α → L.Term α}
    (hroot : t.subst σ = s)
    (hsingle : ∀ x ∈ t.varFinset, termSize (σ x) = 1)
    (hnot : ¬ Encompasses t s) :
    s.varFinset.card < t.varFinset.card := by
  by_contra hcon
  have hle : t.varFinset.card ≤ s.varFinset.card := not_lt.mp hcon
  set W : Finset α :=
    t.varFinset.filter (fun x => ∃ y, σ x = FirstOrder.Language.Term.var y) with hWdef
  have hSeq : s.varFinset = W.image (varImage σ) := by
    ext y
    simp only [hWdef, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hy
      have hy2 : y ∈ (t.subst σ).varFinset := by rw [hroot]; exact hy
      rw [varFinset_subst] at hy2
      simp only [Finset.mem_biUnion] at hy2
      obtain ⟨x, hxt, hyx⟩ := hy2
      have hvar : σ x = FirstOrder.Language.Term.var y :=
        size_eq_one_eq_var (hsingle x hxt) hyx
      refine ⟨x, ⟨hxt, ⟨y, hvar⟩⟩, ?_⟩
      exact varImage_eq σ hvar
    · rintro ⟨x, ⟨hxt, hex⟩, rfl⟩
      have hvar : σ x = FirstOrder.Language.Term.var (varImage σ x) :=
        varImage_spec σ x hex
      have hmem : varImage σ x ∈ (σ x).varFinset := by
        rw [hvar]
        exact Finset.mem_singleton_self _
      have hsub : (σ x).varFinset ⊆ (t.subst σ).varFinset := by
        rw [varFinset_subst]
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨x, hxt, hz⟩
      have hmem2 := hsub hmem
      rw [hroot] at hmem2
      exact hmem2
  have hcard_le : s.varFinset.card ≤ t.varFinset.card := by
    rw [hSeq]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hcard_eq : s.varFinset.card = t.varFinset.card := le_antisymm hcard_le hle
  have hWT : W = t.varFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [← hcard_eq, hSeq]
    exact Finset.card_image_le
  have hvar : ∀ x ∈ t.varFinset, ∃ y, σ x = FirstOrder.Language.Term.var y := by
    intro x hx
    have hxW : x ∈ W := by rw [hWT]; exact hx
    rw [hWdef] at hxW
    exact (Finset.mem_filter.mp hxW).2
  have hinj : Set.InjOn (varImage σ) ↑W := by
    apply Finset.injOn_of_card_image_eq
    rw [← hSeq, hcard_eq, hWT]
  obtain ⟨τ, hτ⟩ :
      ∃ τ : α → L.Term α,
        ∀ x ∈ t.varFinset,
          (σ x).subst τ = FirstOrder.Language.Term.var x := by
    refine ⟨fun y =>
      if h : ∃ x, x ∈ t.varFinset ∧ σ x = FirstOrder.Language.Term.var y then
        FirstOrder.Language.Term.var h.choose
      else FirstOrder.Language.Term.var y, ?_⟩
    intro x hx
    have hσx : σ x = FirstOrder.Language.Term.var (varImage σ x) :=
      varImage_spec σ x (hvar x hx)
    have hex : ∃ x_1,
        x_1 ∈ t.varFinset ∧
          σ x_1 = FirstOrder.Language.Term.var (varImage σ x) := ⟨x, hx, hσx⟩
    simp only [hσx, FirstOrder.Language.Term.subst, dite_eq_left hex]
    have hch := hex.choose_spec
    obtain ⟨hchT, hchσ⟩ := hch
    have himg : varImage σ hex.choose = varImage σ x := varImage_eq σ hchσ
    have hinjT : Set.InjOn (varImage σ) ↑t.varFinset := by
      rw [← hWT]
      exact hinj
    have heq : hex.choose = x :=
      hinjT (Finset.mem_coe.mpr hchT) (Finset.mem_coe.mpr hx) himg
    rw [heq]
  apply hnot
  refine ⟨τ, ?_⟩
  have hst : s.subst τ = t := by
    rw [← hroot, subst_subst]
    exact subst_eq_self_of_mem (fun x hx => hτ x hx)
  rw [hst]
  exact isSubterm_refl t

/-- A strict encompassment step either drops the node count or, at equal node
count, strictly gains a distinct variable. -/
private theorem strict_step_size_or_card {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] {s t : L.Term α} (h : StrictEncompasses s t) :
    termSize t < termSize s ∨
      (termSize t = termSize s ∧ s.varFinset.card < t.varFinset.card) := by
  obtain ⟨⟨σ, hσ⟩, hnot⟩ := h
  have hle : termSize t ≤ termSize s := termSize_le_of_encompasses ⟨σ, hσ⟩
  by_cases hlt : termSize t < termSize s
  · exact Or.inl hlt
  · have hge : termSize s ≤ termSize t := not_lt.mp hlt
    have heq : termSize t = termSize s := le_antisymm hle hge
    have hsub_size : termSize (t.subst σ) = termSize s := by
      have h1 : termSize t ≤ termSize (t.subst σ) := termSize_subst_ge t σ
      have h2 : termSize (t.subst σ) ≤ termSize s := termSize_subterm_le hσ
      omega
    have hroot : t.subst σ = s := isSubterm_eq_of_size_eq hσ hsub_size
    have hsingle : ∀ x ∈ t.varFinset, termSize (σ x) = 1 := by
      intro x hx
      have h3 : termSize (t.subst σ) = termSize t := by omega
      exact termSize_subst_eq_of_mem h3 hx
    have hcard : s.varFinset.card < t.varFinset.card :=
      card_varFinset_lt_of_not_encompasses hroot hsingle hnot
    exact Or.inr ⟨heq, hcard⟩

/-- Lexicographic measure for strict encompassment: node count paired with node
count minus distinct-variable count. -/
private def encompassMeasure {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    (s : L.Term α) : Lex (ℕ × ℕ) :=
  toLex (termSize s, termSize s - s.varFinset.card)

/-- Strict encompassment of finite ranked terms with variables is transitive, irreflexive,
and has no infinite chain `s₀ ▷ s₁ ▷ ⋯`. `FirstOrder.Language.Term` consists of finite trees
whose function symbols have finite arities. The relation is swapped in `WellFounded` because
Lean excludes chains with the later term as the first argument.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §4.6, p. 124,
definition and Lemma 4.32; positions and substitutions: §3.1, pp. 47–48.
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf -/
public theorem strictEncompasses_transitive_irreflexive_wellFounded
    (L : FirstOrder.Language) (α : Type*) :
    (∀ s t u : L.Term α,
      StrictEncompasses s t → StrictEncompasses t u → StrictEncompasses s u) ∧
      (∀ s : L.Term α, ¬ StrictEncompasses s s) ∧
      WellFounded (Function.swap (@StrictEncompasses L α)) := by
  refine ⟨?htrans, ?hirr, ?hwf⟩
  · intro s t u hst htu
    simp only [StrictEncompasses] at hst htu ⊢
    obtain ⟨hst1, _hst2⟩ := hst
    obtain ⟨htu1, htu2⟩ := htu
    refine ⟨encompasses_trans hst1 htu1, ?_⟩
    intro huts
    exact htu2 (encompasses_trans huts hst1)
  · intro s hs
    simp only [StrictEncompasses] at hs
    exact hs.2 hs.1
  · let : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    refine Subrelation.wf (r := InvImage (· < ·) encompassMeasure) ?_ ?_
    · intro a b hab
      have hab' : StrictEncompasses b a := hab
      rcases strict_step_size_or_card hab' with hlt | ⟨heq, hcard⟩
      · simp only [InvImage, encompassMeasure, Prod.Lex.toLex_lt_toLex]
        exact Or.inl hlt
      · simp only [InvImage, encompassMeasure, Prod.Lex.toLex_lt_toLex]
        refine Or.inr ⟨heq, ?_⟩
        have ha := card_varFinset_le_termSize a
        have hb := card_varFinset_le_termSize b
        omega
    · exact InvImage.wf encompassMeasure (inferInstance : WellFoundedLT (Lex (ℕ × ℕ)))

end MathlibExt.Logic.StrictEncompassmentWanted
