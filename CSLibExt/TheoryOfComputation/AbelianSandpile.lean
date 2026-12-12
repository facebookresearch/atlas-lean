/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.List.Perm.Subperm

/-!
# Periodic-plus-finite abelian sandpiles on ℤ³

Configurations, finite and infinite toppling sequences, the abelian property,
and the three prediction problems for periodic-plus-finite sandpiles.

The abelian property is proved by the least-action argument: a legal sequence
topples each vertex at most as often as any complete one, since otherwise the
first excess toppling would happen at a vertex that the complete sequence leaves
unstable forever. A complete sequence is built by toppling unstable vertices in
a fair order that revisits every vertex infinitely often.
-/

@[expose] public section

namespace Cslib.AbelianSandpileWanted

open scoped BigOperators

/-- Vertices of the cubic lattice `ℤ³`. -/
abbrev SandpileVertex : Type := Fin 3 → ℤ

/-- Two vertices are adjacent when their coordinatewise absolute differences sum to one. -/
def SandpileAdj (v w : SandpileVertex) : Prop :=
  ∑ i, |v i - w i| = 1

instance (v w : SandpileVertex) : Decidable (SandpileAdj v w) :=
  inferInstanceAs (Decidable (∑ i, |v i - w i| = 1))

/-- An integer-valued chip configuration. -/
abbrev SandpileConfig : Type := SandpileVertex → ℤ

/-- A vertex is unstable if it has at least six chips. -/
def IsUnstable (S : SandpileConfig) (v : SandpileVertex) : Prop := 6 ≤ S v

/-- Toppling removes six chips from `v` and adds one chip to each neighbor. -/
def topple (S : SandpileConfig) (v : SandpileVertex) : SandpileConfig :=
  fun w => S w - (if w = v then 6 else 0) + (if SandpileAdj v w then 1 else 0)

/-- The configuration after a finite list of topplings, in order. -/
def applyTopplings : SandpileConfig → List SandpileVertex → SandpileConfig
  | S, [] => S
  | S, v :: vs => applyTopplings (topple S v) vs

/-- Each toppling in a finite sequence occurs at an unstable vertex. -/
def IsLegalTopplingSeq : SandpileConfig → List SandpileVertex → Prop
  | _, [] => True
  | S, v :: vs => IsUnstable S v ∧ IsLegalTopplingSeq (topple S v) vs

/-- Every unstable vertex is toppled at that step or later. The terminal step is
included, so a finite complete sequence ends in a stable configuration. -/
def IsCompleteTopplingSeq (S : SandpileConfig) (vs : List SandpileVertex) : Prop :=
  ∀ (k : ℕ) (_ : k ≤ vs.length) (w : SandpileVertex),
    IsUnstable (applyTopplings S (vs.take k)) w → w ∈ vs.drop k

/-- The process halts if some legal complete sequence is finite. -/
def SandpileHalts (S : SandpileConfig) : Prop :=
  ∃ vs : List SandpileVertex, IsLegalTopplingSeq S vs ∧ IsCompleteTopplingSeq S vs

/-- The number of occurrences of `v` in a finite toppling sequence. -/
def countTopplings (vs : List SandpileVertex) (v : SandpileVertex) : ℕ :=
  (vs.filter (· = v)).length

/-- A finite or infinite sequence of vertices to topple. -/
inductive TopplingSequence where
  | finite (vertices : List SandpileVertex)
  | infinite (vertices : ℕ → SandpileVertex)

/-- The first `k` topplings, or the whole sequence if its length is smaller. -/
def TopplingSequence.prefix : TopplingSequence → ℕ → List SandpileVertex
  | .finite vs, k => vs.take k
  | .infinite a, k => List.ofFn (fun i : Fin k => a i)

/-- The configuration immediately before toppling number `k`. -/
def TopplingSequence.configAfter (a : TopplingSequence) (S : SandpileConfig)
    (k : ℕ) : SandpileConfig :=
  applyTopplings S (a.prefix k)

/-- Every toppling, in a finite or infinite sequence, occurs at an unstable vertex. -/
def IsLegalSequence (S : SandpileConfig) : TopplingSequence → Prop
  | .finite vs => IsLegalTopplingSeq S vs
  | .infinite a => ∀ k, IsUnstable ((TopplingSequence.infinite a).configAfter S k) (a k)

/-- Every vertex unstable at a step, including the start, is toppled at that step or later. -/
def IsCompleteSequence (S : SandpileConfig) : TopplingSequence → Prop
  | .finite vs => IsCompleteTopplingSeq S vs
  | .infinite a => ∀ (k : ℕ) (w : SandpileVertex),
      IsUnstable ((TopplingSequence.infinite a).configAfter S k) w →
        ∃ j : ℕ, k ≤ j ∧ a j = w

/-- Occurrence counts in `ℕ∞`: finite counts agree with `countTopplings`, and
infinite sequences have the supremum of their finite-prefix counts. -/
noncomputable def topplingCount : TopplingSequence → SandpileVertex → ℕ∞
  | .finite vs, v => countTopplings vs v
  | .infinite a, v => ⨆ k : ℕ, (countTopplings ((TopplingSequence.infinite a).prefix k) v : ℕ∞)

/-- The infimum of occurrence counts over legal complete toppling sequences. -/
noncomputable def sandpileOdometer (S : SandpileConfig) (v : SandpileVertex) : ℕ∞ :=
  ⨅ (a : TopplingSequence) (_ : IsLegalSequence S a) (_ : IsCompleteSequence S a),
    topplingCount a v

/-! ### Proof of the abelian property -/

section AbelianProperty

private theorem countTopplings_append (l₁ l₂ : List SandpileVertex) (v : SandpileVertex) :
    countTopplings (l₁ ++ l₂) v = countTopplings l₁ v + countTopplings l₂ v := by
  simp [countTopplings, List.filter_append]

private theorem countTopplings_singleton (u v : SandpileVertex) :
    countTopplings [u] v = if u = v then 1 else 0 := by
  by_cases h : u = v <;> simp [countTopplings, h]

private theorem countTopplings_eq_count (l : List SandpileVertex) (v : SandpileVertex) :
    countTopplings l v = l.count v := by
  unfold countTopplings
  rw [List.count_eq_length_filter]
  congr 1

private theorem applyTopplings_append (S : SandpileConfig) (l₁ l₂ : List SandpileVertex) :
    applyTopplings S (l₁ ++ l₂) = applyTopplings (applyTopplings S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons v vs ih => exact ih (topple S v)

/-- The number of topplings in `l` at neighbours of `w`. -/
private def adjCount (l : List SandpileVertex) (w : SandpileVertex) : ℕ :=
  (l.filter (fun u => SandpileAdj u w)).length

private theorem applyTopplings_apply (S : SandpileConfig) (l : List SandpileVertex)
    (w : SandpileVertex) :
    applyTopplings S l w = S w - 6 * (countTopplings l w : ℤ) + (adjCount l w : ℤ) := by
  induction l generalizing S with
  | nil => simp [applyTopplings, countTopplings, adjCount]
  | cons v vs ih =>
    rw [show applyTopplings S (v :: vs) = applyTopplings (topple S v) vs from rfl, ih]
    have h1 : countTopplings (v :: vs) w = countTopplings [v] w + countTopplings vs w :=
      countTopplings_append [v] vs w
    have h2 : adjCount (v :: vs) w = (if SandpileAdj v w then 1 else 0) + adjCount vs w := by
      by_cases h : SandpileAdj v w <;> simp [adjCount, h, Nat.add_comm]
    rw [h1, h2, countTopplings_singleton]
    rcases eq_or_ne v w with rfl | hv
    · simp only [topple, ↓reduceIte]
      split_ifs <;> push_cast <;> omega
    · simp only [topple, hv, hv.symm, ite_false]
      split_ifs <;> push_cast <;> omega

private theorem adjCount_le_of_count_le {l₁ l₂ : List SandpileVertex}
    (h : ∀ u, countTopplings l₁ u ≤ countTopplings l₂ u) (w : SandpileVertex) :
    adjCount l₁ w ≤ adjCount l₂ w := by
  have hs : l₁.Subperm l₂ := List.subperm_ext_iff.2 fun x _ => by
    rw [← countTopplings_eq_count, ← countTopplings_eq_count]
    exact h x
  exact (hs.filter _).length_le

private theorem isUnstable_topple {S : SandpileConfig} {v w : SandpileVertex}
    (h : IsUnstable S w) (hne : v ≠ w) : IsUnstable (topple S v) w := by
  have hw : w ≠ v := fun h => hne h.symm
  unfold IsUnstable at *
  simp only [topple, hw, ite_false]
  split_ifs <;> omega

private theorem isUnstable_applyTopplings {S : SandpileConfig} {w : SandpileVertex}
    (h : IsUnstable S w) {l : List SandpileVertex} (hl : w ∉ l) :
    IsUnstable (applyTopplings S l) w := by
  induction l generalizing S with
  | nil => exact h
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at hl
    exact ih (isUnstable_topple h (Ne.symm hl.1)) hl.2

/-- A finite toppling sequence whose final configuration is stable is complete. -/
private theorem isCompleteTopplingSeq_of_stable {S : SandpileConfig}
    {l : List SandpileVertex} (h : ∀ w, ¬ IsUnstable (applyTopplings S l) w) :
    IsCompleteTopplingSeq S l := by
  intro k _ w hw
  by_contra hnot
  apply h w
  have := isUnstable_applyTopplings hw hnot
  rwa [← applyTopplings_append, List.take_append_drop] at this

private theorem isLegalTopplingSeq_append_singleton (S : SandpileConfig)
    (l : List SandpileVertex) (v : SandpileVertex) :
    IsLegalTopplingSeq S (l ++ [v]) ↔
      IsLegalTopplingSeq S l ∧ IsUnstable (applyTopplings S l) v := by
  induction l generalizing S with
  | nil => simp [IsLegalTopplingSeq, applyTopplings]
  | cons u us ih =>
    simp only [List.cons_append, IsLegalTopplingSeq, ih]
    exact and_assoc.symm.trans (Iff.rfl)

namespace TopplingSequence

/-- Toppling number `k` of the sequence, if the sequence has one. -/
private def get? : TopplingSequence → ℕ → Option SandpileVertex
  | .finite vs, k => vs[k]?
  | .infinite a, k => some (a k)

private theorem prefix_zero (a : TopplingSequence) : a.prefix 0 = [] := by
  cases a <;> simp [TopplingSequence.prefix]

private theorem prefix_succ (a : TopplingSequence) (k : ℕ) :
    a.prefix (k + 1) = a.prefix k ++ (a.get? k).toList := by
  cases a with
  | finite vs => simp [TopplingSequence.prefix, get?, List.take_add_one]
  | infinite f =>
    simp only [TopplingSequence.prefix, get?, Option.toList_some]
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl

private theorem configAfter_succ_of_get {a : TopplingSequence} {k : ℕ} {v : SandpileVertex}
    (h : a.get? k = some v) (S : SandpileConfig) :
    a.configAfter S (k + 1) = topple (a.configAfter S k) v := by
  simp only [configAfter, prefix_succ, h, Option.toList_some, applyTopplings_append]
  rfl

private theorem count_prefix_mono (a : TopplingSequence) (v : SandpileVertex) {j k : ℕ}
    (h : j ≤ k) : countTopplings (a.prefix j) v ≤ countTopplings (a.prefix k) v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [prefix_succ, countTopplings_append]; omega

private theorem topplingCount_eq_iSup (a : TopplingSequence) (v : SandpileVertex) :
    topplingCount a v = ⨆ k, (countTopplings (a.prefix k) v : ℕ∞) := by
  cases a with
  | infinite f => rfl
  | finite vs =>
    apply le_antisymm
    · refine le_iSup_of_le vs.length ?_
      simp [topplingCount, TopplingSequence.prefix]
    · refine iSup_le fun k => ?_
      simp only [topplingCount, TopplingSequence.prefix]
      have : countTopplings (vs.take k) v ≤ countTopplings vs v := by
        conv_rhs => rw [← List.take_append_drop k vs]
        rw [countTopplings_append]
        omega
      exact_mod_cast this

end TopplingSequence

open TopplingSequence

private theorem IsLegalSequence.unstable {S : SandpileConfig} {a : TopplingSequence}
    (h : IsLegalSequence S a) {k : ℕ} {v : SandpileVertex} (hk : a.get? k = some v) :
    IsUnstable (a.configAfter S k) v := by
  cases a with
  | infinite f =>
    simp only [get?, Option.some.injEq] at hk
    subst hk
    exact h k
  | finite vs =>
    simp only [IsLegalSequence] at h
    simp only [configAfter, TopplingSequence.prefix, get?] at hk ⊢
    induction vs generalizing S k with
    | nil => simp at hk
    | cons w ws ih =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact h.1
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        exact ih h.2 hk

private theorem IsCompleteSequence.exists_get {S : SandpileConfig} {a : TopplingSequence}
    (h : IsCompleteSequence S a) {k : ℕ} {w : SandpileVertex}
    (hw : IsUnstable (a.configAfter S k) w) : ∃ j, k ≤ j ∧ a.get? j = some w := by
  cases a with
  | infinite f =>
    obtain ⟨j, hj, rfl⟩ := h k w hw
    exact ⟨j, hj, rfl⟩
  | finite vs =>
    simp only [IsCompleteSequence] at h
    simp only [configAfter, TopplingSequence.prefix] at hw
    by_cases hk : k ≤ vs.length
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (h k hk w hw)
      refine ⟨k + i, Nat.le_add_right _ _, ?_⟩
      simpa [get?, List.getElem?_drop] using hi
    · have hlen : vs.length ≤ k := by omega
      rw [List.take_of_length_le hlen] at hw
      have hmem := h vs.length le_rfl w (by rwa [List.take_length])
      simp at hmem

private theorem exists_count_ge {f : ℕ → ℕ} {m : ℕ} (h : (m : ℕ∞) ≤ ⨆ k, (f k : ℕ∞)) :
    ∃ k, m ≤ f k := by
  by_contra hne
  push Not at hne
  rcases m with _ | m
  · exact absurd (hne 0) (Nat.not_lt_zero _)
  · have hsup : (⨆ k, (f k : ℕ∞)) ≤ (m : ℕ∞) :=
      iSup_le fun k => by exact_mod_cast Nat.lt_succ_iff.mp (hne k)
    have := h.trans hsup
    norm_cast at this
    omega

/-- Least action: a legal sequence topples each vertex at most as often as a complete one. -/
private theorem count_prefix_le_topplingCount {S : SandpileConfig} {a b : TopplingSequence}
    (ha : IsLegalSequence S a) (hb : IsCompleteSequence S b) :
    ∀ k v, (countTopplings (a.prefix k) v : ℕ∞) ≤ topplingCount b v := by
  intro k
  induction k with
  | zero => intro v; simp [prefix_zero, countTopplings]
  | succ k ih =>
    intro v
    rw [prefix_succ, countTopplings_append]
    rcases hk : a.get? k with _ | u
    · simpa [countTopplings] using ih v
    · simp only [Option.toList_some, countTopplings_singleton]
      by_cases hvu : u = v
      · subst hvu
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        set m := countTopplings (a.prefix k) u with hm_def
        by_contra hlt
        have hT : topplingCount b u = m := by
          have hle := ih u
          generalize topplingCount b u = T at hle hlt ⊢
          induction T using ENat.recTopCoe with
          | top => exact absurd le_top hlt
          | coe t =>
            norm_cast at hle hlt ⊢
            omega
        have hbound : ∀ j, countTopplings (b.prefix j) u ≤ m := by
          intro j
          have : (countTopplings (b.prefix j) u : ℕ∞) ≤ topplingCount b u := by
            rw [topplingCount_eq_iSup]
            exact le_iSup (fun j => (countTopplings (b.prefix j) u : ℕ∞)) j
          rw [hT] at this
          exact_mod_cast this
        obtain ⟨j₀, hj₀⟩ : ∃ j, m ≤ countTopplings (b.prefix j) u :=
          exists_count_ge (by rw [← topplingCount_eq_iSup, hT])
        have hw : ∀ w, ∃ j, countTopplings (a.prefix k) w ≤ countTopplings (b.prefix j) w :=
          fun w => exists_count_ge (by rw [← topplingCount_eq_iSup]; exact ih w)
        choose g hg using hw
        set J := max j₀ ((a.prefix k).toFinset.sup g) with hJ
        have hdom : ∀ w, countTopplings (a.prefix k) w ≤ countTopplings (b.prefix J) w := by
          intro w
          by_cases hmem : w ∈ a.prefix k
          · exact (hg w).trans (count_prefix_mono b w
              ((Finset.le_sup (List.mem_toFinset.2 hmem)).trans (le_max_right _ _)))
          · rw [countTopplings_eq_count, List.count_eq_zero_of_not_mem hmem]
            exact Nat.zero_le _
        have hcb : countTopplings (b.prefix J) u = m :=
          le_antisymm (hbound J) (hj₀.trans (count_prefix_mono b u (le_max_left _ _)))
        have hua := ha.unstable hk
        have hub : IsUnstable (b.configAfter S J) u := by
          unfold IsUnstable configAfter at *
          rw [applyTopplings_apply] at hua ⊢
          have hadj := adjCount_le_of_count_le hdom u
          rw [hcb]
          rw [← hm_def] at hua
          omega
        obtain ⟨j, hJj, hj⟩ := hb.exists_get hub
        have h1 := hbound (j + 1)
        rw [prefix_succ, hj, Option.toList_some, countTopplings_append,
          countTopplings_singleton] at h1
        simp only [↓reduceIte] at h1
        have h2 := count_prefix_mono b u hJj
        omega
      · simpa only [hvu, ↓reduceIte, Nat.add_zero] using ih v

/-- Least action: every legal sequence topples each vertex at most as often as any
complete one. -/
private theorem topplingCount_le {S : SandpileConfig} {a b : TopplingSequence}
    (ha : IsLegalSequence S a) (hb : IsCompleteSequence S b) (v : SandpileVertex) :
    topplingCount a v ≤ topplingCount b v := by
  rw [topplingCount_eq_iSup a]
  exact iSup_le fun k => count_prefix_le_topplingCount ha hb k v

/-- Legal complete toppling sequences exist: topple the vertices in a fair order. -/
private theorem exists_legal_complete (S : SandpileConfig) :
    ∃ a : TopplingSequence, IsLegalSequence S a ∧ IsCompleteSequence S a := by
  classical
  by_cases hhalt : SandpileHalts S
  · obtain ⟨vs, h1, h2⟩ := hhalt
    exact ⟨.finite vs, h1, h2⟩
  obtain ⟨e, he⟩ := exists_surjective_nat SandpileVertex
  let choice : ℕ → SandpileConfig → SandpileVertex := fun k C =>
    if IsUnstable C (e k.unpair.1) then e k.unpair.1
    else if h : ∃ w, IsUnstable C w then h.choose else e k.unpair.1
  have choice_spec : ∀ k C, (∃ w, IsUnstable C w) → IsUnstable C (choice k C) := by
    intro k C h
    simp only [choice]
    split_ifs with h1
    · exact h1
    · exact h.choose_spec
  have choice_target : ∀ k C, IsUnstable C (e k.unpair.1) → choice k C = e k.unpair.1 := by
    intro k C h
    simp [choice, h]
  let C : ℕ → SandpileConfig := fun k => Nat.rec S (fun k Ck => topple Ck (choice k Ck)) k
  have hCsucc : ∀ k, C (k + 1) = topple (C k) (choice k (C k)) := fun _ => rfl
  let f : ℕ → SandpileVertex := fun k => choice k (C k)
  have hC : ∀ k, (TopplingSequence.infinite f).configAfter S k = C k := by
    intro k
    induction k with
    | zero => simp [configAfter, prefix_zero, applyTopplings, C]
    | succ k ih =>
      rw [configAfter_succ_of_get (v := f k) rfl, ih]
  have hex : ∀ k, ∃ w, IsUnstable (C k) w := by
    by_contra hne
    push Not at hne
    have hP : ∃ k, ∀ w, ¬ IsUnstable (C k) w := hne
    apply hhalt
    let k₀ := Nat.find hP
    have hlegal : ∀ k ≤ k₀, IsLegalTopplingSeq S ((TopplingSequence.infinite f).prefix k) := by
      intro k
      induction k with
      | zero => intro _; simp [prefix_zero, IsLegalTopplingSeq]
      | succ k ih =>
        intro hk
        rw [prefix_succ]
        refine (isLegalTopplingSeq_append_singleton S _ (f k)).2 ⟨ih (by omega), ?_⟩
        have hk' : k < k₀ := by omega
        have hnot := Nat.find_min hP hk'
        push Not at hnot
        have := choice_spec k (C k) hnot
        change IsUnstable ((TopplingSequence.infinite f).configAfter S k) (f k)
        rw [hC]
        exact this
    refine ⟨(TopplingSequence.infinite f).prefix k₀, hlegal k₀ le_rfl, ?_⟩
    apply isCompleteTopplingSeq_of_stable
    have := Nat.find_spec hP
    change ∀ w, ¬ IsUnstable ((TopplingSequence.infinite f).configAfter S k₀) w
    rw [hC]
    exact this
  refine ⟨.infinite f, fun k => ?_, ?_⟩
  · rw [hC]
    exact choice_spec k (C k) (hex k)
  · intro k w hw
    rw [hC] at hw
    obtain ⟨n, rfl⟩ := he w
    by_contra hnot
    push Not at hnot
    have hpersist : ∀ j, k ≤ j → IsUnstable (C j) (e n) := by
      intro j hj
      induction hj with
      | refl => exact hw
      | step hkj ih =>
        rw [hCsucc]
        exact isUnstable_topple ih (hnot _ hkj)
    have hK : k ≤ Nat.pair n k := Nat.right_le_pair n k
    have hunpair : (Nat.pair n k).unpair.1 = n := by simp
    have := choice_target (Nat.pair n k) (C (Nat.pair n k))
      (by rw [hunpair]; exact hpersist _ hK)
    rw [hunpair] at this
    exact hnot _ hK this

end AbelianProperty

/-- Legal complete toppling sequences exist for every integer-valued configuration
on `ℤ³`, and every such sequence has the same occurrence counts, given by
`sandpileOdometer` (the abelian property).

Source: H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable
in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666,
2018, doi:10.1137/16M1091964; Section 1, Lemmas 1–2 in arXiv:1508.00161v2.
The existence of a legal complete toppling sequence and the equality of the toppling counts
for every such sequence with the odometer are proved here. -/
public theorem sandpile_abelian_property_wanted :
    ∀ S : SandpileConfig,
      (∃ a : TopplingSequence, IsLegalSequence S a ∧ IsCompleteSequence S a) ∧
      ∀ a : TopplingSequence, IsLegalSequence S a → IsCompleteSequence S a →
        topplingCount a = sandpileOdometer S := by
  intro S
  refine ⟨exists_legal_complete S, fun a ha hc => ?_⟩
  funext v
  apply le_antisymm
  · exact le_iInf fun b => le_iInf fun _ => le_iInf fun hb => topplingCount_le ha hb v
  · exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le _ hc))

/-- Finite p+f data: three positive periods, integer values on the finite torus,
and a finite list of nonnegative chip additions. -/
structure PeriodicPlusFiniteSandpile where
  nx : ℕ
  ny : ℕ
  nz : ℕ
  nx_pos : 1 ≤ nx
  ny_pos : 1 ≤ ny
  nz_pos : 1 ≤ nz
  base : ZMod nx → ZMod ny → ZMod nz → ℤ
  additions : List (SandpileVertex × ℕ)

/-- The periodic base lifted to `ℤ³`, plus the finite chip additions. -/
def PeriodicPlusFiniteSandpile.toConfig (P : PeriodicPlusFiniteSandpile) :
    SandpileConfig :=
  fun v =>
    P.base (v 0) (v 1) (v 2) +
      (P.additions.filterMap (fun a => if a.1 = v then some (a.2 : ℤ) else none)).sum

/-- Does the origin topple at least once in the p+f sandpile process? -/
def VertexPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  1 ≤ sandpileOdometer P.toConfig 0

/-- Are there infinitely many topplings in total: infinitely many vertices topple,
or some vertex topples infinitely often? -/
def GlobalHaltingPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  { v | 1 ≤ sandpileOdometer P.toConfig v }.Infinite ∨
    ∃ v, sandpileOdometer P.toConfig v = ⊤

/-- Does the origin topple infinitely often in the p+f sandpile process? -/
def LocalHaltingPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  sandpileOdometer P.toConfig 0 = ⊤

end Cslib.AbelianSandpileWanted
