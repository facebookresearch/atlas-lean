/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.SpaceInclusions
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.DeriveFintype

/-!
# Bounded-error probabilistic polynomial time is contained in exponential time

We prove $\mathsf{BPP} \subseteq \mathsf{EXP}$ (`Cslib.Complexity.Classes.bpp_subset_exp`) by
constructing a deterministic multi-tape Turing machine that decides any $L \in \mathsf{BPP}$ in
polynomial space, and then applying `pspace_subset_exp` ($\mathsf{PSPACE} \subseteq \mathsf{EXP}$).

Given $L \in \mathsf{BPP}$ with coin-length polynomial $p$ and polynomial-time verifier
$R : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}$ realized by a `Turing.TM2ComputableInPolyTime`
machine $M$:
1. Every symbol that can ever appear on any stack of $M$ belongs to a finite reachable set,
   allowing each stack to be represented by one-hot parallel Boolean work tapes.
2. On input $x$ of length $n$, the simulator computes $m = p(n)$ in unary via nested loops over
   $n$, initializes an $m$-bit coin tape $r = 0^m$ and an $(m + 1)$-bit binary counter $c = 0$,
   enumerates all $2^m$ strings $r \in \{0,1\}^m$, loads $\mathrm{delimit}(x) \mathbin{\Vert} r$
   onto $M$'s input stack, simulates $M$ step-by-step, cleans up $M$'s single-symbol output stack,
   and increments $c$ whenever $R(x, r) = \mathrm{true}$.
3. Since $3c \ge 2 \cdot 2^m$ when $L(x) = \mathrm{true}$ and $3c \le 2^m$ when
   $L(x) = \mathrm{false}$, we have $L(x) = \mathrm{true} \iff c \ge 2^{m - 1}$ for every
   $m \in \mathbb{N}$, which the simulator reads directly from the top two bits of $c$.
4. Reusing the simulation workspace across all $2^m$ iterations keeps every work-tape head inside
   a polynomial window in $n$, placing $\mathrm{langOf}\, L \in \mathsf{PSPACE} \subseteq
   \mathsf{EXP}$.
-/

namespace Cslib.Complexity.Classes

open _root_.Turing MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

noncomputable section

/-! ### Part 1: Finite sub-statements and reachable stack symbols of a `FinTM2` -/

private abbrev PairEnc : List Bool × List Bool → List Bool :=
  (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode

private abbrev BoolEnc : Bool → List Bool :=
  (BitstringEncoding.toEncoding (α := Bool)).encode

private lemma bitEncode_list_bool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma length_bitEncode_list_bool (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_bool_cons, ih]; omega

private lemma pairEnc_eq (w r : List Bool) :
    PairEnc (w, r) = delimit (bitEncode w) ++ bitEncode r := rfl

private lemma length_pairEnc (w r : List Bool) :
    (PairEnc (w, r)).length = 6 * w.length + 1 + 3 * r.length := by
  rw [pairEnc_eq, List.length_append, length_delimit, length_bitEncode_list_bool,
    length_bitEncode_list_bool]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private abbrev VerifierTM (R : List Bool × List Bool → Bool) :=
  Turing.TM2ComputableInPolyTime PairEnc BoolEnc R

section TM2Reach

variable {R : List Bool × List Bool → Bool}

open Classical in
private def subStmts (M : VerifierTM R) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Finset (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
  | .push k f q' => insert (.push k f q') (subStmts M q')
  | .peek k f q' => insert (.peek k f q') (subStmts M q')
  | .pop k f q' => insert (.pop k f q') (subStmts M q')
  | .load a q' => insert (.load a q') (subStmts M q')
  | .branch f q₁ q₂ => insert (.branch f q₁ q₂) (subStmts M q₁ ∪ subStmts M q₂)
  | .goto f => {.goto f}
  | .halt => {.halt}

private lemma self_mem_subStmts (M : VerifierTM R) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    q ∈ subStmts M q := by
  cases q <;> simp [subStmts]

private lemma subStmts_subset_of_mem (M : VerifierTM R)
    {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (h : q₁ ∈ subStmts M q₂) : subStmts M q₁ ⊆ subStmts M q₂ := by
  classical
  induction q₂ with
  | push k f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | peek k f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | pop k f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | load a q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | branch f q₁' q₂' ih₁ ih₂ =>
    simp only [subStmts, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | goto f =>
    simp only [subStmts, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | halt =>
    simp only [subStmts, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl

open Classical in
private def allStmts (M : VerifierTM R) : Finset (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :=
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  Finset.univ.biUnion fun l => subStmts M (M.tm.m l)

private abbrev SubStmt (M : VerifierTM R) := {q // q ∈ allStmts M}

private lemma main_mem_allStmts (M : VerifierTM R) (l : M.tm.Λ) : M.tm.m l ∈ allStmts M := by
  classical
  let : Fintype M.tm.Λ := M.tm.ΛFin
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, self_mem_subStmts M _⟩

private lemma child_mem_allStmts (M : VerifierTM R)
    {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq₂ : q₂ ∈ allStmts M) (h : q₁ ∈ subStmts M q₂) : q₁ ∈ allStmts M := by
  classical
  let : Fintype M.tm.Λ := M.tm.ΛFin
  rcases Finset.mem_biUnion.1 hq₂ with ⟨l, hl, hmem⟩
  exact Finset.mem_biUnion.2 ⟨l, hl, subStmts_subset_of_mem M hmem h⟩

open Classical in
private def stmtPushSyms (M : VerifierTM R) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → ∀ k : M.tm.K, Finset (M.tm.Γ k)
  | .push k' f q', k =>
    letI : Fintype M.tm.σ := M.tm.σFin
    (if h : k' = k then Finset.univ.image fun v => h ▸ f v else ∅) ∪ stmtPushSyms M q' k
  | .peek _ _ q', k => stmtPushSyms M q' k
  | .pop _ _ q', k => stmtPushSyms M q' k
  | .load _ q', k => stmtPushSyms M q' k
  | .branch _ q₁ q₂, k => stmtPushSyms M q₁ k ∪ stmtPushSyms M q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

private lemma stmtPushSyms_mono (M : VerifierTM R)
    {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (h : q₁ ∈ subStmts M q₂) (k : M.tm.K) :
    stmtPushSyms M q₁ k ⊆ stmtPushSyms M q₂ k := by
  classical
  induction q₂ with
  | push k' f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans Finset.subset_union_right
  | peek k' f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | pop k' f q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | load a q ih =>
    simp only [subStmts, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | branch f q₁' q₂' ih₁ ih₂ =>
    simp only [subStmts, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | goto f =>
    simp only [subStmts, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | halt =>
    simp only [subStmts, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl

open Classical in
private def reachSyms (M : VerifierTM R) (k : M.tm.K) : Finset (M.tm.Γ k) :=
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  letI : Fintype (M.tm.Γ M.tm.k₁) := Fintype.ofEquiv Bool M.outputAlphabet.symm
  (Finset.univ.biUnion fun l => stmtPushSyms M (M.tm.m l) k) ∪
    (if h : M.tm.k₀ = k then Finset.univ.image fun g => h ▸ g else ∅) ∪
    (if h : M.tm.k₁ = k then Finset.univ.image fun g => h ▸ g else ∅)

private abbrev ReachSym (M : VerifierTM R) (k : M.tm.K) := {a : M.tm.Γ k // a ∈ reachSyms M k}

private lemma mem_reachSyms_k₀ (M : VerifierTM R) (g : M.tm.Γ M.tm.k₀) :
    g ∈ reachSyms M M.tm.k₀ := by
  classical
  let : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  simp only [reachSyms, Finset.mem_union, dite_true, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨g, rfl⟩)

private lemma mem_reachSyms_k₁ (M : VerifierTM R) (g : M.tm.Γ M.tm.k₁) :
    g ∈ reachSyms M M.tm.k₁ := by
  classical
  let : Fintype (M.tm.Γ M.tm.k₁) := Fintype.ofEquiv Bool M.outputAlphabet.symm
  simp only [reachSyms, Finset.mem_union, dite_true, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨g, rfl⟩

private lemma mem_reachSyms_push (M : VerifierTM R) {k : M.tm.K} {f : M.tm.σ → M.tm.Γ k}
    {q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.push k f q' ∈ allStmts M) (v : M.tm.σ) :
    f v ∈ reachSyms M k := by
  classical
  let : Fintype M.tm.Λ := M.tm.ΛFin
  let : Fintype M.tm.σ := M.tm.σFin
  rcases Finset.mem_biUnion.1 hq with ⟨l, hl, hmem⟩
  have hsub := stmtPushSyms_mono M hmem k
  have hfv : f v ∈ stmtPushSyms M (.push k f q') k := by
    simp only [stmtPushSyms, dite_true, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl ⟨v, rfl⟩
  simp only [reachSyms, Finset.mem_union]
  exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨l, hl, hsub hfv⟩))

private def stmtPushBound (M : VerifierTM R) : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → ℕ
  | .push _ _ q' => 1 + stmtPushBound M q'
  | .peek _ _ q' => stmtPushBound M q'
  | .pop _ _ q' => stmtPushBound M q'
  | .load _ q' => stmtPushBound M q'
  | .branch _ q₁ q₂ => max (stmtPushBound M q₁) (stmtPushBound M q₂)
  | .goto _ => 0
  | .halt => 0

private def maxPush (M : VerifierTM R) : ℕ :=
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  Finset.univ.sup fun l => stmtPushBound M (M.tm.m l)

private def StkInReach (M : VerifierTM R) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) : Prop :=
  ∀ k a, a ∈ S k → a ∈ reachSyms M k

private lemma stepAux_push_bound_and_reach (M : VerifierTM R)
    {q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : q ∈ allStmts M) (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k))
    (hS : StkInReach M S) :
    let c' := TM2.stepAux q v S
    StkInReach M c'.stk ∧ ∀ k, (c'.stk k).length ≤ (S k).length + stmtPushBound M q := by
  induction q generalizing v S with
  | push k₀ f q ih =>
    have hq' : q ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hS' : StkInReach M (Function.update S k₀ (f v :: S k₀)) := by
      intro k a ha
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact mem_reachSyms_push M hq v
        · exact hS k a ha
      · simp only [Function.update_of_ne hk] at ha
        exact hS k a ha
    obtain ⟨hr, hl⟩ := ih hq' v _ hS'
    refine ⟨hr, fun k => ?_⟩
    have hlk := hl k
    by_cases hk : k = k₀
    · subst hk
      simp only [TM2.stepAux, Function.update_self, List.length_cons, stmtPushBound] at hlk ⊢
      omega
    · simp only [TM2.stepAux, Function.update_of_ne hk, stmtPushBound] at hlk ⊢
      omega
  | peek k₀ f q ih =>
    have hq' : q ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    exact ih hq' (f v (S k₀).head?) S hS
  | pop k₀ f q ih =>
    have hq' : q ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hS' : StkInReach M (Function.update S k₀ (S k₀).tail) := by
      intro k a ha
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.update_self] at ha
        exact hS k a (List.mem_of_mem_tail ha)
      · simp only [Function.update_of_ne hk] at ha
        exact hS k a ha
    obtain ⟨hr, hl⟩ := ih hq' (f v (S k₀).head?) _ hS'
    refine ⟨hr, fun k => ?_⟩
    have hlk := hl k
    by_cases hk : k = k₀
    · subst hk
      simp only [TM2.stepAux, Function.update_self, List.length_tail, stmtPushBound] at hlk ⊢
      omega
    · simp only [TM2.stepAux, Function.update_of_ne hk, stmtPushBound] at hlk ⊢
      omega
  | load a q ih =>
    have hq' : q ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    exact ih hq' (a v) S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hq₁ : q₁ ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hq₂ : q₂ ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    cases hf : f v
    · obtain ⟨hr, hl⟩ := ih₂ hq₂ v S hS
      simp only [TM2.stepAux, hf, Bool.cond_false]
      refine ⟨hr, fun k => (hl k).trans ?_⟩
      simp only [stmtPushBound]
      omega
    · obtain ⟨hr, hl⟩ := ih₁ hq₁ v S hS
      simp only [TM2.stepAux, hf, Bool.cond_true]
      refine ⟨hr, fun k => (hl k).trans ?_⟩
      simp only [stmtPushBound]
      omega
  | goto f =>
    exact ⟨hS, fun k => le_rfl⟩
  | halt =>
    exact ⟨hS, fun k => le_rfl⟩

end TM2Reach

/-! ### Part 2: Binary counters and counting lemma for `BPP` -/

private def leVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * leVal bs

private def leInc : List Bool → List Bool
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: leInc bs

private lemma leVal_replicate_false (k : ℕ) : leVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leVal, ih]

private lemma length_leInc (bs : List Bool) : (leInc bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [leInc, ih]

private lemma leVal_lt_two_pow (bs : List Bool) : leVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [leVal]
  | cons b bs ih =>
    cases b <;> simp [leVal, pow_succ] <;> omega

private lemma leVal_leInc {bs : List Bool} (hlt : leVal bs + 1 < 2 ^ bs.length) :
    leVal (leInc bs) = leVal bs + 1 := by
  induction bs with
  | nil => simp [leVal] at hlt
  | cons b bs ih =>
    cases b
    · simp [leInc, leVal]; omega
    · simp only [leVal, ↓reduceIte, List.length_cons, pow_succ] at hlt ⊢
      have hlt' : leVal bs + 1 < 2 ^ bs.length := by omega
      simp only [leInc, leVal, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih hlt']
      omega

private lemma leVal_ge_pow_sub_one {m : ℕ} {bs : List Bool} (hlen : bs.length = m + 1)
    (hle : leVal bs ≤ 2 ^ m) :
    (bs[m]'(by omega) = true ∨ (∃ hm : 0 < m, bs[m - 1]'(by omega) = true)) ↔
      2 ^ (m - 1) ≤ leVal bs := by
  have hsplit : ∀ (l : List Bool) (k : ℕ) (hk : l.length = k + 1),
      leVal l = leVal (l.take k) + (if l[k]'(by omega) then 2 ^ k else 0) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons b t ih =>
      intro k hk
      cases k with
      | zero =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hk)
        subst ht
        cases b <;> simp [leVal]
      | succ k =>
        simp only [List.length_cons, Nat.succ.injEq] at hk
        have hih := ih k hk
        simp only [leVal, List.take_succ_cons, List.getElem_cons_succ, pow_succ]
        rw [hih]
        cases b <;> cases t[k]'(by omega) <;> simp <;> ring
  cases m with
  | zero =>
    have h0 := hsplit bs 0 hlen
    simp only [List.take_zero, leVal, zero_add, pow_zero] at h0
    rw [h0]
    cases bs[0]'(by omega) <;> simp
  | succ m =>
    have h1 := hsplit bs (m + 1) hlen
    have htake_len : (bs.take (m + 1)).length = m + 1 := by simp [hlen]
    have h2 := hsplit (bs.take (m + 1)) m htake_len
    have hget : (bs.take (m + 1))[m]'(by omega) = bs[m]'(by omega) := List.getElem_take
    have hlt_low : leVal ((bs.take (m + 1)).take m) < 2 ^ m := by
      have hlen_low : ((bs.take (m + 1)).take m).length = m := by simp [hlen]
      simpa [hlen_low] using leVal_lt_two_pow ((bs.take (m + 1)).take m)
    rw [hget] at h2
    rw [h2] at h1
    simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, exists_true_left]
    rw [h1]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    cases bs[m + 1]'(by omega) <;> cases bs[m]'(by omega) <;> simp <;> omega

private def beVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + beVal bs

private def beInc (r : List Bool) : Option (List Bool) :=
  let rev := r.reverse
  if leVal rev + 1 < 2 ^ rev.length then some (leInc rev).reverse else none

private lemma beVal_eq_leVal_reverse (r : List Bool) : beVal r = leVal r.reverse := by
  induction r with
  | nil => rfl
  | cons b t ih =>
    simp only [beVal, List.reverse_cons]
    have happ : ∀ (l : List Bool) (x : Bool),
        leVal (l ++ [x]) = leVal l + if x then 2 ^ l.length else 0 := by
      intro l x
      induction l with
      | nil => cases x <;> simp [leVal]
      | cons a l' ihl =>
        simp only [List.cons_append, leVal, List.length_cons, pow_succ]
        rw [ihl]
        cases a <;> cases x <;> simp <;> ring
    rw [happ, List.length_reverse, ih]
    omega

private lemma beVal_inj {r₁ r₂ : List Bool} (hlen : r₁.length = r₂.length)
    (hval : beVal r₁ = beVal r₂) : r₁ = r₂ := by
  induction r₁ generalizing r₂ with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons b₁ t₁ ih =>
    cases r₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [beVal, hlen] at hval
      have h1 : beVal t₁ < 2 ^ t₂.length := by
        rw [beVal_eq_leVal_reverse, ← hlen]
        simpa [List.length_reverse] using leVal_lt_two_pow t₁.reverse
      have h2 : beVal t₂ < 2 ^ t₂.length := by
        rw [beVal_eq_leVal_reverse]
        simpa [List.length_reverse] using leVal_lt_two_pow t₂.reverse
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> first | rfl | (simp at hval; omega)
      subst hb
      have ht : beVal t₁ = beVal t₂ := by
        cases b₁ <;> simp at hval <;> omega
      exact congrArg (b₁ :: ·) (ih hlen ht)

private def beOfNat : (m : ℕ) → ℕ → List Bool
  | 0, _ => []
  | m + 1, k => decide (2 ^ m ≤ k) :: beOfNat m (k % 2 ^ m)

private lemma length_beOfNat (m k : ℕ) : (beOfNat m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [beOfNat, ih]

private lemma beVal_beOfNat (m k : ℕ) (hk : k < 2 ^ m) : beVal (beOfNat m k) = k := by
  induction m generalizing k with
  | zero => simp [beOfNat, beVal]; omega
  | succ m ih =>
    simp only [beOfNat, beVal, length_beOfNat]
    have hrem : k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    rw [ih _ hrem]
    by_cases h : 2 ^ m ≤ k
    · have hlt : k < 2 ^ m + 2 ^ m := by simpa [pow_succ, mul_two] using hk
      have hmod : k % 2 ^ m = k - 2 ^ m := by
        have h1 : k = 2 ^ m + (k - 2 ^ m) := by omega
        conv_lhs => rw [h1, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      simp [h, hmod]
    · simp [h, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

private lemma beInc_beOfNat {m k : ℕ} (hk : k + 1 < 2 ^ m) :
    beInc (beOfNat m k) = some (beOfNat m (k + 1)) := by
  unfold beInc
  dsimp only
  have hrev_len : (beOfNat m k).reverse.length = m := by simp [length_beOfNat]
  have hval : leVal (beOfNat m k).reverse = k := by
    rw [← beVal_eq_leVal_reverse, beVal_beOfNat m k (by omega)]
  have hlt : leVal (beOfNat m k).reverse + 1 < 2 ^ (beOfNat m k).reverse.length := by
    rw [hrev_len, hval]; exact hk
  simp only [hlt, ↓reduceIte]
  congr 1
  apply beVal_inj
  · simp [length_leInc, length_beOfNat]
  · rw [beVal_eq_leVal_reverse, List.reverse_reverse, leVal_leInc hlt, hval,
      beVal_beOfNat m (k + 1) hk]

private lemma beInc_last (m : ℕ) : beInc (beOfNat m (2 ^ m - 1)) = none := by
  unfold beInc
  dsimp only
  have hrev_len : (beOfNat m (2 ^ m - 1)).reverse.length = m := by simp [length_beOfNat]
  have hval : leVal (beOfNat m (2 ^ m - 1)).reverse = 2 ^ m - 1 := by
    rw [← beVal_eq_leVal_reverse,
      beVal_beOfNat m (2 ^ m - 1) (Nat.sub_lt (Nat.two_pow_pos m) one_pos)]
  have hnot : ¬ (leVal (beOfNat m (2 ^ m - 1)).reverse + 1 <
      2 ^ (beOfNat m (2 ^ m - 1)).reverse.length) := by
    rw [hrev_len, hval]; have := Nat.two_pow_pos m; omega
  simp only [hnot, ↓reduceIte]

private lemma beOfNat_zero (m : ℕ) : beOfNat m 0 = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpos : ¬ (2 ^ m ≤ 0) := by have := Nat.two_pow_pos m; omega
    simp [beOfNat, List.replicate_succ, hpos, ih]

private lemma count_beOfNat_eq_ncard (P : List Bool → Bool) (m : ℕ) :
    (Finset.range (2 ^ m)).sum (fun k => if P (beOfNat m k) = true then 1 else 0) =
      Set.ncard {r : Fin m → Bool | P (List.ofFn r) = true} := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have hcard : ({r : Fin m → Bool | P (List.ofFn r) = true}).toFinset.card =
      ((Finset.univ : Finset (Fin m → Bool)).filter fun r => P (List.ofFn r) = true).card := by
    congr 1; ext r; simp
  rw [hcard, Finset.card_filter]
  refine Finset.sum_bij (fun k hk => fun i : Fin m => (beOfNat m k)[i.val]'(by
      rw [length_beOfNat]; exact i.isLt)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ hk₁ k₂ hk₂ heq
    have hl₁ : k₁ < 2 ^ m := Finset.mem_range.1 hk₁
    have hl₂ : k₂ < 2 ^ m := Finset.mem_range.1 hk₂
    have hlist : beOfNat m k₁ = beOfNat m k₂ := by
      refine List.ext_getElem (by simp [length_beOfNat]) fun i hi₁ hi₂ => ?_
      have hi : i < m := by simpa [length_beOfNat] using hi₁
      exact congrFun heq ⟨i, hi⟩
    have := congrArg beVal hlist
    rwa [beVal_beOfNat m k₁ hl₁, beVal_beOfNat m k₂ hl₂] at this
  · intro r _
    have hlt : beVal (List.ofFn r) < 2 ^ m := by
      rw [beVal_eq_leVal_reverse]
      simpa [List.length_reverse] using leVal_lt_two_pow (List.ofFn r).reverse
    refine ⟨beVal (List.ofFn r), Finset.mem_range.2 hlt, ?_⟩
    have hlist : beOfNat m (beVal (List.ofFn r)) = List.ofFn r :=
      beVal_inj (by simp [length_beOfNat]) (beVal_beOfNat m _ hlt)
    funext i
    simp [hlist]
  · intro k hk
    have hofFn : List.ofFn (fun i : Fin m => (beOfNat m k)[i.val]'(by
        rw [length_beOfNat]; exact i.isLt)) = beOfNat m k := by
      refine List.ext_getElem (by simp [length_beOfNat]) fun i hi₁ hi₂ => ?_
      simp
    rw [hofFn]

/-! ### Part 3: Multi-tape Turing machine simulator for a `BPP` verifier -/

section Simulator

variable (p : Polynomial ℕ) {R : List Bool × List Bool → Bool} (M : VerifierTM R)

private abbrev polyDeg : ℕ := p.natDegree

private def maxCoeff : ℕ :=
  (Finset.range (polyDeg p + 1)).sup fun i => p.coeff i

private lemma coeff_le_maxCoeff (i : Fin (polyDeg p + 1)) : p.coeff i.val ≤ maxCoeff p :=
  Finset.le_sup (f := fun j => p.coeff j) (Finset.mem_range.2 i.isLt)

private inductive SimTape where
  | loop (j : Fin (polyDeg p))
  | rTape
  | cntTape
  | stk (k : M.tm.K) (a : ReachSym M k)

private instance instFintypeSimTape : Fintype (SimTape p M) :=
  letI : Fintype M.tm.K := M.tm.kFin
  let e : SimTape p M ≃ Fin (polyDeg p) ⊕ Unit ⊕ Unit ⊕ (Σ k : M.tm.K, ReachSym M k) :=
    { toFun := fun t => match t with
        | SimTape.loop j => Sum.inl j
        | SimTape.rTape => Sum.inr (Sum.inl ())
        | SimTape.cntTape => Sum.inr (Sum.inr (Sum.inl ()))
        | SimTape.stk k a => Sum.inr (Sum.inr (Sum.inr ⟨k, a⟩))
      invFun := fun s => match s with
        | Sum.inl j => SimTape.loop j
        | Sum.inr (Sum.inl ()) => SimTape.rTape
        | Sum.inr (Sum.inr (Sum.inl ())) => SimTape.cntTape
        | Sum.inr (Sum.inr (Sum.inr ⟨k, a⟩)) => SimTape.stk k a
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun s => by
        rcases s with j | (_ | (_ | ⟨k, a⟩)) <;> rfl }
  Fintype.ofEquiv (Fin (polyDeg p) ⊕ Unit ⊕ Unit ⊕ (Σ k : M.tm.K, ReachSym M k)) e.symm

private abbrev ntapes : ℕ := Fintype.card (SimTape p M)

private def tapeIdx : SimTape p M ≃ Fin (ntapes p M) := Fintype.equivFin (SimTape p M)

private inductive Control where
  | measureLoop
  | measureWrite
  | measureRewind
  | polyTerm (i : Fin (polyDeg p + 2))
  | polyEnter (i : Fin (polyDeg p + 1)) (lvl : Fin (polyDeg p + 1))
  | polyCheck (i : Fin (polyDeg p + 1)) (lvl : Fin (polyDeg p))
  | polyRewind (i : Fin (polyDeg p + 1)) (lvl : Fin (polyDeg p))
  | polyWrite (i : Fin (polyDeg p + 1)) (rem : Fin (maxCoeff p + 1))
  | polyWrite2 (i : Fin (polyDeg p + 1)) (rem : Fin (maxCoeff p + 1))
  | initCntFirst
  | initCntFirstWrite
  | initCntLoop
  | initCntWrite
  | initCntRewind
  | rTapeToEnd
  | loadR
  | loadRStep (b : Bool) (i : Fin 3)
  | loadRRestore
  | loadDelimitFalse
  | loadX
  | loadXStep (b : Bool) (i : Fin 6)
  | restoreInput
  | sim (q : SubStmt M) (v : M.tm.σ)
  | simPush (k : M.tm.K) (a : ReachSym M k) (q : SubStmt M) (v : M.tm.σ)
  | incCnt
  | rewindCnt
  | incR
  | finishScan
  | finishCheck1
  | finishCheck2

private instance instFiniteControl : Finite (Control p M) := by
  classical
  have : Finite M.tm.K := @Finite.of_fintype M.tm.K M.tm.kFin
  have : Finite M.tm.σ := @Finite.of_fintype M.tm.σ M.tm.σFin
  let F :=
    Fin 20 ⊕
    Fin (polyDeg p + 2) ⊕
    (Fin (polyDeg p + 1) × Fin (polyDeg p + 1)) ⊕
    (Fin (polyDeg p + 1) × Fin (polyDeg p)) ⊕
    (Fin (polyDeg p + 1) × Fin (polyDeg p)) ⊕
    (Fin (polyDeg p + 1) × Fin (maxCoeff p + 1)) ⊕
    (Fin (polyDeg p + 1) × Fin (maxCoeff p + 1)) ⊕
    (Bool × Fin 3) ⊕ (Bool × Fin 6) ⊕
    (SubStmt M × M.tm.σ) ⊕
    ((Σ k : M.tm.K, ReachSym M k) × SubStmt M × M.tm.σ)
  let encode : Control p M → F := fun c => match c with
    | Control.measureLoop => Sum.inl 0
    | Control.measureWrite => Sum.inl 1
    | Control.measureRewind => Sum.inl 2
    | Control.initCntFirst => Sum.inl 3
    | Control.initCntFirstWrite => Sum.inl 4
    | Control.initCntLoop => Sum.inl 5
    | Control.initCntWrite => Sum.inl 6
    | Control.initCntRewind => Sum.inl 7
    | Control.rTapeToEnd => Sum.inl 8
    | Control.loadR => Sum.inl 9
    | Control.loadRRestore => Sum.inl 10
    | Control.loadDelimitFalse => Sum.inl 11
    | Control.loadX => Sum.inl 12
    | Control.restoreInput => Sum.inl 13
    | Control.incCnt => Sum.inl 14
    | Control.rewindCnt => Sum.inl 15
    | Control.incR => Sum.inl 16
    | Control.finishScan => Sum.inl 17
    | Control.finishCheck1 => Sum.inl 18
    | Control.finishCheck2 => Sum.inl 19
    | Control.polyTerm i => Sum.inr (Sum.inl i)
    | Control.polyEnter i lvl => Sum.inr (Sum.inr (Sum.inl (i, lvl)))
    | Control.polyCheck i lvl => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lvl))))
    | Control.polyRewind i lvl => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lvl)))))
    | Control.polyWrite i rem => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, rem))))))
    | Control.polyWrite2 i rem =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, rem)))))))
    | Control.loadRStep b i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, i))))))))
    | Control.loadXStep b i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (b, i)))))))))
    | Control.sim q v =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (q, v))))))))))
    | Control.simPush k a q v =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (⟨k, a⟩, q, v))))))))))
  let decode : F → Option (Control p M) := fun f => match f with
    | Sum.inl ⟨0, _⟩ => some Control.measureLoop
    | Sum.inl ⟨1, _⟩ => some Control.measureWrite
    | Sum.inl ⟨2, _⟩ => some Control.measureRewind
    | Sum.inl ⟨3, _⟩ => some Control.initCntFirst
    | Sum.inl ⟨4, _⟩ => some Control.initCntFirstWrite
    | Sum.inl ⟨5, _⟩ => some Control.initCntLoop
    | Sum.inl ⟨6, _⟩ => some Control.initCntWrite
    | Sum.inl ⟨7, _⟩ => some Control.initCntRewind
    | Sum.inl ⟨8, _⟩ => some Control.rTapeToEnd
    | Sum.inl ⟨9, _⟩ => some Control.loadR
    | Sum.inl ⟨10, _⟩ => some Control.loadRRestore
    | Sum.inl ⟨11, _⟩ => some Control.loadDelimitFalse
    | Sum.inl ⟨12, _⟩ => some Control.loadX
    | Sum.inl ⟨13, _⟩ => some Control.restoreInput
    | Sum.inl ⟨14, _⟩ => some Control.incCnt
    | Sum.inl ⟨15, _⟩ => some Control.rewindCnt
    | Sum.inl ⟨16, _⟩ => some Control.incR
    | Sum.inl ⟨17, _⟩ => some Control.finishScan
    | Sum.inl ⟨18, _⟩ => some Control.finishCheck1
    | Sum.inl ⟨19, _⟩ => some Control.finishCheck2
    | Sum.inl _ => none
    | Sum.inr (Sum.inl i) => some (Control.polyTerm i)
    | Sum.inr (Sum.inr (Sum.inl (i, lvl))) => some (Control.polyEnter i lvl)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lvl)))) => some (Control.polyCheck i lvl)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lvl))))) => some (Control.polyRewind i lvl)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, rem)))))) =>
        some (Control.polyWrite i rem)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, rem))))))) =>
        some (Control.polyWrite2 i rem)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, i)))))))) =>
        some (Control.loadRStep b i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (b, i))))))))) => some (Control.loadXStep b i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (q, v)))))))))) => some (Control.sim q v)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (⟨k, a⟩, q, v)))))))))) => some (Control.simPush k a q v)
  have hinv : ∀ c : Control p M, decode (encode c) = some c := by
    intro c; cases c <;> rfl
  exact Finite.of_injective encode fun x y h =>
    Option.some.inj (by rw [← hinv x, ← hinv y, h])

private abbrev WriteMove := Option (Option Bool) × SignType

private def mkAct (q' : Option (Control p M)) (inMove : SignType := 0)
    (out : Option Bool := none)
    (w : SimTape p M → WriteMove := fun _ => (none, 0)) :
    Action (ntapes p M) Bool (Control p M) where
  inputTape := inMove
  workTapes i := w ((tapeIdx p M).symm i)
  output := out
  state := q'

private def readStkSym (ws : Fin (ntapes p M) → Option Bool) (k : M.tm.K) :
    Option (M.tm.Γ k) := by
  classical
  exact if h : ∃ a : ReachSym M k, ws (tapeIdx p M (.stk k a)) = some true
    then some h.choose.1
    else none

private def loadRBit (b : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => true

private def loadXBitVal (b : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => true

private def transition (q : Control p M) (inSym : Option Bool)
    (ws : Fin (ntapes p M) → Option Bool) :
    Action (ntapes p M) Bool (Control p M) := by
  classical
  match q with
  | .measureLoop =>
    exact match inSym with
      | some _ => mkAct p M (some .measureWrite) 0 none fun
          | .loop _ => (none, 1)
          | _ => (none, 0)
      | none => mkAct p M (some .measureRewind)
  | .measureWrite =>
    exact mkAct p M (some .measureLoop) 1 none fun
      | .loop _ => (some (some true), 0)
      | _ => (none, 0)
  | .measureRewind =>
    exact if hD : 0 < polyDeg p then
      match ws (tapeIdx p M (.loop ⟨0, hD⟩)) with
      | some _ => mkAct p M (some .measureRewind) 0 none fun
          | .loop _ => (none, -1)
          | _ => (none, 0)
      | none => mkAct p M (some (.polyTerm 0))
    else mkAct p M (some (.polyTerm 0))
  | .polyTerm i =>
    exact if hi : i.val < polyDeg p + 1 then
      if p.coeff i.val = 0 then
        mkAct p M (some (.polyTerm ⟨i.val + 1, by omega⟩))
      else
        mkAct p M (some (.polyEnter ⟨i.val, hi⟩ 0))
    else
      mkAct p M (some .initCntFirst)
  | .polyEnter i lvl =>
    exact if hlt : lvl.val < i.val then
      mkAct p M (some (.polyCheck i ⟨lvl.val, by omega⟩)) 0 none fun
        | .loop j => if j.val = lvl.val then (none, 1) else (none, 0)
        | _ => (none, 0)
    else
      mkAct p M (some (.polyWrite i ⟨p.coeff i.val, Nat.lt_succ_of_le (coeff_le_maxCoeff p i)⟩))
  | .polyCheck i lvl =>
    exact match ws (tapeIdx p M (.loop lvl)) with
      | some _ => mkAct p M (some (.polyEnter i ⟨lvl.val + 1, by omega⟩))
      | none => mkAct p M (some (.polyRewind i lvl)) 0 none fun
          | .loop j => if j = lvl then (none, -1) else (none, 0)
          | _ => (none, 0)
  | .polyRewind i lvl =>
    exact match ws (tapeIdx p M (.loop lvl)) with
      | some _ => mkAct p M (some (.polyRewind i lvl)) 0 none fun
          | .loop j => if j = lvl then (none, -1) else (none, 0)
          | _ => (none, 0)
      | none =>
        if h0 : lvl.val = 0 then
          mkAct p M (some (.polyTerm ⟨i.val + 1, by omega⟩))
        else
          mkAct p M (some (.polyCheck i ⟨lvl.val - 1, by omega⟩)) 0 none fun
            | .loop j => if j.val = lvl.val - 1 then (none, 1) else (none, 0)
            | _ => (none, 0)
  | .polyWrite i rem =>
    exact if hr : rem.val = 0 then
      if hi0 : i.val = 0 then
        mkAct p M (some (.polyTerm ⟨1, by omega⟩))
      else
        mkAct p M (some (.polyCheck i ⟨i.val - 1, by omega⟩)) 0 none fun
          | .loop j => if j.val = i.val - 1 then (none, 1) else (none, 0)
          | _ => (none, 0)
    else
      mkAct p M (some (.polyWrite2 i ⟨rem.val - 1, by omega⟩)) 0 none fun
        | .rTape => (none, 1)
        | _ => (none, 0)
  | .polyWrite2 i rem =>
    exact mkAct p M (some (.polyWrite i rem)) 0 none fun
      | .rTape => (some (some false), 0)
      | _ => (none, 0)
  | .initCntFirst =>
    exact mkAct p M (some .initCntFirstWrite) 0 none fun
      | .cntTape => (none, 1)
      | _ => (none, 0)
  | .initCntFirstWrite =>
    exact mkAct p M (some .initCntLoop) 0 none fun
      | .cntTape => (some (some false), 0)
      | _ => (none, 0)
  | .initCntLoop =>
    exact match ws (tapeIdx p M .rTape) with
      | some _ => mkAct p M (some .initCntWrite) 0 none fun
          | .rTape => (none, -1)
          | .cntTape => (none, 1)
          | _ => (none, 0)
      | none => mkAct p M (some .initCntRewind)
  | .initCntWrite =>
    exact mkAct p M (some .initCntLoop) 0 none fun
      | .cntTape => (some (some false), 0)
      | _ => (none, 0)
  | .initCntRewind =>
    exact match ws (tapeIdx p M .cntTape) with
      | some _ => mkAct p M (some .initCntRewind) 0 none fun
          | .cntTape => (none, -1)
          | _ => (none, 0)
      | none => mkAct p M (some .rTapeToEnd) 0 none fun
          | .rTape => (none, 1)
          | _ => (none, 0)
  | .rTapeToEnd =>
    exact match ws (tapeIdx p M .rTape) with
      | some _ => mkAct p M (some .rTapeToEnd) 0 none fun
          | .rTape => (none, 1)
          | _ => (none, 0)
      | none => mkAct p M (some .loadR) 0 none fun
          | .rTape => (none, -1)
          | _ => (none, 0)
  | .loadR =>
    exact match ws (tapeIdx p M .rTape) with
      | some b => mkAct p M (some (.loadRStep b 0)) 0 none fun
          | .rTape => (none, -1)
          | .stk k _ => if k = M.tm.k₀ then (none, 1) else (none, 0)
          | _ => (none, 0)
      | none => mkAct p M (some .loadRRestore) 0 none fun
          | .rTape => (none, 1)
          | _ => (none, 0)
  | .loadRStep b i =>
    exact if hi : i.val < 2 then
      mkAct p M (some (.loadRStep b ⟨i.val + 1, by omega⟩)) 0 none fun
        | .stk k a =>
            if h : k = M.tm.k₀ then
              (if a.1 = h ▸ M.inputAlphabet.invFun (loadRBit b i) then some (some true) else none,
                1)
            else (none, 0)
        | _ => (none, 0)
    else
      mkAct p M (some .loadR) 0 none fun
        | .stk k a =>
            if h : k = M.tm.k₀ then
              if a.1 = h ▸ M.inputAlphabet.invFun (loadRBit b i) then (some (some true), 0)
              else (none, 0)
            else (none, 0)
        | _ => (none, 0)
  | .loadRRestore =>
    exact match ws (tapeIdx p M .rTape) with
      | some _ => mkAct p M (some .loadRRestore) 0 none fun
          | .rTape => (none, 1)
          | _ => (none, 0)
      | none => mkAct p M (some .loadDelimitFalse) 0 none fun
          | .rTape => (none, -1)
          | .stk k _ => if k = M.tm.k₀ then (none, 1) else (none, 0)
          | _ => (none, 0)
  | .loadDelimitFalse =>
    exact mkAct p M (some .loadX) (-1) none fun
      | .stk k a =>
          if h : k = M.tm.k₀ then
            if a.1 = h ▸ M.inputAlphabet.invFun false then (some (some true), 0) else (none, 0)
          else (none, 0)
      | _ => (none, 0)
  | .loadX =>
    exact match inSym with
      | some b => mkAct p M (some (.loadXStep b 0)) 0 none fun
          | .stk k _ => if k = M.tm.k₀ then (none, 1) else (none, 0)
          | _ => (none, 0)
      | none => mkAct p M (some .restoreInput) 1 none
  | .loadXStep b i =>
    exact if hi : i.val < 5 then
      mkAct p M (some (.loadXStep b ⟨i.val + 1, by omega⟩)) 0 none fun
        | .stk k a =>
            if h : k = M.tm.k₀ then
              (if a.1 = h ▸ M.inputAlphabet.invFun (loadXBitVal b i) then some (some true)
               else none, 1)
            else (none, 0)
        | _ => (none, 0)
    else
      mkAct p M (some .loadX) (-1) none fun
        | .stk k a =>
            if h : k = M.tm.k₀ then
              if a.1 = h ▸ M.inputAlphabet.invFun (loadXBitVal b i) then (some (some true), 0)
              else (none, 0)
            else (none, 0)
        | _ => (none, 0)
  | .restoreInput =>
    exact match inSym with
      | some _ => mkAct p M (some .restoreInput) 1 none
      | none => mkAct p M (some (.sim ⟨M.tm.m M.tm.main, main_mem_allStmts M _⟩ M.tm.initialState))
  | .sim q v =>
    exact match hq : q.1 with
      | .push k f q' =>
          let hq' : q' ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          let ha : f v ∈ reachSyms M k := mem_reachSyms_push M (hq ▸ q.2) v
          mkAct p M (some (.simPush k ⟨f v, ha⟩ ⟨q', hq'⟩ v)) 0 none fun
            | .stk k' _ => if k' = k then (none, 1) else (none, 0)
            | _ => (none, 0)
      | .peek k f q' =>
          let hq' : q' ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          mkAct p M (some (.sim ⟨q', hq'⟩ (f v (readStkSym p M ws k))))
      | .pop k f q' =>
          let hq' : q' ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          let opt := readStkSym p M ws k
          mkAct p M (some (.sim ⟨q', hq'⟩ (f v opt))) 0 none fun
            | .stk k' _ => if k' = k ∧ opt.isSome then (some none, -1) else (none, 0)
            | _ => (none, 0)
      | .load a q' =>
          let hq' : q' ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          mkAct p M (some (.sim ⟨q', hq'⟩ (a v)))
      | .branch f q₁ q₂ =>
          let hq₁ : q₁ ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          let hq₂ : q₂ ∈ allStmts M :=
            child_mem_allStmts M q.2 (by rw [hq]; simp [subStmts, self_mem_subStmts])
          mkAct p M (some (.sim (if f v then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) v))
      | .goto f =>
          mkAct p M (some (.sim ⟨M.tm.m (f v), main_mem_allStmts M _⟩ v))
      | .halt =>
          let opt := readStkSym p M ws M.tm.k₁
          let isTrue := match opt with
            | some g => M.outputAlphabet.toFun g
            | none => false
          if isTrue then
            mkAct p M (some .incCnt) 0 none fun
              | .stk k' _ => if k' = M.tm.k₁ ∧ opt.isSome then (some none, -1) else (none, 0)
              | .cntTape => (none, 1)
              | _ => (none, 0)
          else
            mkAct p M (some .incR) 0 none fun
              | .stk k' _ => if k' = M.tm.k₁ ∧ opt.isSome then (some none, -1) else (none, 0)
              | _ => (none, 0)
  | .simPush k a q v =>
    exact mkAct p M (some (.sim q v)) 0 none fun
      | .stk k' a' =>
          if h : k' = k then
            if a'.1 = h ▸ a.1 then (some (some true), 0) else (none, 0)
          else (none, 0)
      | _ => (none, 0)
  | .incCnt =>
    exact match ws (tapeIdx p M .cntTape) with
      | some true => mkAct p M (some .incCnt) 0 none fun
          | .cntTape => (some (some false), 1)
          | _ => (none, 0)
      | _ => mkAct p M (some .rewindCnt) 0 none fun
          | .cntTape => (some (some true), -1)
          | _ => (none, 0)
  | .rewindCnt =>
    exact match ws (tapeIdx p M .cntTape) with
      | some _ => mkAct p M (some .rewindCnt) 0 none fun
          | .cntTape => (none, -1)
          | _ => (none, 0)
      | none => mkAct p M (some .incR)
  | .incR =>
    exact match ws (tapeIdx p M .rTape) with
      | some true => mkAct p M (some .incR) 0 none fun
          | .rTape => (some (some false), -1)
          | _ => (none, 0)
      | some false => mkAct p M (some .rTapeToEnd) 0 none fun
          | .rTape => (some (some true), 1)
          | _ => (none, 0)
      | none => mkAct p M (some .finishScan) 0 none fun
          | .cntTape => (none, 1)
          | _ => (none, 0)
  | .finishScan =>
    exact match ws (tapeIdx p M .cntTape) with
      | some _ => mkAct p M (some .finishScan) 0 none fun
          | .cntTape => (none, 1)
          | _ => (none, 0)
      | none => mkAct p M (some .finishCheck1) 0 none fun
          | .cntTape => (none, -1)
          | _ => (none, 0)
  | .finishCheck1 =>
    exact match ws (tapeIdx p M .cntTape) with
      | some true => mkAct p M none 0 (some true)
      | _ => mkAct p M (some .finishCheck2) 0 none fun
          | .cntTape => (none, -1)
          | _ => (none, 0)
  | .finishCheck2 =>
    exact match ws (tapeIdx p M .cntTape) with
      | some true => mkAct p M none 0 (some true)
      | _ => mkAct p M none 0 (some false)

private def simTM : MultiTapeTM (ntapes p M) Bool (Control p M) :=
  MultiTapeTM.ofTr .measureLoop (transition p M)

/-! ### Part 4: Configuration view, window reachability, and phase correctness -/

private def listTape (l : List Bool) (z : ℤ) : Option Bool :=
  if h : 1 ≤ z ∧ z ≤ l.length then some (l[z.toNat - 1]'(by omega)) else none

private lemma listTape_nil (z : ℤ) : listTape [] z = none := by
  simp [listTape]; omega

private lemma listTape_zero (l : List Bool) : listTape l 0 = none := by
  simp [listTape]

private lemma listTape_succ_length (l : List Bool) : listTape l (l.length + 1) = none := by
  simp [listTape]

private lemma listTape_at {l : List Bool} {i : ℕ} (hi : i < l.length) :
    listTape l (i + 1 : ℕ) = some (l[i]'hi) := by
  unfold listTape
  have h : 1 ≤ ((i + 1 : ℕ) : ℤ) ∧ ((i + 1 : ℕ) : ℤ) ≤ l.length := by omega
  simp only [h]
  simp

private lemma listTape_update_append (l : List Bool) (b : Bool) :
    Function.update (listTape l) ((l.length + 1 : ℕ) : ℤ) (some b) = listTape (l ++ [b]) := by
  funext z
  by_cases hz : z = ((l.length + 1 : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self]
    have h : 1 ≤ ((l.length + 1 : ℕ) : ℤ) ∧ ((l.length + 1 : ℕ) : ℤ) ≤ (l ++ [b]).length := by
      simp
    simp only [listTape, h]
    simp
  · rw [Function.update_of_ne hz]
    unfold listTape
    by_cases h : 1 ≤ z ∧ z ≤ l.length
    · have h' : 1 ≤ z ∧ z ≤ (l ++ [b]).length := by simp; omega
      have hlt : z.toNat - 1 < l.length := by omega
      simp only [h, h']
      simp [List.getElem_append_left hlt]
    · have h' : ¬ (1 ≤ z ∧ z ≤ (l ++ [b]).length) := by simp; omega
      simp only [h, h', ↓reduceDIte]

private lemma listTape_update_set (l : List Bool) {i : ℕ} (hi : i < l.length) (b : Bool) :
    Function.update (listTape l) ((i + 1 : ℕ) : ℤ) (some b) = listTape (l.set i b) := by
  funext z
  by_cases hz : z = ((i + 1 : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self]
    have h : 1 ≤ ((i + 1 : ℕ) : ℤ) ∧ ((i + 1 : ℕ) : ℤ) ≤ (l.set i b).length := by
      simp; omega
    simp only [listTape, h]
    simp
  · rw [Function.update_of_ne hz]
    unfold listTape
    by_cases h : 1 ≤ z ∧ z ≤ l.length
    · have h' : 1 ≤ z ∧ z ≤ (l.set i b).length := by simp; omega
      have hne : i ≠ z.toNat - 1 := by omega
      simp only [h, h']
      simp [List.getElem_set_ne hne]
    · have h' : ¬ (1 ≤ z ∧ z ≤ (l.set i b).length) := by simp; omega
      simp only [h, h', ↓reduceDIte]

open Classical in
private def stkTape {k : M.tm.K} (L : List (M.tm.Γ k)) (a : M.tm.Γ k) (z : ℤ) : Option Bool :=
  if h : 1 ≤ z ∧ z ≤ L.length then
    have hlt : z.toNat - 1 < L.reverse.length := by rw [List.length_reverse]; omega
    if L.reverse[z.toNat - 1]'hlt = a then some true else none
  else none

private lemma stkTape_nil {k : M.tm.K} (a : M.tm.Γ k) (z : ℤ) :
    stkTape M ([] : List (M.tm.Γ k)) a z = none := by
  unfold stkTape
  have h : ¬ (1 ≤ z ∧ z ≤ (([] : List (M.tm.Γ k)).length : ℤ)) := by simp; omega
  simp only [h, ↓reduceDIte]

open Classical in
private lemma stkTape_update_push {k : M.tm.K} (L : List (M.tm.Γ k)) (x a : M.tm.Γ k) :
    (if a = x then Function.update (stkTape M L a) ((L.length + 1 : ℕ) : ℤ) (some true)
      else stkTape M L a) = stkTape M (x :: L) a := by
  funext z
  by_cases hz : z = ((L.length + 1 : ℕ) : ℤ)
  · subst hz
    have h : 1 ≤ ((L.length + 1 : ℕ) : ℤ) ∧ ((L.length + 1 : ℕ) : ℤ) ≤ (x :: L).length := by
      simp
    have hidx : ((L.length + 1 : ℕ) : ℤ).toNat - 1 = L.length := by omega
    have hget : (x :: L).reverse[((L.length + 1 : ℕ) : ℤ).toNat - 1]'(by
        rw [List.length_reverse]; simp) = x := by
      simp only [hidx, List.reverse_cons]
      rw [List.getElem_append_right (by rw [List.length_reverse])]
      simp
    by_cases hax : a = x
    · subst hax
      simp [stkTape]
    · have hxa : x ≠ a := Ne.symm hax
      simp [hax, hxa, stkTape]
  · by_cases hax : a = x
    · simp only [hax, ↓reduceIte, Function.update_of_ne hz]
      unfold stkTape
      by_cases h : 1 ≤ z ∧ z ≤ L.length
      · have h' : 1 ≤ z ∧ z ≤ (x :: L).length := by simp only [List.length_cons]; omega
        have hlt : z.toNat - 1 < L.reverse.length := by rw [List.length_reverse]; omega
        simp only [h, h', List.reverse_cons, List.getElem_append_left hlt]
      · have h' : ¬ (1 ≤ z ∧ z ≤ (x :: L).length) := by simp only [List.length_cons]; omega
        simp only [h, h', ↓reduceDIte]
    · simp only [hax, ↓reduceIte]
      unfold stkTape
      by_cases h : 1 ≤ z ∧ z ≤ L.length
      · have h' : 1 ≤ z ∧ z ≤ (x :: L).length := by simp only [List.length_cons]; omega
        have hlt : z.toNat - 1 < L.reverse.length := by rw [List.length_reverse]; omega
        simp only [h, h', List.reverse_cons, List.getElem_append_left hlt]
      · have h' : ¬ (1 ≤ z ∧ z ≤ (x :: L).length) := by simp only [List.length_cons]; omega
        simp only [h, h', ↓reduceDIte]

private lemma stkTape_update_pop {k : M.tm.K} (x : M.tm.Γ k) (L : List (M.tm.Γ k))
    (a : M.tm.Γ k) :
    Function.update (stkTape M (x :: L) a) (((x :: L).length : ℕ) : ℤ) none = stkTape M L a := by
  classical
  funext z
  by_cases hz : z = (((x :: L).length : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self]
    unfold stkTape
    have hnot : ¬ (1 ≤ (((x :: L).length : ℕ) : ℤ) ∧ (((x :: L).length : ℕ) : ℤ) ≤ L.length) := by
      simp
    simp only [hnot, ↓reduceDIte]
  · rw [Function.update_of_ne hz]
    unfold stkTape
    by_cases h : 1 ≤ z ∧ z ≤ L.length
    · have h' : 1 ≤ z ∧ z ≤ (x :: L).length := by simp only [List.length_cons]; omega
      have hlt : z.toNat - 1 < L.reverse.length := by rw [List.length_reverse]; omega
      simp only [h, h', List.reverse_cons, List.getElem_append_left hlt]
    · have h' : ¬ (1 ≤ z ∧ z ≤ (x :: L).length) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *; omega
      simp only [h, h', ↓reduceDIte]

private lemma readStkSym_stkTape {k : M.tm.K} (L : List (M.tm.Γ k))
    (hL : ∀ a ∈ L, a ∈ reachSyms M k)
    (ws : Fin (ntapes p M) → Option Bool)
    (hws : ∀ a : ReachSym M k, ws (tapeIdx p M (.stk k a)) = stkTape M L a.1 L.length) :
    readStkSym p M ws k = L.head? := by
  classical
  unfold readStkSym
  cases L with
  | nil =>
    have hnone : ¬ ∃ a : ReachSym M k, ws (tapeIdx p M (.stk k a)) = some true := by
      rintro ⟨a, ha⟩
      rw [hws a, stkTape_nil] at ha
      cases ha
    simp only [hnone, ↓reduceDIte]
    rfl
  | cons x t =>
    have hx_mem : x ∈ reachSyms M k := hL x (List.mem_cons_self ..)
    have htop : ∀ a : ReachSym M k,
        ws (tapeIdx p M (.stk k a)) = some true ↔ a.1 = x := by
      intro a
      rw [hws a]
      unfold stkTape
      have h : 1 ≤ ((t.length + 1 : ℕ) : ℤ) ∧ ((t.length + 1 : ℕ) : ℤ) ≤ (x :: t).length := by
        simp
      have hidx : ((t.length + 1 : ℕ) : ℤ).toNat - 1 = t.length := by omega
      have hget : (x :: t).reverse[((t.length + 1 : ℕ) : ℤ).toNat - 1]'(by
          rw [List.length_reverse]; simp) = x := by
        simp only [hidx, List.reverse_cons]
        rw [List.getElem_append_right (by rw [List.length_reverse])]
        simp
      simp only [List.length_cons, h, hget]
      by_cases hxa : x = a.1
      · simp [hxa]
      · have hax : a.1 ≠ x := Ne.symm hxa
        simp [hxa, hax]
    have hex : ∃ a : ReachSym M k, ws (tapeIdx p M (.stk k a)) = some true :=
      ⟨⟨x, hx_mem⟩, (htop ⟨x, hx_mem⟩).2 rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some ((htop hex.choose).1 hex.choose_spec)

/-- Structured view of a simulator configuration on input `w`. -/
private structure StateView (w : List Bool) where
  q : Option (Control p M)
  inPos : Fin (w.length + 2)
  loopLen : ℕ
  loopPos : Fin (polyDeg p) → ℤ
  rList : List Bool
  rPos : ℤ
  cntList : List Bool
  cntPos : ℤ
  stk : ∀ k, List (M.tm.Γ k)
  stkPos : M.tm.K → ℤ
  out : List Bool

private def toCfg {w : List Bool} (v : StateView p M w) :
    Cfg (ntapes p M) Bool (Control p M) w where
  state := v.q
  inputPos := v.inPos
  workTapes i := match (tapeIdx p M).symm i with
    | .loop _ => listTape (List.replicate v.loopLen true)
    | .rTape => listTape v.rList
    | .cntTape => listTape v.cntList
    | .stk k a => stkTape M (v.stk k) a.1
  workTapePos i := match (tapeIdx p M).symm i with
    | .loop j => v.loopPos j
    | .rTape => v.rPos
    | .cntTape => v.cntPos
    | .stk k _ => v.stkPos k
  output := v.out

private abbrev HeadsInWindow {w : List Bool} (s : ℕ)
    (c : Cfg (ntapes p M) Bool (Control p M) w) : Prop :=
  ∀ i, c.workTapePos i ∈ window s

private def Reaches {w : List Bool} (s : ℕ)
    (x y : Cfg (ntapes p M) Bool (Control p M) w) : Prop :=
  ∃ path : (simTM p M).RunPath w, path.head = x ∧ path.last = y ∧ path.InWindow s

private lemma Reaches.refl {w : List Bool} {s : ℕ}
    {x : Cfg (ntapes p M) Bool (Control p M) w} (hx : HeadsInWindow p M s x) :
    Reaches p M s x x :=
  ⟨RelSeries.singleton _ x, rfl, rfl, fun c hc => by
    obtain ⟨j, rfl⟩ := hc; exact hx⟩

variable {p} {M} in
private lemma Reaches.trans {w : List Bool} {s : ℕ}
    {x y z : Cfg (ntapes p M) Bool (Control p M) w}
    (h₁ : Reaches p M s x y) (h₂ : Reaches p M s y z) : Reaches p M s x z := by
  obtain ⟨p₁, hp₁, hy₁, hw₁⟩ := h₁
  obtain ⟨p₂, hp₂, hz₂, hw₂⟩ := h₂
  exact ⟨p₁.smash p₂ (hy₁.trans hp₂.symm), by simpa using hp₁, by simpa using hz₂, hw₁.smash hw₂⟩

private lemma Reaches.single {w : List Bool} {s : ℕ}
    {x y : Cfg (ntapes p M) Bool (Control p M) w}
    (hstep : (simTM p M).step x = y)
    (hx : HeadsInWindow p M s x) (hy : HeadsInWindow p M s y) :
    Reaches p M s x y := by
  let p₀ := RelSeries.singleton ((simTM p M).stepRel w) x
  have hs : (simTM p M).Step p₀.last y := MultiTapeTM.step_iff.mpr hstep
  refine ⟨p₀.snoc y hs, by simp [p₀], by simp, fun c hc => ?_⟩
  rcases RelSeries.mem_snoc.mp hc with h | rfl
  · obtain ⟨j, rfl⟩ := h; exact hx
  · exact hy

private lemma headsInWindow_toCfg {w : List Bool} {s : ℕ}
    {q : Option (Control p M)} {ip : Fin (w.length + 2)} {ll : ℕ} {lp : Fin (polyDeg p) → ℤ}
    {rl : List Bool} {rp : ℤ} {cl : List Bool} {cp : ℤ}
    {st : ∀ k, List (M.tm.Γ k)} {sp : M.tm.K → ℤ} {o : List Bool}
    (hloop : ∀ j, 0 ≤ lp j ∧ lp j ≤ s)
    (hr : 0 ≤ rp ∧ rp ≤ s)
    (hcnt : 0 ≤ cp ∧ cp ≤ s)
    (hstk : ∀ k, 0 ≤ sp k ∧ sp k ≤ s) :
    HeadsInWindow p M s (toCfg p M ⟨q, ip, ll, lp, rl, rp, cl, cp, st, sp, o⟩) := by
  intro i
  obtain ⟨t, rfl⟩ := (tapeIdx p M).surjective i
  simp only [toCfg, Equiv.symm_apply_apply, window, Finset.mem_Icc]
  cases t with
  | loop j => dsimp only; have := hloop j; omega
  | rTape => dsimp only; omega
  | cntTape => dsimp only; omega
  | stk k _ => dsimp only; have := hstk k; omega

private lemma step_toCfg {w : List Bool} (v : StateView p M w) (q : Control p M)
    (hq : v.q = some q) :
    (simTM p M).step (toCfg p M v) =
      (transition p M q (toCfg p M v).inputSymbol (toCfg p M v).workTapeSymbols).apply
        (toCfg p M v) := by
  rw [simTM, Cslib.Turing.MultiTapeTM.step_ofTr]
  simp [Cslib.Turing.MultiTapeTM.stepWith, toCfg, hq]

private lemma workTapeSymbols_toCfg {w : List Bool} (v : StateView p M w) (t : SimTape p M) :
    (toCfg p M v).workTapeSymbols (tapeIdx p M t) =
      match t with
      | .loop j => listTape (List.replicate v.loopLen true) (v.loopPos j)
      | .rTape => listTape v.rList v.rPos
      | .cntTape => listTape v.cntList v.cntPos
      | .stk k a => stkTape M (v.stk k) a.1 (v.stkPos k) := by
  simp only [Cfg.workTapeSymbols, toCfg, Equiv.symm_apply_apply]
  cases t <;> rfl

private lemma mkAct_apply_toCfg {w : List Bool} (v v' : StateView p M w)
    (q' : Option (Control p M)) (inMove : SignType) (out : Option Bool)
    (act : SimTape p M → WriteMove)
    (hq : v'.q = q')
    (hin : v'.inPos = moveInputPos v.inPos inMove)
    (hout : v'.out = v.out ++ out.toList)
    (hloopT : ∀ j, (match (act (.loop j)).1 with
        | none => listTape (List.replicate v.loopLen true)
        | some s => Function.update (listTape (List.replicate v.loopLen true)) (v.loopPos j) s) =
      listTape (List.replicate v'.loopLen true))
    (hloopP : ∀ j, v.loopPos j + (act (.loop j)).2.cast = v'.loopPos j)
    (hrT : (match (act .rTape).1 with
        | none => listTape v.rList
        | some s => Function.update (listTape v.rList) v.rPos s) = listTape v'.rList)
    (hrP : v.rPos + (act .rTape).2.cast = v'.rPos)
    (hcntT : (match (act .cntTape).1 with
        | none => listTape v.cntList
        | some s => Function.update (listTape v.cntList) v.cntPos s) = listTape v'.cntList)
    (hcntP : v.cntPos + (act .cntTape).2.cast = v'.cntPos)
    (hstkT : ∀ k (a : ReachSym M k), (match (act (.stk k a)).1 with
        | none => stkTape M (v.stk k) a.1
        | some s => Function.update (stkTape M (v.stk k) a.1) (v.stkPos k) s) =
      stkTape M (v'.stk k) a.1)
    (hstkP : ∀ k (a : ReachSym M k), v.stkPos k + (act (.stk k a)).2.cast = v'.stkPos k) :
    (mkAct p M q' inMove out act).apply (toCfg p M v) = toCfg p M v' := by
  refine Cfg.ext hq.symm hin.symm ?_ ?_ hout.symm
  · funext i
    obtain ⟨t, rfl⟩ := (tapeIdx p M).surjective i
    simp only [Action.apply, mkAct, toCfg, Equiv.symm_apply_apply]
    cases t with
    | loop j => dsimp only; cases h : (act (.loop j)).1 <;> simpa [h] using hloopT j
    | rTape => dsimp only; cases h : (act .rTape).1 <;> simpa [h] using hrT
    | cntTape => dsimp only; cases h : (act .cntTape).1 <;> simpa [h] using hcntT
    | stk k a => dsimp only; cases h : (act (.stk k a)).1 <;> simpa [h] using hstkT k a
  · funext i
    obtain ⟨t, rfl⟩ := (tapeIdx p M).surjective i
    simp only [Action.apply, mkAct, toCfg, Equiv.symm_apply_apply]
    cases t with
    | loop j => dsimp only; exact hloopP j
    | rTape => dsimp only; exact hrP
    | cntTape => dsimp only; exact hcntP
    | stk k a => dsimp only; exact hstkP k a

private lemma emptyStk_inReach : StkInReach M (fun _ => []) := fun _ _ h => by cases h

private lemma inputSymbol_at {w : List Bool} (v : StateView p M w) (i : ℕ) (hi : i < w.length)
    (hpos : v.inPos = ⟨i + 1, by omega⟩) :
    (toCfg p M v).inputSymbol = some (w[i]'hi) := by
  have hne : i ≠ w.length := by omega
  simp [Cfg.inputSymbol, toCfg, hpos, Fin.ext_iff, hne]

private lemma inputSymbol_right {w : List Bool} (v : StateView p M w)
    (hpos : v.inPos = ⟨w.length + 1, by omega⟩) :
    (toCfg p M v).inputSymbol = none := by
  simp [Cfg.inputSymbol, toCfg, hpos, Fin.ext_iff]

private lemma inputSymbol_left {w : List Bool} (v : StateView p M w)
    (hpos : v.inPos = ⟨0, by omega⟩) :
    (toCfg p M v).inputSymbol = none := by
  simp [Cfg.inputSymbol, toCfg, hpos]

/-! #### Phase A: Measuring `w.length` onto `loop` tapes -/

private lemma phaseA_measure {w : List Bool} {s : ℕ} (hs : w.length ≤ s) :
    ∀ (k : ℕ) (_hk : k ≤ w.length),
      Reaches p M s
        (toCfg p M (w := w) ⟨some .measureLoop, ⟨k + 1, by omega⟩, k, fun _ => k, [], 0, [], 0,
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyTerm 0), ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) := by
  intro k hk
  induction hd : w.length - k generalizing k with
  | zero =>
    have hkw : k = w.length := by omega
    subst hkw
    have hw_loop : HeadsInWindow p M s (toCfg p M (w := w) ⟨some .measureLoop, ⟨w.length + 1,
      by omega⟩,
        w.length, fun _ => w.length, [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) :=
      headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega)
    have hw_rew : HeadsInWindow p M s (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1,
      by omega⟩,
        w.length, fun _ => w.length, [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) :=
      headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega)
    have hstep1 : Reaches p M s
        (toCfg p M (w := w) ⟨some .measureLoop, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => w.length,
          [], 0, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => w.length,
          [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_ hw_loop hw_rew
      rw [step_toCfg p M _ _ rfl, inputSymbol_right p M _ rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have hrew : ∀ j ≤ w.length,
        Reaches p M s
          (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1, by omega⟩, w.length, fun _ => j,
            [], 0, [], 0, fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some (.polyTerm 0), ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      intro j hj
      by_cases hD : 0 < polyDeg p
      · induction j with
        | zero =>
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          simp only [transition, hD, ↓reduceDIte, workTapeSymbols_toCfg, Nat.cast_zero,
            listTape_zero]
          exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
        | succ j ih =>
          have hstep : Reaches p M s
              (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1, by omega⟩, w.length,
                fun _ => (j + 1 : ℕ), [], 0, [], 0, fun _ => [], fun _ => 0, []⟩)
              (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1, by omega⟩, w.length,
                fun _ => j, [], 0, [], 0, fun _ => [], fun _ => 0, []⟩) := by
            refine Reaches.single p M ?_
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
            rw [step_toCfg p M _ _ rfl]
            have hsym : (toCfg p M (w := w) ⟨some .measureRewind, ⟨w.length + 1, by omega⟩,
              w.length,
                fun _ => (j + 1 : ℕ), [], 0, [], 0, fun _ => [], fun _ => 0, []⟩).workTapeSymbols
                (tapeIdx p M (.loop ⟨0, hD⟩)) = some true := by
              simp only [workTapeSymbols_toCfg]
              have hlt : j < (List.replicate w.length true).length := by simp; omega
              rw [listTape_at hlt]
              simp
            simp only [transition, hD, ↓reduceDIte, hsym]
            exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
              (fun _ => rfl) (fun _ => by simp [SignType.cast]) rfl (by simp) rfl (by simp)
              (fun _ _ => rfl) (fun _ _ => by simp)
          exact hstep.trans (ih (by omega))
      · have h0 : ∀ a : Fin (polyDeg p), False := fun a => hD (Nat.zero_lt_of_lt a.isLt)
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun a => (h0 a).elim) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun a => (h0 a).elim) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hD, ↓reduceDIte]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun a => (h0 a).elim) (fun a => (h0 a).elim) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
    exact hstep1.trans (hrew w.length le_rfl)
  | succ d ih =>
    have hlt : k < w.length := by omega
    have hs1 : Reaches p M s
        (toCfg p M (w := w) ⟨some .measureLoop, ⟨k + 1, by omega⟩, k, fun _ => k, [], 0, [], 0,
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .measureWrite, ⟨k + 1, by omega⟩, k, fun _ => (k + 1 : ℕ), [],
          0, [], 0,
          fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl, inputSymbol_at p M _ k hlt rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp [SignType.cast]) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have hs2 : Reaches p M s
        (toCfg p M (w := w) ⟨some .measureWrite, ⟨k + 1, by omega⟩, k, fun _ => (k + 1 : ℕ), [],
          0, [], 0,
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .measureLoop, ⟨k + 2, by omega⟩, k + 1, fun _ => (k + 1 : ℕ),
          [], 0, [], 0,
          fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl ?_ (by simp) ?_ (fun _ => by simp)
        rfl (by simp) rfl (by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      · exact (moveInputPos_pos_of_ne_right ⟨k + 1, by omega⟩ (by simp; omega)).symm
      · intro _
        have hlen : (List.replicate k true).length = k := List.length_replicate
        have happ : List.replicate k true ++ [true] = List.replicate (k + 1) true :=
          (List.replicate_succ' ..).symm
        rw [← happ, ← listTape_update_append, hlen]
    exact (hs1.trans hs2).trans (ih (k + 1) (by omega) (by omega))

/-! #### Phase B: Computing `m = p.eval w.length` copies of `false` on `rTape` -/

private lemma phaseB_polyWrite {w : List Bool} {s : ℕ} (i : Fin (polyDeg p + 1))
    (lp : Fin (polyDeg p) → ℤ) (hlp : ∀ j, 0 ≤ lp j ∧ lp j ≤ s)
    (rL : List Bool) (rem : Fin (maxCoeff p + 1)) (hbound : rL.length + rem.val ≤ s) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some (.polyWrite i rem), ⟨w.length + 1, by omega⟩, w.length, lp,
        rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some (.polyWrite i 0), ⟨w.length + 1, by omega⟩, w.length, lp,
        rL ++ List.replicate rem.val false, (rL ++ List.replicate rem.val false).length,
        [], 0, fun _ => [], fun _ => 0, []⟩) := by
  rcases rem with ⟨r, hr⟩
  induction r generalizing rL with
  | zero =>
    simpa using Reaches.refl p M
      (headsInWindow_toCfg p M hlp (by omega) (by omega) (fun _ => by omega))
  | succ r ih =>
    simp only at hbound
    have h1 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyWrite i ⟨r + 1, hr⟩), ⟨w.length + 1, by omega⟩, w.length,
          lp,
          rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyWrite2 i ⟨r, by omega⟩), ⟨w.length + 1, by omega⟩,
          w.length, lp,
          rL, (rL.length + 1 : ℕ), [], 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M hlp (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M hlp (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      simp only [transition, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have h2 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyWrite2 i ⟨r, by omega⟩), ⟨w.length + 1, by omega⟩,
          w.length, lp,
          rL, (rL.length + 1 : ℕ), [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyWrite i ⟨r, by omega⟩), ⟨w.length + 1, by omega⟩,
          w.length, lp,
          rL ++ [false], (rL ++ [false]).length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M hlp (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M hlp (by simp; omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp)
        (listTape_update_append rL false) (by simp [SignType.cast])
        rfl (by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    have h3 := ih (rL ++ [false]) (by omega) (by simp; omega)
    have hlist : rL ++ [false] ++ List.replicate r false = rL ++ List.replicate (r + 1) false := by
      rw [List.append_assoc, List.singleton_append, List.replicate_succ]
    simpa [hlist] using (h1.trans h2).trans h3

private lemma phaseB_polyRewind {w : List Bool} {s : ℕ} (hs : w.length + 1 ≤ s)
    (i : Fin (polyDeg p + 1)) (lvl : Fin (polyDeg p))
    (lp : Fin (polyDeg p) → ℤ) (hlp : ∀ j, j ≠ lvl → 0 ≤ lp j ∧ lp j ≤ s)
    (rL : List Bool) (hrL : rL.length ≤ s) :
    ∀ k ≤ w.length,
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyRewind i lvl), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp lvl k, rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyRewind i lvl), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp lvl 0, rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
  intro k hk
  induction k with
  | zero =>
    exact Reaches.refl p M (headsInWindow_toCfg p M (fun j => by
      by_cases hj : j = lvl
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact hlp j hj) (by omega) (by omega) (fun _ => by omega))
  | succ k ih =>
    have hstep : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyRewind i lvl), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp lvl (k + 1 : ℕ), rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyRewind i lvl), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp lvl k, rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = lvl
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp j hj) (by omega) (by omega)
            (fun _ => by omega))
        (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = lvl
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp j hj) (by omega) (by omega)
            (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some (.polyRewind i lvl), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp lvl (k + 1 : ℕ), rL, rL.length, [], 0,
          fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M (.loop lvl)) = some true := by
        rw [workTapeSymbols_toCfg]
        simp only [Function.update_self]
        have hlt : k < (List.replicate w.length true).length := by simp; omega
        rw [listTape_at hlt]; simp
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => by dsimp only; split_ifs <;> rfl) (fun j => by
          by_cases hj : j = lvl
          · subst hj; simp [SignType.cast]
          · simp [hj])
        rfl (by simp) rfl (by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    exact hstep.trans (ih (by omega))

private lemma phaseB_monomial_loop {w : List Bool} {s : ℕ} (hs : w.length + 1 ≤ s)
    (i : Fin (polyDeg p + 1)) :
    ∀ (d : ℕ) (lvl : Fin (polyDeg p + 1)) (hd : lvl.val + d = i.val)
      (lp : Fin (polyDeg p) → ℤ)
      (_ : ∀ j : Fin (polyDeg p), j.val < lvl.val → 0 ≤ lp j ∧ lp j ≤ w.length)
      (_ : ∀ j : Fin (polyDeg p), lvl.val ≤ j.val → lp j = 0)
      (rL : List Bool) (_ : rL.length + p.coeff i.val * w.length ^ d ≤ s),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyEnter i lvl), ⟨w.length + 1, by omega⟩, w.length, lp,
          rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (if h0 : lvl.val = 0 then .polyTerm ⟨i.val + 1, by omega⟩
            else .polyCheck i ⟨lvl.val - 1, by omega⟩),
          ⟨w.length + 1, by omega⟩, w.length,
          (if h0 : lvl.val = 0 then lp
            else Function.update lp ⟨lvl.val - 1, by omega⟩
              (lp ⟨lvl.val - 1, by omega⟩ + 1)),
          rL ++ List.replicate (p.coeff i.val * w.length ^ d) false,
          (rL ++ List.replicate (p.coeff i.val * w.length ^ d) false).length,
          [], 0, fun _ => [], fun _ => 0, []⟩) := by
  intro d
  induction d with
  | zero =>
    intro lvl hd lp hlp_lo hlp_hi rL hbound
    have hli : lvl.val = i.val := by omega
    have hlp_all : ∀ j, 0 ≤ lp j ∧ lp j ≤ s := fun j => by
      by_cases hj : j.val < lvl.val
      · have := hlp_lo j hj; omega
      · rw [hlp_hi j (by omega)]; omega
    have h1 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyEnter i lvl), ⟨w.length + 1, by omega⟩, w.length, lp,
          rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyWrite i ⟨p.coeff i.val,
            Nat.lt_succ_of_le (coeff_le_maxCoeff p i)⟩),
          ⟨w.length + 1, by omega⟩, w.length, lp, rL, rL.length, [], 0,
          fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      simp only [transition, show ¬ (lvl.val < i.val) by omega, ↓reduceDIte]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have h2 := phaseB_polyWrite p M (w := w) i lp hlp_all rL
      ⟨p.coeff i.val, Nat.lt_succ_of_le (coeff_le_maxCoeff p i)⟩ (by simpa using hbound)
    have hmul : p.coeff i.val * w.length ^ 0 = p.coeff i.val := by simp
    set rL' := rL ++ List.replicate (p.coeff i.val) false
    have hrL'_len : rL'.length ≤ s := by simp [rL']; simpa using hbound
    have h3 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyWrite i 0), ⟨w.length + 1, by omega⟩, w.length, lp,
          rL', rL'.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (if h0 : lvl.val = 0 then .polyTerm ⟨i.val + 1, by omega⟩
            else .polyCheck i ⟨lvl.val - 1, by omega⟩),
          ⟨w.length + 1, by omega⟩, w.length,
          (if h0 : lvl.val = 0 then lp
            else Function.update lp ⟨lvl.val - 1, by omega⟩
              (lp ⟨lvl.val - 1, by omega⟩ + 1)),
          rL', rL'.length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      by_cases h0 : lvl.val = 0
      · have hi0 : i.val = 0 := by omega
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (by simpa [h0] using hlp_all) (by omega) (by omega)
            (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, Fin.val_zero, ↓reduceDIte, hi0, h0]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ (by simp) (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
      · have hi0 : i.val ≠ 0 := by omega
        have hlp_next : ∀ j, 0 ≤ Function.update lp ⟨lvl.val - 1, by omega⟩
            (lp ⟨lvl.val - 1, by omega⟩ + 1) j ∧
            Function.update lp ⟨lvl.val - 1, by omega⟩
              (lp ⟨lvl.val - 1, by omega⟩ + 1) j ≤ s := by
          intro j
          by_cases hj : j = ⟨lvl.val - 1, by omega⟩
          · subst hj
            have := hlp_lo ⟨lvl.val - 1, by omega⟩ (by dsimp; omega)
            simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (by simpa [h0] using hlp_next) (by omega) (by omega)
            (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, Fin.val_zero, ↓reduceDIte, hi0, h0]
        refine mkAct_apply_toCfg p M _ _ _ _ _ _
          (congrArg (some ∘ Control.polyCheck i) (Fin.ext (by dsimp; omega))) (by simp) (by simp)
          (fun _ => by dsimp only; split_ifs <;> rfl) (fun j => ?_) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
        by_cases hj : j = ⟨lvl.val - 1, by omega⟩
        · subst hj
          have hveq : lvl.val - 1 = i.val - 1 := by omega
          simp [hveq, SignType.cast]
        · have hvne : j.val ≠ i.val - 1 := fun h => hj (Fin.ext (by dsimp; omega))
          simp [hj, hvne]
    simpa [hmul, rL'] using (h1.trans h2).trans h3
  | succ d ih =>
    intro lvl hd lp hlp_lo hlp_hi rL hbound
    have hlt_i : lvl.val < i.val := by omega
    have hlt_D : lvl.val < polyDeg p := by omega
    let j0 : Fin (polyDeg p) := ⟨lvl.val, hlt_D⟩
    have hj0_zero : lp j0 = 0 := hlp_hi j0 le_rfl
    have hlp_all : ∀ j, 0 ≤ lp j ∧ lp j ≤ s := fun j => by
      by_cases hj : j.val < lvl.val
      · have := hlp_lo j hj; omega
      · rw [hlp_hi j (by omega)]; omega
    have hpow_step : p.coeff i.val * w.length ^ (d + 1) =
        w.length * (p.coeff i.val * w.length ^ d) := by rw [pow_succ]; ring
    have h1 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyEnter i lvl), ⟨w.length + 1, by omega⟩, w.length, lp,
          rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp j0 1, rL, rL.length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = j0
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j) (by omega) (by omega)
          (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      simp only [transition, hlt_i, ↓reduceDIte]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => by dsimp only; split_ifs <;> rfl) (fun j => ?_) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
      by_cases hj : j = j0
      · subst hj; simp [j0, hj0_zero, SignType.cast]
      · have hvne : j.val ≠ lvl.val := fun h => hj (Fin.ext h)
        simp [hj, hvne]
    -- Inner iteration over `k = 0, ..., w.length` at `polyCheck i j0` with `lp j0 = k + 1`
    have hiter : ∀ k ≤ w.length, ∀ (rC : List Bool),
        rC.length + (w.length - k) * (p.coeff i.val * w.length ^ d) ≤ s →
        Reaches p M s
          (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
            Function.update lp j0 (k + 1 : ℕ), rC, rC.length, [], 0,
            fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
            Function.update lp j0 (w.length + 1 : ℕ),
            rC ++ List.replicate ((w.length - k) * (p.coeff i.val * w.length ^ d)) false,
            (rC ++ List.replicate ((w.length - k) * (p.coeff i.val * w.length ^ d)) false).length,
            [], 0, fun _ => [], fun _ => 0, []⟩) := by
      intro k hk
      induction hrem : w.length - k generalizing k with
      | zero =>
        intro rC hrC
        have hkw : k = w.length := by omega
        subst hkw
        simpa using Reaches.refl p M (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = j0
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j) (by simp at hrC; omega)
          (by omega) (fun _ => by omega))
      | succ rem ihrem =>
        intro rC hrC
        have hlt_k : k < w.length := by omega
        have hstep_chk : Reaches p M s
            (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
              Function.update lp j0 (k + 1 : ℕ), rC, rC.length, [], 0,
              fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨some (.polyEnter i ⟨lvl.val + 1, by omega⟩), ⟨w.length + 1,
              by omega⟩,
              w.length, Function.update lp j0 (k + 1 : ℕ), rC, rC.length, [], 0,
              fun _ => [], fun _ => 0, []⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun j => by
              by_cases hj : j = j0
              · subst hj; simp; omega
              · rw [Function.update_of_ne hj]; exact hlp_all j) (by omega) (by omega)
              (fun _ => by omega))
            (headsInWindow_toCfg p M (fun j => by
              by_cases hj : j = j0
              · subst hj; simp; omega
              · rw [Function.update_of_ne hj]; exact hlp_all j) (by omega) (by omega)
              (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym : (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩,
            w.length,
              Function.update lp j0 (k + 1 : ℕ), rC, rC.length, [], 0,
              fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M (.loop j0)) =
              some true := by
            rw [workTapeSymbols_toCfg]
            simp only [Function.update_self]
            have hl : k < (List.replicate w.length true).length := by simp; omega
            rw [listTape_at hl]; simp
          simp only [transition, hsym]
          exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
        have hbody := ih ⟨lvl.val + 1,
          by omega⟩ (by dsimp; omega) (Function.update lp j0 (k + 1 : ℕ))
          (fun j hj => by
            by_cases hjj0 : j = j0
            · subst hjj0; simp; omega
            · rw [Function.update_of_ne hjj0]
              exact hlp_lo j (by
                have : j.val ≠ lvl.val := fun h => hjj0 (Fin.ext h)
                dsimp at hj; omega))
          (fun j hj => by
            have hne : j ≠ j0 := fun h => by subst h; simp [j0] at hj
            rw [Function.update_of_ne hne]
            exact hlp_hi j (by dsimp at hj; omega))
          rC (by
            have : p.coeff i.val * w.length ^ d ≤ (rem + 1) * (p.coeff i.val * w.length ^ d) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega)
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hbody
        have hupd_eq : Function.update (Function.update lp j0 (k + 1 : ℕ))
            ⟨lvl.val, by omega⟩ (Function.update lp j0 (k + 1 : ℕ) ⟨lvl.val, by omega⟩ + 1) =
            Function.update lp j0 (k + 1 + 1 : ℕ) := by
          change Function.update (Function.update lp j0 (k + 1 : ℕ)) j0
            (Function.update lp j0 (k + 1 : ℕ) j0 + 1) = _
          simp only [Function.update_idem, Function.update_self]
          congr 1
        rw [hupd_eq] at hbody
        set rC' := rC ++ List.replicate (p.coeff i.val * w.length ^ d) false
        have hrest := ihrem (k + 1) (by omega) (by omega) rC' (by
          simp only [rC', List.length_append, List.length_replicate]
          have : w.length - k = rem + 1 := by omega
          have : w.length - (k + 1) = rem := by omega
          nlinarith)
        have happ : rC' ++ List.replicate ((w.length - (k + 1)) * (p.coeff i.val * w.length ^ d))
            false = rC ++ List.replicate ((w.length - k) *
              (p.coeff i.val * w.length ^ d)) false := by
          simp only [rC', List.append_assoc, ← List.replicate_add]
          congr 2
          have : w.length - k = 1 + (w.length - (k + 1)) := by omega
          rw [this, Nat.add_mul, one_mul]
        have hrem_eq : w.length - (k + 1) = rem := by omega
        have hpath := (hstep_chk.trans hbody).trans hrest
        rw [← hrem_eq, happ, hrem] at hpath
        exact hpath
    have h2 := hiter 0 (Nat.zero_le _) rL (by simpa [hpow_step] using hbound)
    set rL' := rL ++ List.replicate (p.coeff i.val * w.length ^ (d + 1)) false
    have hrL'_eq : rL ++ List.replicate ((w.length - 0) * (p.coeff i.val * w.length ^ d)) false =
        rL' := by simp [rL', hpow_step]
    rw [hrL'_eq] at h2
    have hrL'_len : rL'.length ≤ s := by
      simp only [rL', List.length_append, List.length_replicate]; exact hbound
    -- At `lp j0 = w.length + 1`, `polyCheck` reads `none` and moves to `polyRewind` at `w.length`
    have h3 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp j0 (w.length + 1 : ℕ), rL', rL'.length, [], 0,
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyRewind i j0), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp j0 w.length, rL', rL'.length, [], 0,
          fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = j0
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j) (by omega) (by omega)
          (fun _ => by omega))
        (headsInWindow_toCfg p M (fun j => by
          by_cases hj : j = j0
          · subst hj; simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j) (by omega) (by omega)
          (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some (.polyCheck i j0), ⟨w.length + 1, by omega⟩, w.length,
          Function.update lp j0 (w.length + 1 : ℕ), rL', rL'.length, [], 0,
          fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M (.loop j0)) = none := by
        rw [workTapeSymbols_toCfg]
        simp only [Function.update_self]
        have hlen : (List.replicate w.length true).length = w.length := List.length_replicate
        simpa [hlen] using listTape_succ_length (List.replicate w.length true)
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => by dsimp only; split_ifs <;> rfl) (fun j => by
          by_cases hj : j = j0
          · subst hj; simp [SignType.cast]
          · simp [hj])
        rfl (by simp) rfl (by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    have h4 := phaseB_polyRewind p M hs i j0 lp (fun j _ => hlp_all j) rL' hrL'_len w.length le_rfl
    have hupd0 : Function.update lp j0 0 = lp := by
      funext j
      by_cases hj : j = j0
      · subst hj; simp [hj0_zero]
      · simp [hj]
    rw [hupd0] at h4
    -- At `lp j0 = 0`, `polyRewind` reads `none` and exits
    have h5 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyRewind i j0), ⟨w.length + 1, by omega⟩, w.length, lp,
          rL', rL'.length, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (if h0 : lvl.val = 0 then .polyTerm ⟨i.val + 1, by omega⟩
            else .polyCheck i ⟨lvl.val - 1, by omega⟩),
          ⟨w.length + 1, by omega⟩, w.length,
          (if h0 : lvl.val = 0 then lp
            else Function.update lp ⟨lvl.val - 1, by omega⟩
              (lp ⟨lvl.val - 1, by omega⟩ + 1)),
          rL', rL'.length, [], 0, fun _ => [], fun _ => 0, []⟩) := by
      have hsym : (toCfg p M (w := w) ⟨some (.polyRewind i j0), ⟨w.length + 1, by omega⟩,
        w.length, lp,
          rL', rL'.length, [], 0, fun _ => [], fun _ => 0, []⟩).workTapeSymbols
          (tapeIdx p M (.loop j0)) = none := by
        simp only [workTapeSymbols_toCfg, hj0_zero, listTape_zero]
      by_cases h0 : lvl.val = 0
      · refine Reaches.single p M ?_
          (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (by simpa [h0] using hlp_all) (by omega) (by omega)
            (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hsym]
        simp only [j0, h0, ↓reduceDIte]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
      · have hlp_next : ∀ j, 0 ≤ Function.update lp ⟨lvl.val - 1, by omega⟩
            (lp ⟨lvl.val - 1, by omega⟩ + 1) j ∧
            Function.update lp ⟨lvl.val - 1, by omega⟩
              (lp ⟨lvl.val - 1, by omega⟩ + 1) j ≤ s := by
          intro j
          by_cases hj : j = ⟨lvl.val - 1, by omega⟩
          · subst hj; have := hlp_lo ⟨lvl.val - 1, by omega⟩ (by dsimp; omega); simp; omega
          · rw [Function.update_of_ne hj]; exact hlp_all j
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M hlp_all (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (by simpa [h0] using hlp_next) (by omega) (by omega)
            (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hsym]
        simp only [j0, h0, ↓reduceDIte]
        refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => by dsimp only; split_ifs <;> rfl) (fun j => ?_) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
        by_cases hj : j = ⟨lvl.val - 1, by omega⟩
        · subst hj; simp [SignType.cast]
        · have hvne : j.val ≠ lvl.val - 1 := fun h => hj (Fin.ext h)
          simp [hj, hvne]
    exact (((h1.trans h2).trans h3).trans h4).trans h5

private lemma phaseB_all {w : List Bool} {s : ℕ}
    (hs₁ : w.length + 1 ≤ s) (hs₂ : p.eval w.length ≤ s) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some (.polyTerm 0), ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        [], 0, [], 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .initCntFirst, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate (p.eval w.length) false, (p.eval w.length : ℕ), [], 0,
        fun _ => [], fun _ => 0, []⟩) := by
  have heval : p.eval w.length =
      (Finset.range (polyDeg p + 1)).sum fun i => p.coeff i * w.length ^ i := by
    rw [Polynomial.eval_eq_sum_range]
  have hloop : ∀ k, (hk : k ≤ polyDeg p + 1) →
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.polyTerm 0), ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          [], 0, [], 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some (.polyTerm ⟨k, by omega⟩), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
          List.replicate ((Finset.range k).sum fun i => p.coeff i * w.length ^ i) false,
          ((Finset.range k).sum fun i => p.coeff i * w.length ^ i : ℕ), [], 0,
          fun _ => [], fun _ => 0, []⟩) := by
    intro k hk
    induction k with
    | zero =>
      simpa using Reaches.refl p M
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
    | succ k ih =>
      have hprev := ih (by omega)
      set prevSum := (Finset.range k).sum fun i => p.coeff i * w.length ^ i
      have hsum_le : prevSum + p.coeff k * w.length ^ k ≤ p.eval w.length := by
        rw [heval]
        have hsub : Finset.range (k + 1) ⊆ Finset.range (polyDeg p + 1) :=
          Finset.range_mono hk
        have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p.coeff i * w.length ^ i)
        simpa [Finset.sum_range_succ, prevSum] using hle
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some (.polyTerm ⟨k, by omega⟩), ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, List.replicate prevSum false, prevSum, [], 0,
            fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some (.polyTerm ⟨k + 1, by omega⟩), ⟨w.length + 1, by omega⟩,
            w.length,
            fun _ => 0, List.replicate (prevSum + p.coeff k * w.length ^ k) false,
            (prevSum + p.coeff k * w.length ^ k : ℕ), [], 0,
            fun _ => [], fun _ => 0, []⟩) := by
        by_cases hc : p.coeff k = 0
        · refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          simp only [transition, show k < polyDeg p + 1 by omega, ↓reduceDIte, hc, ↓reduceIte]
          exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) (by simp) (by simp) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
        · have hs1 : Reaches p M s
              (toCfg p M (w := w) ⟨some (.polyTerm ⟨k, by omega⟩), ⟨w.length + 1, by omega⟩,
                w.length,
                fun _ => 0, List.replicate prevSum false, prevSum, [], 0,
                fun _ => [], fun _ => 0, []⟩)
              (toCfg p M (w := w) ⟨some (.polyEnter ⟨k, by omega⟩ 0), ⟨w.length + 1, by omega⟩,
                w.length,
                fun _ => 0, List.replicate prevSum false, prevSum, [], 0,
                fun _ => [], fun _ => 0, []⟩) := by
            refine Reaches.single p M ?_
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
            rw [step_toCfg p M _ _ rfl]
            simp only [transition, show k < polyDeg p + 1 by omega, ↓reduceDIte, hc, ↓reduceIte]
            exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
              (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
              (fun _ _ => rfl) (fun _ _ => by simp)
          have hs2 := phaseB_monomial_loop p M hs₁ ⟨k, by omega⟩ k 0 (by simp) (fun _ => 0)
            (fun _ h => by omega) (fun _ _ => rfl) (List.replicate prevSum false)
            (by simp; omega)
          simp only [Fin.val_zero, ↓reduceDIte, ← List.replicate_add, List.length_replicate] at hs2
          exact hs1.trans hs2
      simpa [Finset.sum_range_succ, prevSum] using hprev.trans hstep
  have hall := hloop (polyDeg p + 1) le_rfl
  rw [← heval] at hall
  have hdone : Reaches p M s
      (toCfg p M (w := w) ⟨some (.polyTerm ⟨polyDeg p + 1, by omega⟩), ⟨w.length + 1, by omega⟩,
        w.length,
        fun _ => 0, List.replicate (p.eval w.length) false, (p.eval w.length : ℕ), [], 0,
        fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .initCntFirst, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate (p.eval w.length) false, (p.eval w.length : ℕ), [], 0,
        fun _ => [], fun _ => 0, []⟩) := by
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
    rw [step_toCfg p M _ _ rfl]
    simp only [transition, lt_irrefl, ↓reduceDIte]
    exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun _ _ => rfl) (fun _ _ => by simp)
  exact hall.trans hdone

/-! #### Phase C: Initializing `cntTape` to `m + 1` copies of `false` and positioning `rTape` -/

private lemma phase_rTapeToEnd {w : List Bool} {s : ℕ}
    (rL cL : List Bool) (hr : rL.length + 1 ≤ s) (k : ℕ) (hk : k ≤ rL.length) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, (k + 1 : ℕ), cL, 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, cL, 0, fun _ => [], fun _ => 0, []⟩) := by
  induction hrem : rL.length - k generalizing k with
  | zero =>
    have hkr : k = rL.length := by omega
    subst hkr
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
    rw [step_toCfg p M _ _ rfl]
    have hsym : (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length,
      fun _ => 0,
        rL, (rL.length + 1 : ℕ), cL, 0, fun _ => [], fun _ => 0, []⟩).workTapeSymbols
        (tapeIdx p M .rTape) = none := by
      rw [workTapeSymbols_toCfg]; exact listTape_succ_length rL
    simp only [transition, hsym]
    exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
      (fun _ _ => rfl) (fun _ _ => by simp)
  | succ rem ih =>
    have hlt : k < rL.length := by omega
    have hstep : Reaches p M s
        (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, (k + 1 : ℕ), cL, 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, (k + 1 + 1 : ℕ), cL, 0, fun _ => [], fun _ => 0, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          rL, (k + 1 : ℕ), cL, 0, fun _ => [], fun _ => 0, []⟩).workTapeSymbols
          (tapeIdx p M .rTape) = some (rL[k]'hlt) := by
        rw [workTapeSymbols_toCfg]; exact listTape_at hlt
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    exact hstep.trans (ih (k + 1) (by omega) (by omega))

private lemma phaseC_initCnt {w : List Bool} {s : ℕ} (m : ℕ) (hs : m + 1 ≤ s) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some .initCntFirst, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, [], 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, List.replicate (m + 1) false, 0,
        fun _ => [], fun _ => 0, []⟩) := by
  have h1 : Reaches p M s
      (toCfg p M (w := w) ⟨some .initCntFirst, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, [], 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .initCntFirstWrite, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, [], 1, fun _ => [], fun _ => 0, []⟩) := by
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
    rw [step_toCfg p M _ _ rfl]
    exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
      (fun _ _ => rfl) (fun _ _ => by simp)
  have h2 : Reaches p M s
      (toCfg p M (w := w) ⟨some .initCntFirstWrite, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, [], 1, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, m, List.replicate 1 false, 1, fun _ => [], fun _ => 0, []⟩) := by
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
    rw [step_toCfg p M _ _ rfl]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) ?_ (by simp)
      (fun _ _ => rfl) (fun _ _ => by simp)
    simpa using listTape_update_append [] false
  have hloop : ∀ k ≤ m,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, k, List.replicate (m - k + 1) false, (m - k + 1 : ℕ),
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 0, List.replicate (m + 1) false, (m + 1 : ℕ),
          fun _ => [], fun _ => 0, []⟩) := by
    intro k hk
    induction k with
    | zero =>
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          List.replicate m false, (0 : ℕ), List.replicate (m - 0 + 1) false, (m - 0 + 1 : ℕ),
          fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .rTape) = none := by
        simp only [workTapeSymbols_toCfg, Nat.cast_zero, listTape_zero]
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ k ih =>
      have hs1 : Reaches p M s
          (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, (k + 1 : ℕ), List.replicate (m - (k + 1) + 1) false,
            (m - (k + 1) + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .initCntWrite, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, k, List.replicate (m - (k + 1) + 1) false,
            (m - k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
            List.replicate m false, (k + 1 : ℕ), List.replicate (m - (k + 1) + 1) false,
            (m - (k + 1) + 1 : ℕ), fun _ => [], fun _ => 0, []⟩).workTapeSymbols
            (tapeIdx p M .rTape) = some false := by
          rw [workTapeSymbols_toCfg]
          have hl : k < (List.replicate m false).length := by simp; omega
          rw [listTape_at hl]; simp
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast])
          rfl (by simp [SignType.cast]; omega)
          (fun _ _ => rfl) (fun _ _ => by simp)
      have hs2 : Reaches p M s
          (toCfg p M (w := w) ⟨some .initCntWrite, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, k, List.replicate (m - (k + 1) + 1) false,
            (m - k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .initCntLoop, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, k, List.replicate (m - k + 1) false,
            (m - k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) ?_ (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
        have hlen : (List.replicate (m - (k + 1) + 1) false).length + 1 = m - k + 1 := by
          simp; omega
        have happ : List.replicate (m - (k + 1) + 1) false ++ [false] =
            List.replicate (m - k + 1) false := by
          rw [← List.replicate_succ']
          congr 1; omega
        rw [← happ, ← listTape_update_append, hlen]
      exact (hs1.trans hs2).trans (ih (by omega))
  have hrew : ∀ k ≤ m + 1,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 0, List.replicate (m + 1) false, k,
          fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 1, List.replicate (m + 1) false, 0,
          fun _ => [], fun _ => 0, []⟩) := by
    intro k hk
    induction k with
    | zero =>
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          List.replicate m false, 0, List.replicate (m + 1) false, (0 : ℕ),
          fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .cntTape) = none := by
        simp only [workTapeSymbols_toCfg, Nat.cast_zero, listTape_zero]
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ k ih =>
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, List.replicate (m + 1) false, (k + 1 : ℕ),
            fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, List.replicate (m + 1) false, k,
            fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .initCntRewind, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, List.replicate m false, 0, List.replicate (m + 1) false, (k + 1 : ℕ),
            fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .cntTape) = some false := by
          rw [workTapeSymbols_toCfg]
          have hl : k < (List.replicate (m + 1) false).length := by simp; omega
          rw [listTape_at hl]; simp
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
          (fun _ _ => rfl) (fun _ _ => by simp)
      exact hstep.trans (ih (by omega))
  have h3 := hloop m le_rfl
  simp only [Nat.sub_self, zero_add] at h3
  have h4 := hrew (m + 1) le_rfl
  have h5 := phase_rTapeToEnd p M (w := w) (s := s)
    (List.replicate m false) (List.replicate (m + 1) false)
    (by simp; omega) 0 (by simp)
  simpa using (((h1.trans h2).trans h3).trans h4).trans h5

/-! #### Phase D.1: Loading `PairEnc (w, r)` onto stack `k₀` -/

private lemma phaseD_load {w : List Bool} {s : ℕ} (rL cL : List Bool)
    (hs_r : rL.length + 1 ≤ s)
    (hs_stk : (PairEnc (w, rL)).length ≤ s) :
      Reaches p M s
      (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some (.sim ⟨M.tm.m M.tm.main, main_mem_allStmts M _⟩ M.tm.initialState),
        ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
        Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
        Function.update (fun _ => 0) M.tm.k₀ ((PairEnc (w, rL)).length : ℤ), []⟩) := by
  have hs_pair : 6 * w.length + 1 + 3 * rL.length ≤ s := by
    rw [length_pairEnc] at hs_stk; exact hs_stk
  -- Helper: one `loadRStep` push onto `k₀`
  have hloadRStep_lt : ∀ (b : Bool) (i : Fin 3) (hi : i.val < 2) (rPos : ℤ)
      (hrPos : 0 ≤ rPos ∧ rPos ≤ s) (L : List (M.tm.Γ M.tm.k₀)) (hL : L.length + 2 ≤ s),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.loadRStep b i), ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rPos, cL, 0, Function.update (fun _ => []) M.tm.k₀ L,
          Function.update (fun _ => 0) M.tm.k₀ ((L.length + 1 : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some (.loadRStep b ⟨i.val + 1, by omega⟩), ⟨w.length + 1, by omega⟩,
          w.length, fun _ => 0, rL, rPos, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun (loadRBit b i) :: L),
          Function.update (fun _ => 0) M.tm.k₀ (((M.inputAlphabet.invFun (loadRBit b i) :: L).length
            + 1 : ℕ) : ℤ), []⟩) := by
    intro b i hi rPos hrPos L hL
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) hrPos (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
      (headsInWindow_toCfg p M (fun _ => by omega) hrPos (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
    rw [step_toCfg p M _ _ rfl]
    simp only [transition, hi, ↓reduceDIte]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun kk a => ?_) (fun kk a => ?_)
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk
        simp only [↓reduceDIte, Function.update_self]
        have := stkTape_update_push M L (M.inputAlphabet.invFun (loadRBit b i)) a.1
        by_cases ha : a.1 = M.inputAlphabet.symm (loadRBit b i) <;> simpa [ha] using this
      · simp [hkk]
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk; simp [SignType.cast]
      · simp [hkk]
  have hloadRStep_end : ∀ (b : Bool) (rPos : ℤ) (hrPos : 0 ≤ rPos ∧ rPos ≤ s)
      (L : List (M.tm.Γ M.tm.k₀)) (hL : L.length + 1 ≤ s),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.loadRStep b ⟨2, by omega⟩), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rPos, cL, 0, Function.update (fun _ => []) M.tm.k₀ L,
          Function.update (fun _ => 0) M.tm.k₀ ((L.length + 1 : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rPos, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun true :: L),
          Function.update (fun _ => 0) M.tm.k₀
            (((M.inputAlphabet.invFun true :: L).length : ℕ) : ℤ),
          []⟩) := by
    intro b rPos hrPos L hL
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) hrPos (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
      (headsInWindow_toCfg p M (fun _ => by omega) hrPos (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
    rw [step_toCfg p M _ _ rfl]
    simp only [transition, lt_irrefl, ↓reduceDIte, loadRBit]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun kk a => ?_) (fun kk a => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk
          simp only [Function.update_self, List.length_cons]
          by_cases ha : a.1 = M.inputAlphabet.symm true <;> simp [ha]
        · simp [hkk])
    by_cases hkk : kk = M.tm.k₀
    · subst hkk
      simp only [↓reduceDIte, Function.update_self]
      have := stkTape_update_push M L (M.inputAlphabet.invFun true) a.1
      by_cases ha : a.1 = M.inputAlphabet.symm true <;> simpa [ha] using this
    · simp [hkk]
  -- Step 1: push `bitEncode rL` from right to left onto `k₀`
  have hloadR : ∀ k ≤ rL.length,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, k, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode
            (rL.drop k)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ ((bitEncode (rL.drop k)).length : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, 1, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩) := by
    intro k hk
    induction k with
    | zero =>
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp [length_bitEncode_list_bool]; omega
          · simp [hkk]))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp [length_bitEncode_list_bool]; omega
          · simp [hkk]))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, (0 : ℕ), cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode
            (rL.drop 0)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ ((bitEncode (rL.drop 0)).length : ℤ),
          []⟩).workTapeSymbols (tapeIdx p M .rTape) = none := by
        simp only [workTapeSymbols_toCfg, Nat.cast_zero, listTape_zero]
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
        (fun _ _ => by simp) (fun _ _ => by simp)
    | succ k ih =>
      have hlt : k < rL.length := by omega
      have hdrop : rL.drop k = rL[k]'hlt :: rL.drop (k + 1) := List.drop_eq_getElem_cons hlt
      set L0 := (bitEncode (rL.drop (k + 1))).map M.inputAlphabet.invFun
      have hL0_len : L0.length = (bitEncode (rL.drop (k + 1))).length := by simp [L0]
      have hL0_le : L0.length + 3 ≤ s := by
        rw [hL0_len, length_bitEncode_list_bool, List.length_drop]; omega
      have hs1 : Reaches p M s
          (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rL, (k + 1 : ℕ), cL, 0, Function.update (fun _ => []) M.tm.k₀ L0,
            Function.update (fun _ => 0) M.tm.k₀ (L0.length : ℤ), []⟩)
          (toCfg p M (w := w) ⟨some (.loadRStep (rL[k]'hlt) 0), ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, rL, k, cL, 0, Function.update (fun _ => []) M.tm.k₀ L0,
            Function.update (fun _ => 0) M.tm.k₀ ((L0.length + 1 : ℕ) : ℤ), []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp; omega
            · simp [hkk]))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp; omega
            · simp [hkk]))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
            rL, (k + 1 : ℕ), cL, 0, Function.update (fun _ => []) M.tm.k₀ L0,
            Function.update (fun _ => 0) M.tm.k₀ (L0.length : ℤ), []⟩).workTapeSymbols
            (tapeIdx p M .rTape) = some (rL[k]'hlt) := by
          rw [workTapeSymbols_toCfg]; exact listTape_at hlt
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
          (fun kk _ => by by_cases hkk : kk = M.tm.k₀ <;> simp [hkk])
          (fun kk _ => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp [SignType.cast]
            · simp [hkk])
      have hs2 := hloadRStep_lt (rL[k]'hlt) ⟨0,
        by omega⟩ (by dsimp; omega) k (by omega) L0 (by omega)
      have hs3 := hloadRStep_lt (rL[k]'hlt) ⟨1, by omega⟩ (by dsimp; omega) k (by omega)
        (M.inputAlphabet.invFun false :: L0)
        (by rw [List.length_cons, hL0_len]; rw [hL0_len] at hL0_le; omega)
      have hs4 := hloadRStep_end (rL[k]'hlt) k (by omega)
        (M.inputAlphabet.invFun (rL[k]'hlt) :: M.inputAlphabet.invFun false :: L0)
        (by rw [List.length_cons, List.length_cons, hL0_len]; rw [hL0_len] at hL0_le; omega)
      have hL3 : M.inputAlphabet.invFun true :: M.inputAlphabet.invFun (rL[k]'hlt) ::
          M.inputAlphabet.invFun false :: L0 =
          (bitEncode (rL.drop k)).map M.inputAlphabet.invFun := by
        simp only [L0, hdrop, bitEncode_list_bool_cons, List.map_cons]
      have hL3_len : (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun (rL[k]'hlt) ::
          M.inputAlphabet.invFun false :: L0).length = (bitEncode (rL.drop k)).length := by
        rw [hL3, List.length_map]
      have hs1234 := ((hs1.trans hs2).trans hs3).trans hs4
      rw [hL3_len, hL3] at hs1234
      simpa [hL0_len] using hs1234.trans (ih (by omega))
  have hstep1 := hloadR rL.length le_rfl
  have hbe0 : bitEncode ([] : List Bool) = [] := rfl
  simp only [List.drop_length, hbe0, List.map_nil, List.length_nil, Nat.cast_zero,
    Function.update_eq_self] at hstep1
  -- Step 2: restore `rTape` to `rL.length` and move `stk k₀` to `(bitEncode rL).length + 1`
  have hrestoreR : ∀ k ≤ rL.length,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, (k + 1 : ℕ), cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some .loadDelimitFalse, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ (((bitEncode rL).length + 1 : ℕ) : ℤ), []⟩) := by
    intro k hk
    induction hrem : rL.length - k generalizing k with
    | zero =>
      have hkr : k = rL.length := by omega
      subst hkr
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp [length_bitEncode_list_bool]; omega
          · simp [hkk]))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp [length_bitEncode_list_bool]; omega
          · simp [hkk]))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          rL, (rL.length + 1 : ℕ), cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩).workTapeSymbols
          (tapeIdx p M .rTape) = none := by
        rw [workTapeSymbols_toCfg]; exact listTape_succ_length rL
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
        (fun kk _ => by by_cases hkk : kk = M.tm.k₀ <;> simp [hkk])
        (fun kk _ => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp [SignType.cast]
          · simp [hkk])
    | succ rem ih =>
      have hlt : k < rL.length := by omega
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rL, (k + 1 : ℕ), cL, 0,
            Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
            Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩)
          (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rL, (k + 1 + 1 : ℕ), cL, 0,
            Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
            Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp [length_bitEncode_list_bool]; omega
            · simp [hkk]))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp [length_bitEncode_list_bool]; omega
            · simp [hkk]))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .loadRRestore, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
            rL, (k + 1 : ℕ), cL, 0,
            Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
            Function.update (fun _ => 0) M.tm.k₀ ((bitEncode rL).length : ℤ), []⟩).workTapeSymbols
            (tapeIdx p M .rTape) = some (rL[k]'hlt) := by
          rw [workTapeSymbols_toCfg]; exact listTape_at hlt
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp [SignType.cast]) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
      exact hstep.trans (ih (k + 1) (by omega) (by omega))
  have hstep2 := hrestoreR 0 (Nat.zero_le _)
  -- Step 3: push terminating `false` of `delimit (bitEncode w)`
  have hstep3 : Reaches p M s
      (toCfg p M (w := w) ⟨some .loadDelimitFalse, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, cL, 0,
        Function.update (fun _ => []) M.tm.k₀ ((bitEncode rL).map M.inputAlphabet.invFun),
        Function.update (fun _ => 0) M.tm.k₀ (((bitEncode rL).length + 1 : ℕ) : ℤ), []⟩)
      (toCfg p M (w := w) ⟨some .loadX, ⟨w.length, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, cL, 0,
        Function.update (fun _ => []) M.tm.k₀ ((PairEnc ([], rL)).map M.inputAlphabet.invFun),
        Function.update (fun _ => 0) M.tm.k₀ (((PairEnc ([], rL)).length : ℕ) : ℤ), []⟩) := by
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp [length_bitEncode_list_bool]; omega
        · simp [hkk]))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp [length_pairEnc]; omega
        · simp [hkk]))
    rw [step_toCfg p M _ _ rfl]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl ?_ (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun kk a => ?_) (fun kk a => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp [length_pairEnc, length_bitEncode_list_bool]; split_ifs <;> simp <;> omega
        · simp [hkk])
    · exact (moveInputPos_neg_of_ne_left ⟨w.length + 1, by omega⟩ (by simp [Fin.ext_iff])).symm
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk
        have hpe0 : PairEnc ([], rL) = false :: bitEncode rL := rfl
        simp only [↓reduceDIte, Function.update_self, hpe0, List.map_cons]
        have hlen : ((bitEncode rL).map M.inputAlphabet.invFun).length + 1 =
            (bitEncode rL).length + 1 := by simp
        rw [← hlen]
        have := stkTape_update_push M ((bitEncode rL).map M.inputAlphabet.invFun)
          (M.inputAlphabet.invFun false) a.1
        by_cases ha : a.1 = M.inputAlphabet.symm false <;> simpa [ha] using this
      · simp [hkk]
  -- Helper: one `loadXStep` push onto `k₀`
  have hloadXStep_lt : ∀ (b : Bool) (i : Fin 6) (hi : i.val < 5) (inP : Fin (w.length + 2))
      (L : List (M.tm.Γ M.tm.k₀)) (hL : L.length + 2 ≤ s),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.loadXStep b i), inP, w.length, fun _ => 0,
          rL, rL.length, cL, 0, Function.update (fun _ => []) M.tm.k₀ L,
          Function.update (fun _ => 0) M.tm.k₀ ((L.length + 1 : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some (.loadXStep b ⟨i.val + 1, by omega⟩), inP, w.length, fun _ => 0,
          rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun (loadXBitVal b i) :: L),
          Function.update (fun _ => 0) M.tm.k₀ (((M.inputAlphabet.invFun
            (loadXBitVal b i) :: L).length
            + 1 : ℕ) : ℤ), []⟩) := by
    intro b i hi inP L hL
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
    rw [step_toCfg p M _ _ rfl]
    simp only [transition, hi, ↓reduceDIte]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun kk a => ?_) (fun kk a => ?_)
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk
        simp only [↓reduceDIte, Function.update_self]
        have := stkTape_update_push M L (M.inputAlphabet.invFun (loadXBitVal b i)) a.1
        by_cases ha : a.1 = M.inputAlphabet.symm (loadXBitVal b i) <;> simpa [ha] using this
      · simp [hkk]
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk; simp [SignType.cast]
      · simp [hkk]
  have hloadXStep_end : ∀ (b : Bool) (k : ℕ) (hk : k < w.length)
      (L : List (M.tm.Γ M.tm.k₀)) (hL : L.length + 1 ≤ s),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.loadXStep b ⟨5, by omega⟩), ⟨k + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, Function.update (fun _ => []) M.tm.k₀ L,
          Function.update (fun _ => 0) M.tm.k₀ ((L.length + 1 : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some .loadX, ⟨k, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun true :: L),
          Function.update (fun _ => 0) M.tm.k₀
            (((M.inputAlphabet.invFun true :: L).length : ℕ) : ℤ),
          []⟩) := by
    intro b k hk L hL
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk; simp; omega
        · simp [hkk]))
    rw [step_toCfg p M _ _ rfl]
    simp only [transition, lt_irrefl, ↓reduceDIte, loadXBitVal]
    refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl ?_ (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun kk a => ?_) (fun kk a => by
        by_cases hkk : kk = M.tm.k₀
        · subst hkk
          simp only [Function.update_self, List.length_cons]
          by_cases ha : a.1 = M.inputAlphabet.symm true <;> simp [ha]
        · simp [hkk])
    · exact (moveInputPos_neg_of_ne_left ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff])).symm
    · by_cases hkk : kk = M.tm.k₀
      · subst hkk
        simp only [↓reduceDIte, Function.update_self]
        have := stkTape_update_push M L (M.inputAlphabet.invFun true) a.1
        by_cases ha : a.1 = M.inputAlphabet.symm true <;> simpa [ha] using this
      · simp [hkk]
  -- Step 4: push `delimit (bitEncode w)` from right to left (6 bits per bit of `w`)
  have hloadX : ∀ k, (hk : k ≤ w.length) →
      Reaches p M s
        (toCfg p M (w := w) ⟨some .loadX, ⟨k, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀
            ((PairEnc (w.drop k, rL)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w.drop k, rL)).length : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some .restoreInput, ⟨1, by omega⟩, w.length, fun _ => 0, rL,
          rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w, rL)).length : ℕ) : ℤ), []⟩) := by
    intro k hk
    induction k with
    | zero =>
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp only [Function.update_self, List.drop_zero]; omega
          · simp [hkk]))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp only [Function.update_self]; omega
          · simp [hkk]))
      rw [step_toCfg p M _ _ rfl, inputSymbol_left p M _ rfl]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl ?_ (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => by simp) (fun _ _ => by simp)
      exact (moveInputPos_pos_of_ne_right ⟨0, by omega⟩ (by dsimp; omega)).symm
    | succ k ih =>
      have hlt : k < w.length := by omega
      have hdrop : w.drop k = w[k]'hlt :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
      set L0 := (PairEnc (w.drop (k + 1), rL)).map M.inputAlphabet.invFun
      have hL0_len : L0.length = (PairEnc (w.drop (k + 1), rL)).length := by simp [L0]
      have hL0_le : L0.length + 6 ≤ s := by
        rw [hL0_len, length_pairEnc, List.length_drop]; omega
      have hs0 : Reaches p M s
          (toCfg p M (w := w) ⟨some .loadX, ⟨k + 1, by omega⟩, w.length, fun _ => 0, rL,
            rL.length, cL, 0,
            Function.update (fun _ => []) M.tm.k₀ L0,
            Function.update (fun _ => 0) M.tm.k₀ (L0.length : ℤ), []⟩)
          (toCfg p M (w := w) ⟨some (.loadXStep (w[k]'hlt) 0), ⟨k + 1, by omega⟩, w.length,
            fun _ => 0,
            rL, rL.length, cL, 0, Function.update (fun _ => []) M.tm.k₀ L0,
            Function.update (fun _ => 0) M.tm.k₀ ((L0.length + 1 : ℕ) : ℤ), []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp; omega
            · simp [hkk]))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp; omega
            · simp [hkk]))
        rw [step_toCfg p M _ _ rfl, inputSymbol_at p M _ k hlt rfl]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun kk _ => by by_cases hkk : kk = M.tm.k₀ <;> simp [hkk])
          (fun kk _ => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp [SignType.cast]
            · simp [hkk])
      have hs1 := hloadXStep_lt (w[k]'hlt) ⟨0, by omega⟩ (by dsimp; omega) ⟨k + 1, by omega⟩ L0
        (by omega)
      have hs2 := hloadXStep_lt (w[k]'hlt) ⟨1, by omega⟩ (by dsimp; omega) ⟨k + 1, by omega⟩
        (M.inputAlphabet.invFun false :: L0)
        (by rw [List.length_cons, hL0_len]; rw [hL0_len] at hL0_le; omega)
      have hs3 := hloadXStep_lt (w[k]'hlt) ⟨2, by omega⟩ (by dsimp; omega) ⟨k + 1, by omega⟩
        (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: L0)
        (by simp only [List.length_cons]; rw [hL0_len] at hL0_le ⊢; omega)
      have hs4 := hloadXStep_lt (w[k]'hlt) ⟨3, by omega⟩ (by dsimp; omega) ⟨k + 1, by omega⟩
        (M.inputAlphabet.invFun (w[k]'hlt) :: M.inputAlphabet.invFun true ::
          M.inputAlphabet.invFun false :: L0)
        (by simp only [List.length_cons]; rw [hL0_len] at hL0_le ⊢; omega)
      have hs5 := hloadXStep_lt (w[k]'hlt) ⟨4, by omega⟩ (by dsimp; omega) ⟨k + 1, by omega⟩
        (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun (w[k]'hlt) ::
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: L0)
        (by simp only [List.length_cons]; rw [hL0_len] at hL0_le ⊢; omega)
      have hs6 := hloadXStep_end (w[k]'hlt) k hlt
        (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true ::
          M.inputAlphabet.invFun (w[k]'hlt) :: M.inputAlphabet.invFun true ::
          M.inputAlphabet.invFun false :: L0)
        (by simp only [List.length_cons]; rw [hL0_len] at hL0_le ⊢; omega)
      have hL6 : M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true ::
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun (w[k]'hlt) ::
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: L0 =
          (PairEnc (w.drop k, rL)).map M.inputAlphabet.invFun := by
        simp only [L0, pairEnc_eq, hdrop, delimit_bitEncode_cons, List.cons_append, List.map_cons]
      have hL6_len : (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true ::
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun (w[k]'hlt) ::
          M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: L0).length =
          (PairEnc (w.drop k, rL)).length := by
        rw [hL6, List.length_map]
      have hcall := (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
      rw [hL6_len, hL6] at hcall
      simpa [hL0_len] using hcall.trans (ih (by omega))
  have hstep4 := hloadX w.length le_rfl
  simp only [List.drop_length] at hstep4
  -- Step 5: restore `inputPos` from `1` to `w.length + 1`
  have hrestIn : ∀ k, (hk : k ≤ w.length) →
      Reaches p M s
        (toCfg p M (w := w) ⟨some .restoreInput, ⟨k + 1, by omega⟩, w.length, fun _ => 0, rL,
          rL.length,
          cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w, rL)).length : ℕ) : ℤ), []⟩)
        (toCfg p M (w := w) ⟨some (.sim ⟨M.tm.m M.tm.main,
          main_mem_allStmts M _⟩ M.tm.initialState),
          ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
          Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w, rL)).length : ℕ) : ℤ), []⟩) := by
    intro k hk
    induction hrem : w.length - k generalizing k with
    | zero =>
      have hkw : k = w.length := by omega
      subst hkw
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp only [Function.update_self]; omega
          · simp [hkk]))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
          by_cases hkk : kk = M.tm.k₀
          · subst hkk; simp only [Function.update_self]; omega
          · simp [hkk]))
      rw [step_toCfg p M _ _ rfl, inputSymbol_right p M _ rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ih =>
      have hlt : k < w.length := by omega
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some .restoreInput, ⟨k + 1, by omega⟩, w.length, fun _ => 0, rL,
            rL.length,
            cL, 0,
            Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
            Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w, rL)).length : ℕ) : ℤ), []⟩)
          (toCfg p M (w := w) ⟨some .restoreInput, ⟨k + 2, by omega⟩, w.length, fun _ => 0, rL,
            rL.length,
            cL, 0,
            Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
            Function.update (fun _ => 0) M.tm.k₀ (((PairEnc (w, rL)).length : ℕ) : ℤ), []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp only [Function.update_self]; omega
            · simp [hkk]))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun kk => by
            by_cases hkk : kk = M.tm.k₀
            · subst hkk; simp only [Function.update_self]; omega
            · simp [hkk]))
        rw [step_toCfg p M _ _ rfl, inputSymbol_at p M _ k hlt rfl]
        refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl ?_ (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
        exact (moveInputPos_pos_of_ne_right ⟨k + 1, by omega⟩ (by dsimp; omega)).symm
      exact hstep.trans (ih (k + 1) (by omega) (by omega))
  exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans (hrestIn 0 (Nat.zero_le _))

/-! #### Phase D.2: Simulating `M.tm` step-by-step -/

private lemma phaseD_simStepAux {w : List Bool} {s : ℕ} (rL cL : List Bool)
    (hr : rL.length ≤ s) :
      ∀ (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hq : q ∈ allStmts M)
      (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      StkInReach M S →
      (∀ k, (S k).length + stmtPushBound M q ≤ s) →
      let res := TM2.stepAux q v S
      match res.l with
      | some l' =>
        Reaches p M s
          (toCfg p M (w := w) ⟨some (.sim ⟨q, hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0,
            rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
          (toCfg p M (w := w) ⟨some (.sim ⟨M.tm.m l', main_mem_allStmts M l'⟩ res.var),
            ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
            res.stk, fun k => (res.stk k).length, []⟩)
      | none =>
        ∃ hhalt : TM2.Stmt.halt ∈ allStmts M,
          Reaches p M s
            (toCfg p M (w := w) ⟨some (.sim ⟨q, hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
              fun _ => 0,
              rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
            (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ res.var),
              ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
              res.stk, fun k => (res.stk k).length, []⟩) := by
  intro q
  induction q with
  | push k₀ f q' ih =>
    intro hq v S hS hbound
    have hq' : q' ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hfv : f v ∈ reachSyms M k₀ := mem_reachSyms_push M hq v
    let S' := Function.update S k₀ (f v :: S k₀)
    have hS' : StkInReach M S' := by
      intro k a ha
      by_cases hk : k = k₀
      · subst hk; simp only [S', Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hfv
        · exact hS k a ha
      · simp only [S', Function.update_of_ne hk] at ha; exact hS k a ha
    have hbound' : ∀ k, (S' k).length + stmtPushBound M q' ≤ s := by
      intro k
      have hk := hbound k
      by_cases hkk : k = k₀
      · subst hkk; simp only [S', Function.update_self, List.length_cons, stmtPushBound] at hk ⊢
        omega
      · simp only [S', Function.update_of_ne hkk, stmtPushBound] at hk ⊢; omega
    have hs1 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.sim ⟨.push k₀ f q', hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
        (toCfg p M (w := w) ⟨some (.simPush k₀ ⟨f v, hfv⟩ ⟨q', hq'⟩ v), ⟨w.length + 1, by omega⟩,
          w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S' k).length, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound' k; omega))
      rw [step_toCfg p M _ _ rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun k _ => by by_cases hk : k = k₀ <;> simp [hk])
        (fun k _ => by
          by_cases hk : k = k₀
          · subst hk; simp [S', SignType.cast]
          · simp [S', hk])
    have hs2 : Reaches p M s
        (toCfg p M (w := w) ⟨some (.simPush k₀ ⟨f v, hfv⟩ ⟨q', hq'⟩ v), ⟨w.length + 1, by omega⟩,
          w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S' k).length, []⟩)
        (toCfg p M (w := w) ⟨some (.sim ⟨q', hq'⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S', fun k => (S' k).length, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound' k; omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound' k; omega))
      rw [step_toCfg p M _ _ rfl]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun k a => ?_) (fun k a => by by_cases hk : k = k₀ <;> simp [hk]; split_ifs <;> simp)
      by_cases hk : k = k₀
      · subst hk
        simp only [↓reduceDIte, S', Function.update_self, List.length_cons]
        have := stkTape_update_push M (S k) (f v) a.1
        by_cases ha : a.1 = f v <;> simpa [ha] using this
      · simp [S', hk]
    have hrest := ih hq' v S' hS' hbound'
    simp only [TM2.stepAux]
    cases hres : (TM2.stepAux q' v S').l with
    | some l' =>
      simp only [hres] at hrest
      exact (hs1.trans hs2).trans hrest
    | none =>
      simp only [hres] at hrest
      obtain ⟨hhalt, hpath⟩ := hrest
      exact ⟨hhalt, (hs1.trans hs2).trans hpath⟩
  | peek k₀ f q' ih =>
    intro hq v S hS hbound
    have hq' : q' ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hstep : Reaches p M s
        (toCfg p M (w := w) ⟨some (.sim ⟨.peek k₀ f q', hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
        (toCfg p M (w := w) ⟨some (.sim ⟨q', hq'⟩ (f v (S k₀).head?)), ⟨w.length + 1, by omega⟩,
          w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
      rw [step_toCfg p M _ _ rfl]
      have hread : readStkSym p M (toCfg p M (w := w) ⟨some (.sim ⟨.peek k₀ f q', hq⟩ v),
          ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
          S, fun k => (S k).length, []⟩).workTapeSymbols k₀ = (S k₀).head? :=
        readStkSym_stkTape p M (S k₀) (hS k₀) _ fun a => workTapeSymbols_toCfg p M _ (.stk k₀ a)
      simp only [transition, hread]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have hrest := ih hq' (f v (S k₀).head?) S hS hbound
    simp only [TM2.stepAux]
    cases hres : (TM2.stepAux q' (f v (S k₀).head?) S).l with
    | some l' =>
      simp only [hres] at hrest
      exact hstep.trans hrest
    | none =>
      simp only [hres] at hrest
      obtain ⟨hhalt, hpath⟩ := hrest
      exact ⟨hhalt, hstep.trans hpath⟩
  | pop k₀ f q' ih =>
    intro hq v S hS hbound
    have hq' : q' ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    let S' := Function.update S k₀ (S k₀).tail
    have hS' : StkInReach M S' := by
      intro k a ha
      by_cases hk : k = k₀
      · subst hk; simp only [S', Function.update_self] at ha
        exact hS k a (List.mem_of_mem_tail ha)
      · simp only [S', Function.update_of_ne hk] at ha; exact hS k a ha
    have hbound' : ∀ k, (S' k).length + stmtPushBound M q' ≤ s := by
      intro k
      have hk := hbound k
      by_cases hkk : k = k₀
      · subst hkk; simp only [S', Function.update_self, List.length_tail, stmtPushBound] at hk ⊢
        omega
      · simp only [S', Function.update_of_ne hkk, stmtPushBound] at hk ⊢; omega
    have hstep : Reaches p M s
        (toCfg p M (w := w) ⟨some (.sim ⟨.pop k₀ f q', hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
        (toCfg p M (w := w) ⟨some (.sim ⟨q', hq'⟩ (f v (S k₀).head?)), ⟨w.length + 1, by omega⟩,
          w.length,
          fun _ => 0, rL, rL.length, cL, 0, S', fun k => (S' k).length, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound' k; omega))
      rw [step_toCfg p M _ _ rfl]
      have hread : readStkSym p M (toCfg p M (w := w) ⟨some (.sim ⟨.pop k₀ f q', hq⟩ v),
          ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
          S, fun k => (S k).length, []⟩).workTapeSymbols k₀ = (S k₀).head? :=
        readStkSym_stkTape p M (S k₀) (hS k₀) _ fun a => workTapeSymbols_toCfg p M _ (.stk k₀ a)
      simp only [transition, hread]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun k a => ?_) (fun k a => ?_)
      · by_cases hk : k = k₀
        · subst hk
          cases hSk : S k with
          | nil => simp [S', hSk]
          | cons x t =>
            simp only [S', Function.update_self, hSk, List.head?_cons, Option.isSome_some,
              and_self, ↓reduceIte, List.tail_cons]
            exact stkTape_update_pop M x t a.1
        · simp [S', hk]
      · by_cases hk : k = k₀
        · subst hk
          cases hSk : S k with
          | nil => simp [S', hSk]
          | cons x t => simp [S', hSk, SignType.cast]
        · simp [S', hk]
    have hrest := ih hq' (f v (S k₀).head?) S' hS' hbound'
    simp only [TM2.stepAux]
    cases hres : (TM2.stepAux q' (f v (S k₀).head?) S').l with
    | some l' =>
      simp only [hres] at hrest
      exact hstep.trans hrest
    | none =>
      simp only [hres] at hrest
      obtain ⟨hhalt, hpath⟩ := hrest
      exact ⟨hhalt, hstep.trans hpath⟩
  | load a q' ih =>
    intro hq v S hS hbound
    have hq' : q' ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hstep : Reaches p M s
        (toCfg p M (w := w) ⟨some (.sim ⟨.load a q', hq⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
        (toCfg p M (w := w) ⟨some (.sim ⟨q', hq'⟩ (a v)), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩) := by
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
          (fun k => by have := hbound k; omega))
      rw [step_toCfg p M _ _ rfl]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    have hrest := ih hq' (a v) S hS hbound
    simp only [TM2.stepAux]
    cases hres : (TM2.stepAux q' (a v) S).l with
    | some l' =>
      simp only [hres] at hrest
      exact hstep.trans hrest
    | none =>
      simp only [hres] at hrest
      obtain ⟨hhalt, hpath⟩ := hrest
      exact ⟨hhalt, hstep.trans hpath⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hq v S hS hbound
    have hq₁ : q₁ ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    have hq₂ : q₂ ∈ allStmts M :=
      child_mem_allStmts M hq (by simp [subStmts, self_mem_subStmts])
    cases hfv : f v
    · have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some (.sim ⟨.branch f q₁ q₂, hq⟩ v), ⟨w.length + 1, by omega⟩,
            w.length,
            fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
          (toCfg p M (w := w) ⟨some (.sim ⟨q₂, hq₂⟩ v), ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
            (fun k => by have := hbound k; omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
            (fun k => by have := hbound k; omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hfv, Bool.false_eq_true, ↓reduceIte]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
      have hrest := ih₂ hq₂ v S hS (fun k => by
        have := hbound k; simp only [stmtPushBound] at this; omega)
      simp only [TM2.stepAux, hfv, Bool.cond_false]
      cases hres : (TM2.stepAux q₂ v S).l with
      | some l' => simp only [hres] at hrest; exact hstep.trans hrest
      | none => simp only [hres] at hrest; obtain ⟨hhalt, hpath⟩ := hrest; exact ⟨hhalt,
        hstep.trans hpath⟩
    · have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some (.sim ⟨.branch f q₁ q₂, hq⟩ v), ⟨w.length + 1, by omega⟩,
            w.length,
            fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩)
          (toCfg p M (w := w) ⟨some (.sim ⟨q₁, hq₁⟩ v), ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, rL, rL.length, cL, 0, S, fun k => (S k).length, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
            (fun k => by have := hbound k; omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
            (fun k => by have := hbound k; omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hfv, ↓reduceIte]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
          (fun _ _ => rfl) (fun _ _ => by simp)
      have hrest := ih₁ hq₁ v S hS (fun k => by
        have := hbound k; simp only [stmtPushBound] at this; omega)
      simp only [TM2.stepAux, hfv, Bool.cond_true]
      cases hres : (TM2.stepAux q₁ v S).l with
      | some l' => simp only [hres] at hrest; exact hstep.trans hrest
      | none => simp only [hres] at hrest; obtain ⟨hhalt, hpath⟩ := hrest; exact ⟨hhalt,
        hstep.trans hpath⟩
  | goto f =>
    intro hq v S hS hbound
    simp only [TM2.stepAux]
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
        (fun k => by have := hbound k; omega))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
        (fun k => by have := hbound k; omega))
    rw [step_toCfg p M _ _ rfl]
    exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
      (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
      (fun _ _ => rfl) (fun _ _ => by simp)
  | halt =>
    intro hq v S hS hbound
    simp only [TM2.stepAux]
    exact ⟨hq, Reaches.refl p M (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
      (fun k => by have := hbound k; omega))⟩

private lemma eval_in_steps_sim {w : List Bool} {s : ℕ} (rL cL : List Bool)
    (hr : rL.length ≤ s) (hcnt : 1 ≤ s) :
      ∀ (steps : ℕ) (cfg : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) (outB : Bool),
      StkInReach M cfg.stk →
      (∀ k, (cfg.stk k).length + steps * maxPush M ≤ s) →
      Nat.iterate (Option.bind · (TM2.step M.tm.m)) steps (some cfg) =
        some ⟨none, M.tm.initialState,
          Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun outB]⟩ →
      match cfg.l with
      | some l =>
        Reaches p M s
          (toCfg p M (w := w) ⟨some (.sim ⟨M.tm.m l, main_mem_allStmts M l⟩ cfg.var),
            ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
            cfg.stk, fun k => (cfg.stk k).length, []⟩)
          (toCfg p M (w := w) ⟨some (if outB then .incCnt else .incR),
            ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL,
            if outB then 1 else 0, fun _ => [], fun _ => 0, []⟩)
      | none =>
        ∀ (hhalt : TM2.Stmt.halt ∈ allStmts M),
          Reaches p M s
            (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ cfg.var),
              ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
              cfg.stk, fun k => (cfg.stk k).length, []⟩)
            (toCfg p M (w := w) ⟨some (if outB then .incCnt else .incR),
              ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL,
              if outB then 1 else 0, fun _ => [], fun _ => 0, []⟩) := by
  let _ := M.tm.ΛFin
  have hhalt_step : ∀ (hhalt : TM2.Stmt.halt ∈ allStmts M) (v : M.tm.σ) (outB : Bool),
      Reaches p M s
        (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
          rL, rL.length, cL, 0,
          Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun outB],
          fun k => (Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun outB] k).length,
          []⟩)
        (toCfg p M (w := w) ⟨some (if outB then .incCnt else .incR),
          ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL,
          if outB then 1 else 0, fun _ => [], fun _ => 0, []⟩) := by
    intro hhalt v outB
    set S_out : ∀ k, List (M.tm.Γ k) :=
      Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun outB]
    change Reaches p M s
      (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ v), ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0, rL, rL.length, cL, 0, S_out, fun k => (S_out k).length, []⟩) _
    have hS_out_reach : StkInReach M S_out := by
      intro k a ha
      by_cases hk : k = M.tm.k₁
      · subst hk; simp only [S_out, Function.update_self, List.mem_singleton] at ha
        subst ha; exact mem_reachSyms_k₁ M _
      · simp [S_out, hk] at ha
    refine Reaches.single p M ?_
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun k => by
        by_cases hk : k = M.tm.k₁
        · subst hk; simp [S_out]; omega
        · simp [S_out, hk]))
      (headsInWindow_toCfg p M (fun _ => by omega) (by omega)
        (by
          cases outB
          · simp
          · simp; omega)
        (fun _ => by omega))
    rw [step_toCfg p M _ _ rfl]
    have hread : readStkSym p M (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ v),
        ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
        S_out, fun k => (S_out k).length, []⟩).workTapeSymbols M.tm.k₁ =
        some (M.outputAlphabet.invFun outB) := by
      have := readStkSym_stkTape p M (S_out M.tm.k₁) (hS_out_reach M.tm.k₁)
        (toCfg p M (w := w) ⟨some (.sim ⟨.halt, hhalt⟩ v), ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0, rL, rL.length, cL, 0, S_out, fun k => (S_out k).length, []⟩).workTapeSymbols
        fun a => workTapeSymbols_toCfg p M _ (.stk M.tm.k₁ a)
      simpa [S_out] using this
    cases outB
    · unfold transition
      dsimp only
      rw [hread]
      dsimp only
      simp only [M.outputAlphabet.right_inv false, Bool.false_eq_true, ↓reduceIte]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun k a => ?_) (fun k a => ?_)
      · by_cases hk : k = M.tm.k₁
        · subst hk; simp only [S_out, Function.update_self, Option.isSome_some, and_self,
            ↓reduceIte]
          exact stkTape_update_pop M (M.outputAlphabet.invFun false) [] a.1
        · simp [S_out, hk]
      · by_cases hk : k = M.tm.k₁
        · subst hk; simp [S_out, SignType.cast]
        · simp [S_out, hk]
    · unfold transition
      dsimp only
      rw [hread]
      dsimp only
      simp only [M.outputAlphabet.right_inv true, ↓reduceIte]
      refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
        (fun k a => ?_) (fun k a => ?_)
      · by_cases hk : k = M.tm.k₁
        · subst hk; simp only [S_out, Function.update_self, Option.isSome_some, and_self,
            ↓reduceIte]
          exact stkTape_update_pop M (M.outputAlphabet.invFun true) [] a.1
        · simp [S_out, hk]
      · by_cases hk : k = M.tm.k₁
        · subst hk; simp [S_out, SignType.cast]
        · simp [S_out, hk]
  intro steps
  induction steps with
  | zero =>
    intro cfg outB hS hbound heval
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at heval
    subst heval
    intro hhalt
    exact hhalt_step hhalt M.tm.initialState outB
  | succ steps ih =>
    intro cfg outB hS hbound heval
    rcases cfg with ⟨cl, cv, cS⟩
    rw [Function.iterate_succ_apply] at heval
    cases cl with
    | none =>
      have hnone : Option.bind (some (TM2.Cfg.mk none cv cS)) (TM2.step M.tm.m) = none := rfl
      rw [hnone] at heval
      have hbot : ∀ n, Nat.iterate (Option.bind · (TM2.step M.tm.m)) n none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply, Option.bind_none, ihn]
      rw [hbot] at heval
      cases heval
    | some l =>
      have hstep_eq : Option.bind (some (TM2.Cfg.mk (some l) cv cS)) (TM2.step M.tm.m) =
          some (TM2.stepAux (M.tm.m l) cv cS) := rfl
      rw [hstep_eq] at heval
      have hpush_le : stmtPushBound M (M.tm.m l) ≤ maxPush M :=
        Finset.le_sup (f := fun l' => stmtPushBound M (M.tm.m l')) (Finset.mem_univ l)
      have haux_bound : ∀ k, (cS k).length + stmtPushBound M (M.tm.m l) ≤ s := fun k => by
        have hk : (cS k).length + (steps + 1) * maxPush M ≤ s := hbound k
        have : stmtPushBound M (M.tm.m l) ≤ (steps + 1) * maxPush M := by
          calc stmtPushBound M (M.tm.m l) ≤ maxPush M := hpush_le
            _ = 1 * maxPush M := (one_mul _).symm
            _ ≤ (steps + 1) * maxPush M := Nat.mul_le_mul_right _ (by omega)
        omega
      have hpres := stepAux_push_bound_and_reach M (main_mem_allStmts M l) cv cS hS
      have hnext_bound : ∀ k,
          ((TM2.stepAux (M.tm.m l) cv cS).stk k).length + steps * maxPush M ≤ s := by
        intro k
        have h1 := hpres.2 k
        have h2 : (cS k).length + (steps + 1) * maxPush M ≤ s := hbound k
        have h3 : (steps + 1) * maxPush M = maxPush M + steps * maxPush M := by ring
        omega
      have hsim := phaseD_simStepAux p M (w := w) rL cL hr (M.tm.m l) (main_mem_allStmts M l)
        cv cS hS haux_bound
      have hrest := ih (TM2.stepAux (M.tm.m l) cv cS) outB hpres.1 hnext_bound heval
      cases hresl : (TM2.stepAux (M.tm.m l) cv cS).l with
      | some l' =>
        simp only [hresl] at hsim hrest
        exact hsim.trans hrest
      | none =>
        simp only [hresl] at hsim hrest
        obtain ⟨hhalt, hpath⟩ := hsim
        exact hpath.trans (hrest hhalt)

private lemma eval_reaches_of_tm2OutputsInTime {w rL cL : List Bool} {s : ℕ}
    (hr : rL.length ≤ s) (hcnt : 1 ≤ s)
    (hs_sim : (PairEnc (w, rL)).length + M.time.eval (PairEnc (w, rL)).length * maxPush M ≤ s) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some (.sim ⟨M.tm.m M.tm.main, main_mem_allStmts M _⟩ M.tm.initialState),
        ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL, 0,
        Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun),
        Function.update (fun _ => 0) M.tm.k₀ ((PairEnc (w, rL)).length : ℤ), []⟩)
      (toCfg p M (w := w) ⟨some (if R (w, rL) then .incCnt else .incR),
        ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, rL.length, cL,
        if R (w, rL) then 1 else 0, fun _ => [], fun _ => 0, []⟩) := by
  have hout := M.outputsFun (w, rL)
  have hbout : BoolEnc (R (w, rL)) = [R (w, rL)] := rfl
  rw [hbout] at hout
  have ht : hout.steps ≤ M.time.eval (PairEnc (w, rL)).length := hout.steps_le_m
  have hiter : Nat.iterate (Option.bind · (TM2.step M.tm.m)) hout.steps
      (some (initList M.tm ((PairEnc (w, rL)).map M.inputAlphabet.invFun))) =
      some ⟨none, M.tm.initialState,
        Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun (R (w, rL))]⟩ := by
    have hev := hout.evals_in_steps
    have hhalt_eq : haltList M.tm (List.map M.outputAlphabet.invFun [R (w, rL)]) =
        ⟨none, M.tm.initialState,
          Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.invFun (R (w, rL))]⟩ := by
      cases h : haltList M.tm (List.map M.outputAlphabet.invFun [R (w, rL)]) with
      | mk l v S =>
        simp only [haltList, List.map_cons, List.map_nil] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        congr 1
        funext k
        by_cases hk : k = M.tm.k₁
        · subst hk; simp
        · simp [hk]
    change Nat.iterate (Option.bind · (TM2.step M.tm.m)) hout.steps
        (some (initList M.tm ((PairEnc (w, rL)).map M.inputAlphabet.invFun))) =
        some (haltList M.tm (List.map M.outputAlphabet.invFun [R (w, rL)])) at hev
    rw [hhalt_eq] at hev
    exact hev
  have hS0_reach : StkInReach M (initList M.tm
      ((PairEnc (w, rL)).map M.inputAlphabet.invFun)).stk := by
    intro k a ha
    by_cases hk : k = M.tm.k₀
    · subst hk; exact mem_reachSyms_k₀ M a
    · simp [initList, hk] at ha
  have hS0_bound : ∀ k, ((initList M.tm
      ((PairEnc (w, rL)).map M.inputAlphabet.invFun)).stk k).length +
      hout.steps * maxPush M ≤ s := by
    intro k
    have hmul : hout.steps * maxPush M ≤ M.time.eval (PairEnc (w, rL)).length * maxPush M :=
      Nat.mul_le_mul_right _ ht
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hlen0 : ((initList M.tm ((PairEnc (w,
        rL)).map M.inputAlphabet.invFun)).stk M.tm.k₀).length
          = (PairEnc (w, rL)).length := by simp [initList]
      rw [hlen0]; omega
    · simp only [initList, dite_eq_right, List.length_nil, zero_add, hk, not_false_eq_true]; omega
  have hres := eval_in_steps_sim p M (w := w) rL cL hr hcnt hout.steps
    (initList M.tm ((PairEnc (w, rL)).map M.inputAlphabet.invFun)) (R (w, rL))
    hS0_reach hS0_bound hiter
  let S0 : ∀ k, List (M.tm.Γ k) :=
    Function.update (fun _ => []) M.tm.k₀ ((PairEnc (w, rL)).map M.inputAlphabet.invFun)
  have hstk_eq : (initList M.tm ((PairEnc (w, rL)).map M.inputAlphabet.invFun)).stk = S0 := by
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk; simp [initList, S0]
    · simp [initList, S0, hk]
  have hpos_eq : (fun k => ((S0 k).length : ℤ)) =
      Function.update (fun _ => 0) M.tm.k₀ ((PairEnc (w, rL)).length : ℤ) := by
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk; simp [S0]
    · simp [S0, hk]
  rw [hstk_eq, hpos_eq] at hres
  exact hres

/-! #### Phase D.3: Incrementing `cntTape` -/

private lemma phaseD_incCnt {w : List Bool} {s : ℕ} (rL cL : List Bool)
    (hr : rL.length ≤ s) (hc : cL.length ≤ s) (hlt : leVal cL + 1 < 2 ^ cL.length) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, cL, 1, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        rL, rL.length, leInc cL, 0, fun _ => [], fun _ => 0, []⟩) := by
  have hrew : ∀ (c' : List Bool), c'.length ≤ s → ∀ k ≤ c'.length,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, c', k, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, c', 0, fun _ => [], fun _ => 0, []⟩) := by
    intro c' hc' k hk
    induction k with
    | zero =>
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          rL, rL.length, c', (0 : ℕ), fun _ => [], fun _ => 0, []⟩).workTapeSymbols
          (tapeIdx p M .cntTape) = none := by
        simp only [workTapeSymbols_toCfg, Nat.cast_zero, listTape_zero]
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ k ih =>
      have hlt_k : k < c'.length := by omega
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rL, rL.length, c', (k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rL, rL.length, c', k, fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
            rL, rL.length, c', (k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩).workTapeSymbols
            (tapeIdx p M .cntTape) = some (c'[k]'hlt_k) := by
          rw [workTapeSymbols_toCfg]; exact listTape_at hlt_k
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
          (fun _ _ => rfl) (fun _ _ => by simp)
      exact hstep.trans (ih (by omega))
  -- Generalized loop: prefix `List.replicate k false ++ suffix`
  have hgen : ∀ (suf : List Bool) (k : ℕ), k + suf.length ≤ s →
      leVal suf + 1 < 2 ^ suf.length →
      Reaches p M s
        (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, List.replicate k false ++ suf, (k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, List.replicate k false ++ leInc suf, 0, fun _ => [], fun _ => 0, []⟩) := by
    intro suf
    induction suf with
    | nil => intro _ _ h; simp [leVal] at h
    | cons b t ih =>
      intro k hk hlt'
      have hlen_l : (List.replicate k false ++ b :: t).length = k + t.length + 1 := by simp; omega
      have hget : (List.replicate k false ++ b :: t)[k]'(by omega) = b := by
        rw [List.getElem_append_right (by simp)]
        simp
      cases b
      · have hset : (List.replicate k false ++ false :: t).set k true =
            List.replicate k false ++ true :: t := by
          rw [List.set_append]; simp
        have hstep : Reaches p M s
            (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              rL, rL.length, List.replicate k false ++ false :: t, (k + 1 : ℕ),
              fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨some .rewindCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              rL, rL.length, List.replicate k false ++ true :: t, k,
              fun _ => [], fun _ => 0, []⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by simp at hk; omega)
              (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by simp at hk; omega)
              (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym : (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0,
              rL, rL.length, List.replicate k false ++ false :: t, (k + 1 : ℕ),
              fun _ => [], fun _ => 0,
                []⟩).workTapeSymbols (tapeIdx p M .cntTape) = some false := by
            simp only [workTapeSymbols_toCfg]
            rw [listTape_at (by omega), hget]
          simp only [transition, hsym]
          refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) rfl (by simp) ?_ (by simp [SignType.cast])
            (fun _ _ => rfl) (fun _ _ => by simp)
          dsimp only
          rw [listTape_update_set _ (by omega) true, hset]
        exact hstep.trans (hrew _ (by simp at hk ⊢; omega) k (by simp))
      · have hlt_t : leVal t + 1 < 2 ^ t.length := by
          simp only [leVal, ↓reduceIte, List.length_cons, pow_succ] at hlt'; omega
        have ht_pos : 0 < t.length := by
          by_contra h0
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ht0; simp [leVal] at hlt_t
        have hset : (List.replicate k false ++ true :: t).set k false =
            List.replicate (k + 1) false ++ t := by
          rw [List.set_append]; simp [List.replicate_succ']
        have hstep : Reaches p M s
            (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              rL, rL.length, List.replicate k false ++ true :: t, (k + 1 : ℕ),
              fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              rL, rL.length, List.replicate (k + 1) false ++ t, (k + 1 + 1 : ℕ),
              fun _ => [], fun _ => 0, []⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by simp at hk; omega)
              (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by simp at hk; omega)
              (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym : (toCfg p M (w := w) ⟨some .incCnt, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0,
              rL, rL.length, List.replicate k false ++ true :: t, (k + 1 : ℕ),
              fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .cntTape) = some true := by
            simp only [workTapeSymbols_toCfg]
            rw [listTape_at (by omega), hget]
          simp only [transition, hsym]
          refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) rfl (by simp) ?_ (by simp [SignType.cast])
            (fun _ _ => rfl) (fun _ _ => by simp)
          dsimp only
          rw [listTape_update_set _ (by omega) false, hset]
        have hrest := ih (k + 1) (by simp at hk ⊢; omega) hlt_t
        have hrep : List.replicate (k + 1) false ++ leInc t =
            List.replicate k false ++ false :: leInc t := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        simpa [leInc, hrep] using hstep.trans hrest
  simpa using hgen cL 0 (by simpa using hc) hlt

/-! #### Phase D.4: Incrementing `rTape` (big-endian) -/

private lemma phaseD_incR {w : List Bool} {s : ℕ} (rL cL : List Bool)
    (hr : rL.length + 1 ≤ s) (hcnt : 1 ≤ s) :
    match beInc rL with
    | some rL' =>
      Reaches p M s
        (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL', rL'.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
    | none =>
      Reaches p M s
        (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, rL.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate rL.length false, 0, cL, 1, fun _ => [], fun _ => 0, []⟩) := by
  -- Induction on `rev = rL.reverse`, keeping a suffix of `k` `false`s
  have hgen : ∀ (rev : List Bool) (k : ℕ), rev.length + k + 1 ≤ s →
      match if leVal rev + 1 < 2 ^ rev.length then some (leInc rev).reverse else none with
      | some pref' =>
        Reaches p M s
          (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rev.reverse ++ List.replicate k false, rev.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            pref' ++ List.replicate k false, (pref' ++ List.replicate k false).length,
            cL, 0, fun _ => [], fun _ => 0, []⟩)
      | none =>
        Reaches p M s
          (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            rev.reverse ++ List.replicate k false, rev.length, cL, 0, fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate (rev.length + k) false, 0, cL, 1, fun _ => [], fun _ => 0, []⟩) := by
    intro rev
    induction rev with
    | nil =>
      intro k hk
      simp only [leVal, List.length_nil, pow_zero, Nat.lt_irrefl, ↓reduceIte, List.reverse_nil,
        List.nil_append, Nat.cast_zero, zero_add]
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate k false, 0, cL, 0, fun _ => [], fun _ => 0, []⟩).workTapeSymbols
          (tapeIdx p M .rTape) = none := by
        rw [workTapeSymbols_toCfg, listTape_zero]
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
        (fun _ _ => rfl) (fun _ _ => by simp)
    | cons b t ih =>
      intro k hk
      have hlen : (t.reverse ++ [b] ++ List.replicate k false).length = t.length + 1 + k := by
        simp; omega
      have hget : ((b :: t).reverse ++ List.replicate k false)[t.length]'(by simp) = b := by
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [List.getElem_append_right (by simp)]
        simp
      cases b
      · have hlt : leVal (false :: t) + 1 < 2 ^ (false :: t).length := by
          have := leVal_lt_two_pow t
          simp only [leVal, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons, pow_succ]
          omega
        simp only [hlt, ↓reduceIte, leInc]
        have hset : ((false :: t).reverse ++ List.replicate k false).set t.length true =
            (true :: t).reverse ++ List.replicate k false := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [List.set_append]; simp
        have hstep : Reaches p M s
            (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              (false :: t).reverse ++ List.replicate k false, (t.length + 1 : ℕ), cL, 0,
              fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨some .rTapeToEnd, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              (true :: t).reverse ++ List.replicate k false, (t.length + 1 + 1 : ℕ), cL, 0,
              fun _ => [], fun _ => 0, []⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by simp at hk; omega) (by omega)
              (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by simp at hk; omega) (by omega)
              (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym : (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0,
              (false :: t).reverse ++ List.replicate k false, (t.length + 1 : ℕ), cL, 0,
              fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .rTape) = some false := by
            simp only [workTapeSymbols_toCfg]
            rw [listTape_at (by simp), hget]
          simp only [transition, hsym]
          refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) ?_ (by simp [SignType.cast]) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
          dsimp only
          rw [listTape_update_set _ (by simp) true, hset]
        have htoEnd := phase_rTapeToEnd p M (w := w) (s := s)
          ((true :: t).reverse ++ List.replicate k false) cL
          (by simp at hk ⊢; omega) (t.length + 1) (by simp)
        exact hstep.trans htoEnd
      · have hset : ((true :: t).reverse ++ List.replicate k false).set t.length false =
            t.reverse ++ List.replicate (k + 1) false := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [List.set_append]; simp [List.replicate_succ]
        have hstep : Reaches p M s
            (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              (true :: t).reverse ++ List.replicate k false, (t.length + 1 : ℕ), cL, 0,
              fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              t.reverse ++ List.replicate (k + 1) false, t.length, cL, 0,
              fun _ => [], fun _ => 0, []⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by simp at hk; omega) (by omega)
              (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by simp at hk; omega) (by omega)
              (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym : (toCfg p M (w := w) ⟨some .incR, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0,
              (true :: t).reverse ++ List.replicate k false, (t.length + 1 : ℕ), cL, 0,
              fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .rTape) = some true := by
            simp only [workTapeSymbols_toCfg]
            rw [listTape_at (by simp), hget]
          simp only [transition, hsym]
          refine mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) ?_ (by simp [SignType.cast]) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
          dsimp only
          rw [listTape_update_set _ (by simp) false, hset]
        have hrest := ih (k + 1) (by simp at hk ⊢; omega)
        have hiff : leVal (true :: t) + 1 < 2 ^ (true :: t).length ↔
            leVal t + 1 < 2 ^ t.length := by
          simp only [leVal, ↓reduceIte, List.length_cons, pow_succ]
          omega
        by_cases hlt : leVal t + 1 < 2 ^ t.length
        · have hlt' : leVal (true :: t) + 1 < 2 ^ (true :: t).length := hiff.2 hlt
          simp only [hlt, ↓reduceIte] at hrest
          simp only [hlt', ↓reduceIte, leInc, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          have hrep : (leInc t).reverse ++ List.replicate (k + 1) false =
              (leInc t).reverse ++ false :: List.replicate k false := by
            simp [List.replicate_succ]
          simpa [hrep] using hstep.trans hrest
        · have hlt' : ¬ (leVal (true :: t) + 1 < 2 ^ (true :: t).length) := by
            rw [hiff]; exact hlt
          simp only [hlt, ↓reduceIte] at hrest
          simp only [hlt', ↓reduceIte]
          have hadd : t.length + (k + 1) = t.length + 1 + k := by omega
          simpa [hadd] using hstep.trans hrest
  have h0 := hgen rL.reverse 0 (by simp only [List.length_reverse, add_zero]; exact hr)
  simpa [beInc] using h0

/-! #### Phase D.5: Full enumeration loop over all `2^m` random strings -/

private lemma phaseD_enumLoop {w : List Bool} {s : ℕ}
    (hs_r : p.eval w.length + 1 ≤ s)
    (_ : p.eval w.length + 1 ≤ s)
    (hs_sim : ∀ r : List Bool, r.length = p.eval w.length →
      (PairEnc (w, r)).length + M.time.eval (PairEnc (w, r)).length * maxPush M ≤ s) :
    ∀ k < 2 ^ (p.eval w.length), ∀ (cL : List Bool),
      cL.length = p.eval w.length + 1 →
      leVal cL = (Finset.range k).sum (fun j =>
        if R (w, beOfNat (p.eval w.length) j) = true then 1 else 0) →
      ∃ cFinal : List Bool,
        cFinal.length = p.eval w.length + 1 ∧
        leVal cFinal = (Finset.range (2 ^ (p.eval w.length))).sum (fun j =>
          if R (w, beOfNat (p.eval w.length) j) = true then 1 else 0) ∧
        Reaches p M s
          (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            beOfNat (p.eval w.length) k, (p.eval w.length : ℕ), cL, 0,
            fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate (p.eval w.length) false, 0, cFinal, 1,
            fun _ => [], fun _ => 0, []⟩) := by
  set m := p.eval w.length
  intro k hk
  induction hrem : 2 ^ m - 1 - k generalizing k with
  | zero =>
    intro cL hcL_len hcL_val
    have hk_last : k = 2 ^ m - 1 := by omega
    subst hk_last
    set rL := beOfNat m (2 ^ m - 1)
    have hrL_len : rL.length = m := length_beOfNat m _
    have hsim_b := hs_sim rL hrL_len
    have hload := phaseD_load p M (w := w) (s := s) rL cL (by omega) (by omega)
    have hrun := eval_reaches_of_tm2OutputsInTime p M (w := w) (rL := rL) (cL := cL)
      (by omega) (by omega) hsim_b
    have hle_cL : leVal cL ≤ 2 ^ m - 1 := by
      rw [hcL_val]
      calc (Finset.range (2 ^ m - 1)).sum (fun j => if R (w, beOfNat m j) = true then 1 else 0)
          ≤ (Finset.range (2 ^ m - 1)).sum (fun _ => 1) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 2 ^ m - 1 := by simp
    have hlt_cL : leVal cL + 1 < 2 ^ cL.length := by
      rw [hcL_len, pow_succ]; have := Nat.two_pow_pos m; omega
    have hinc_and_exit : ∃ cFinal : List Bool,
        cFinal.length = m + 1 ∧
        leVal cFinal = leVal cL + (if R (w, rL) = true then 1 else 0) ∧
        Reaches p M s
          (toCfg p M (w := w) ⟨some (if R (w, rL) then .incCnt else .incR),
            ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, m, cL,
            if R (w, rL) then 1 else 0, fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, cFinal, 1, fun _ => [], fun _ => 0, []⟩) := by
      cases hR : R (w, rL)
      · refine ⟨cL, hcL_len, by simp, ?_⟩
        have hincR := phaseD_incR p M (w := w) (s := s) rL cL (by omega) (by omega)
        rw [beInc_last m] at hincR
        simpa [hrL_len] using hincR
      · refine ⟨leInc cL, by rw [length_leInc, hcL_len], by simp [leVal_leInc hlt_cL], ?_⟩
        have hincC := phaseD_incCnt p M (w := w) (s := s) rL cL (by omega) (by omega) hlt_cL
        have hincR := phaseD_incR p M (w := w) (s := s) rL (leInc cL) (by omega) (by omega)
        rw [beInc_last m] at hincR
        simpa [hrL_len] using hincC.trans hincR
    obtain ⟨cFinal, hcf_len, hcf_val, hcf_path⟩ := hinc_and_exit
    refine ⟨cFinal, hcf_len, ?_, ?_⟩
    · rw [hcf_val, hcL_val]
      have h2m : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.two_pow_pos m; omega
      conv_rhs => rw [h2m, Finset.sum_range_succ]
    · simpa [hrL_len] using (hload.trans hrun).trans (by simpa [hrL_len] using hcf_path)
  | succ rem ih =>
    intro cL hcL_len hcL_val
    have hk_next : k + 1 < 2 ^ m := by omega
    set rL := beOfNat m k
    have hrL_len : rL.length = m := length_beOfNat m k
    have hsim_b := hs_sim rL hrL_len
    have hload := phaseD_load p M (w := w) (s := s) rL cL (by omega) (by omega)
    have hrun := eval_reaches_of_tm2OutputsInTime p M (w := w) (rL := rL) (cL := cL)
      (by omega) (by omega) hsim_b
    have hle_cL : leVal cL ≤ k := by
      rw [hcL_val]
      calc (Finset.range k).sum (fun j => if R (w, beOfNat m j) = true then 1 else 0)
          ≤ (Finset.range k).sum (fun _ => 1) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = k := by simp
    have hlt_cL : leVal cL + 1 < 2 ^ cL.length := by
      rw [hcL_len, pow_succ]; omega
    set cNext := if R (w, rL) then leInc cL else cL
    have hcNext_len : cNext.length = m + 1 := by
      cases hR : R (w, rL) <;> simp [cNext, hR, length_leInc, hcL_len]
    have hcNext_val : leVal cNext =
        (Finset.range (k + 1)).sum (fun j => if R (w, beOfNat m j) = true then 1 else 0) := by
      rw [Finset.sum_range_succ, ← hcL_val]
      cases hR : R (w, rL) <;> simp [cNext, hR, rL, leVal_leInc hlt_cL]
    have hstep_next : Reaches p M s
        (toCfg p M (w := w) ⟨some (if R (w, rL) then .incCnt else .incR),
          ⟨w.length + 1, by omega⟩, w.length, fun _ => 0, rL, m, cL,
          if R (w, rL) then 1 else 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          beOfNat m (k + 1), m, cNext, 0, fun _ => [], fun _ => 0, []⟩) := by
      cases hR : R (w, rL)
      · have hincR := phaseD_incR p M (w := w) (s := s) rL cL (by omega) (by omega)
        rw [beInc_beOfNat hk_next] at hincR
        simpa [cNext, hR, hrL_len, length_beOfNat] using hincR
      · have hincC := phaseD_incCnt p M (w := w) (s := s) rL cL (by omega) (by omega) hlt_cL
        have hincR := phaseD_incR p M (w := w) (s := s) rL (leInc cL) (by omega) (by omega)
        rw [beInc_beOfNat hk_next] at hincR
        simpa [cNext, hR, hrL_len, length_beOfNat] using hincC.trans hincR
    obtain ⟨cFinal, hcf_len, hcf_val, hcf_path⟩ :=
      ih (k + 1) hk_next (by omega) cNext hcNext_len hcNext_val
    refine ⟨cFinal, hcf_len, hcf_val, ?_⟩
    have h123 : Reaches p M s
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          rL, m, cL, 0, fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .loadR, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          beOfNat m (k + 1), m, cNext, 0, fun _ => [], fun _ => 0, []⟩) := by
      simpa [hrL_len] using (hload.trans hrun).trans (by simpa [hrL_len] using hstep_next)
    exact h123.trans hcf_path

/-! #### Phase E: Final decision from the top two bits of `cntTape` -/

private lemma phaseE_finish {w : List Bool} {s : ℕ} (m : ℕ) (cFinal : List Bool)
    (hc_len : cFinal.length = m + 1) (hc_le : leVal cFinal ≤ 2 ^ m)
    (hs : m + 2 ≤ s) :
    Reaches p M s
      (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, 0, cFinal, 1, fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, 0, cFinal,
        if cFinal[m]'(by omega) then (m + 1 : ℕ) else m,
        fun _ => [], fun _ => 0, [decide (2 ^ (m - 1) ≤ leVal cFinal)]⟩) := by
  -- Scan right from `1` to `m + 2`, then step back to `m + 1`
  have hscan : ∀ k ≤ m + 1,
      Reaches p M s
        (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 0, cFinal, (k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
        (toCfg p M (w := w) ⟨some .finishCheck1, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 0, cFinal, (m + 1 : ℕ), fun _ => [], fun _ => 0, []⟩) := by
    intro k hk
    induction hrem : m + 1 - k generalizing k with
    | zero =>
      have hkm : k = m + 1 := by omega
      subst hkm
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      have hsym : (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length,
        fun _ => 0,
          List.replicate m false, 0, cFinal, (m + 1 + 1 : ℕ), fun _ => [], fun _ => 0,
          []⟩).workTapeSymbols (tapeIdx p M .cntTape) = none := by
        rw [workTapeSymbols_toCfg]
        simpa [hc_len] using listTape_succ_length cFinal
      simp only [transition, hsym]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ih =>
      have hlt : k < cFinal.length := by omega
      have hstep : Reaches p M s
          (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, cFinal, (k + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, cFinal, (k + 1 + 1 : ℕ), fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        have hsym : (toCfg p M (w := w) ⟨some .finishScan, ⟨w.length + 1, by omega⟩, w.length,
          fun _ => 0,
            List.replicate m false, 0, cFinal, (k + 1 : ℕ), fun _ => [], fun _ => 0,
            []⟩).workTapeSymbols (tapeIdx p M .cntTape) = some (cFinal[k]'hlt) := by
          rw [workTapeSymbols_toCfg]; exact listTape_at hlt
        simp only [transition, hsym]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
          (fun _ _ => rfl) (fun _ _ => by simp)
      exact hstep.trans (ih (k + 1) (by omega) (by omega))
  have hiff := leVal_ge_pow_sub_one hc_len hc_le
  have hcheck : Reaches p M s
      (toCfg p M (w := w) ⟨some .finishCheck1, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, 0, cFinal, (m + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
      (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
        List.replicate m false, 0, cFinal,
        if cFinal[m]'(by omega) then (m + 1 : ℕ) else m,
        fun _ => [], fun _ => 0, [decide (2 ^ (m - 1) ≤ leVal cFinal)]⟩) := by
    have hsym1 : (toCfg p M (w := w) ⟨some .finishCheck1, ⟨w.length + 1, by omega⟩, w.length,
      fun _ => 0,
        List.replicate m false, 0, cFinal, (m + 1 : ℕ), fun _ => [], fun _ => 0,
        []⟩).workTapeSymbols (tapeIdx p M .cntTape) = some (cFinal[m]'(by omega)) := by
      simp only [workTapeSymbols_toCfg]; exact listTape_at (by omega)
    cases hbm : cFinal[m]'(by omega)
    · have hc1 : Reaches p M s
          (toCfg p M (w := w) ⟨some .finishCheck1, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, cFinal, (m + 1 : ℕ), fun _ => [], fun _ => 0, []⟩)
          (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
            List.replicate m false, 0, cFinal, m, fun _ => [], fun _ => 0, []⟩) := by
        refine Reaches.single p M ?_
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        rw [step_toCfg p M _ _ rfl]
        simp only [transition, hsym1, hbm]
        exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
          (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp [SignType.cast])
          (fun _ _ => rfl) (fun _ _ => by simp)
      cases m with
      | zero =>
        have hdec : decide (2 ^ (0 - 1) ≤ leVal cFinal) = false := by
          simp only [decide_eq_false_iff_not, ← hiff, hbm, Bool.false_eq_true, Nat.lt_irrefl,
            IsEmpty.exists_iff, or_self, not_false_eq_true]
        have hc2 : Reaches p M s
            (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              List.replicate 0 false, 0, cFinal, 0, fun _ => [], fun _ => 0, []⟩)
            (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
              List.replicate 0 false, 0, cFinal, 0, fun _ => [], fun _ => 0, [false]⟩) := by
          refine Reaches.single p M ?_
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
            (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
          rw [step_toCfg p M _ _ rfl]
          have hsym2 : (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length,
              fun _ => 0, List.replicate 0 false, 0, cFinal, 0, fun _ => [], fun _ => 0,
              []⟩).workTapeSymbols (tapeIdx p M .cntTape) = none := by
            simp only [workTapeSymbols_toCfg, listTape_zero]
          simp only [transition, hsym2]
          exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
            (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
            (fun _ _ => rfl) (fun _ _ => by simp)
        rw [hdec]; exact hc1.trans hc2
      | succ m' =>
        have hsym2 : (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length,
            fun _ => 0, List.replicate (m' + 1) false, 0, cFinal, (m' + 1 : ℕ),
            fun _ => [], fun _ => 0, []⟩).workTapeSymbols (tapeIdx p M .cntTape) =
            some (cFinal[m']'(by omega)) := by
          simp only [workTapeSymbols_toCfg]; exact listTape_at (by omega)
        cases hbm' : cFinal[m']'(by omega)
        · have hdec : decide (2 ^ (m' + 1 - 1) ≤ leVal cFinal) = false := by
            rw [decide_eq_false_iff_not, ← hiff]
            push Not
            refine ⟨by simp [hbm], fun _ => by simp [hbm']⟩
          have hc2 : Reaches p M s
              (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length,
                fun _ => 0,
                List.replicate (m' + 1) false, 0, cFinal, (m' + 1 : ℕ),
                fun _ => [], fun _ => 0, []⟩)
              (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
                List.replicate (m' + 1) false, 0, cFinal, (m' + 1 : ℕ),
                fun _ => [], fun _ => 0, [false]⟩) := by
            refine Reaches.single p M ?_
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
            rw [step_toCfg p M _ _ rfl]
            simp only [transition, hsym2, hbm']
            exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
              (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
              (fun _ _ => rfl) (fun _ _ => by simp)
          rw [hdec]; exact hc1.trans hc2
        · have hdec : decide (2 ^ (m' + 1 - 1) ≤ leVal cFinal) = true := by
            rw [decide_eq_true_eq, ← hiff]
            exact Or.inr ⟨Nat.zero_lt_succ m', by simpa using hbm'⟩
          have hc2 : Reaches p M s
              (toCfg p M (w := w) ⟨some .finishCheck2, ⟨w.length + 1, by omega⟩, w.length,
                fun _ => 0,
                List.replicate (m' + 1) false, 0, cFinal, (m' + 1 : ℕ),
                fun _ => [], fun _ => 0, []⟩)
              (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
                List.replicate (m' + 1) false, 0, cFinal, (m' + 1 : ℕ),
                fun _ => [], fun _ => 0, [true]⟩) := by
            refine Reaches.single p M ?_
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
              (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega)
                (fun _ => by omega))
            rw [step_toCfg p M _ _ rfl]
            simp only [transition, hsym2, hbm']
            exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
              (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
              (fun _ _ => rfl) (fun _ _ => by simp)
          rw [hdec]; exact hc1.trans hc2
    · have hdec : decide (2 ^ (m - 1) ≤ leVal cFinal) = true := by
        simp only [decide_eq_true_eq, ← hiff, hbm, true_or]
      refine Reaches.single p M ?_
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
        (headsInWindow_toCfg p M (fun _ => by omega) (by omega) (by omega) (fun _ => by omega))
      rw [step_toCfg p M _ _ rfl]
      simp only [transition, hsym1, hbm, ↓reduceIte, hdec]
      exact mkAct_apply_toCfg p M _ _ _ _ _ _ rfl (by simp) (by simp)
        (fun _ => rfl) (fun _ => by simp) rfl (by simp) rfl (by simp)
        (fun _ _ => rfl) (fun _ _ => by simp)
  exact (hscan 0 (Nat.zero_le _)).trans hcheck

/-! #### Putting all phases together: `BPP ⊆ PSPACE ⊆ EXP` -/

private lemma polynomial_window_bound (q : Polynomial ℕ) :
    ∃ c₁ c₂ d : ℕ, ∀ n : ℕ, q.eval n ≤ c₁ * n ^ d + c₂ := by
  obtain ⟨c, e, _, hq⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow q
  refine ⟨2 ^ e, (2 * c) ^ e, e, fun n => ?_⟩
  calc q.eval n ≤ (n + c) ^ e := hq n
    _ ≤ (2 * max n c) ^ e := Nat.pow_le_pow_left (by omega) e
    _ = 2 ^ e * (max n c) ^ e := Nat.mul_pow 2 (max n c) e
    _ ≤ 2 ^ e * (n ^ e + c ^ e) := by
        apply Nat.mul_le_mul_left
        rcases le_total n c with h | h
        · rw [max_eq_right h]; exact Nat.le_add_left _ _
        · rw [max_eq_left h]; exact Nat.le_add_right _ _
    _ = 2 ^ e * n ^ e + (2 * c) ^ e := by rw [Nat.mul_add, Nat.mul_pow]

private lemma simTM_decides_in_pspace {L : DecisionProblem}
    (hBPP : ∀ x,
      (L x = true →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
          2 * 2 ^ (p.eval x.length)) ∧
      (L x = false →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length))) :
    ∃ (c₁ c₂ d : ℕ),
      Cslib.Turing.MultiTapeTM.Decides (simTM p M) (langOf L) ∧
      Cslib.Turing.MultiTapeTM.SpaceBoundedBy (simTM p M) (fun n => c₁ * n ^ d + c₂) := by
  -- Define a single polynomial `W(n)` bounding every window requirement on inputs of length `n`
  let L₀ : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p
  let W : Polynomial ℕ := L₀ + M.time.comp L₀ * Polynomial.C (maxPush M) + Polynomial.C 2
  obtain ⟨a₁, a₂, d, hW⟩ := polynomial_window_bound W
  let mT := ntapes p M
  have hall : ∀ w : List Bool,
      (simTM p M).Computes w [MultiTapeTM.indicator (langOf L) w] ∧
      (simTM p M).RunsInSpace w (mT * (2 * a₁) * w.length ^ d + mT * (2 * a₂ + 1)) := by
    intro w
    set m := p.eval w.length
    set s := W.eval w.length
    have hL₀ : L₀.eval w.length = 6 * w.length + 1 + 3 * m := by
      simp [L₀, m]
    have hs_eval : s = (6 * w.length + 1 + 3 * m) +
        M.time.eval (6 * w.length + 1 + 3 * m) * maxPush M + 2 := by
      simp [s, W, Polynomial.eval_comp, hL₀]
    have hA := phaseA_measure p M (w := w) (s := s) (by omega) 0 (Nat.zero_le _)
    have hB := phaseB_all p M (w := w) (s := s) (by omega) (by omega)
    have hC := phaseC_initCnt p M (w := w) (s := s) m (by omega)
    have hD_sim : ∀ r : List Bool, r.length = m →
        (PairEnc (w, r)).length + M.time.eval (PairEnc (w, r)).length * maxPush M ≤ s := by
      intro r hr
      have hlen : (PairEnc (w, r)).length = 6 * w.length + 1 + 3 * m := by
        rw [length_pairEnc, hr]
      rw [hlen, hs_eval]; omega
    obtain ⟨cFinal, hcf_len, hcf_val, hD⟩ :=
      phaseD_enumLoop p M (w := w) (s := s) (by omega) (by omega) hD_sim
        0 (Nat.two_pow_pos m) (List.replicate (m + 1) false)
        (List.length_replicate) (by simp [leVal_replicate_false])
    have hcf_ncard : leVal cFinal =
        Set.ncard {r : Fin m → Bool | R (w, List.ofFn r) = true} := by
      rw [hcf_val]
      exact count_beOfNat_eq_ncard (fun r => R (w, r)) m
    have hcf_le : leVal cFinal ≤ 2 ^ m := by
      rw [hcf_val]
      calc (Finset.range (2 ^ m)).sum (fun j => if R (w, beOfNat m j) = true then 1 else 0)
          ≤ (Finset.range (2 ^ m)).sum (fun _ => 1) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 2 ^ m := by simp
    have hE := phaseE_finish p M (w := w) (s := s) m cFinal hcf_len hcf_le (by omega)
    have hinit : (simTM p M).initCfg w =
        toCfg p M (w := w) ⟨some .measureLoop, ⟨1, by omega⟩, 0, fun _ => 0, [], 0, [], 0,
          fun _ => [], fun _ => 0, []⟩ := by
      refine Cfg.ext rfl rfl ?_ ?_ rfl
      · funext i
        obtain ⟨t, rfl⟩ := (tapeIdx p M).surjective i
        cases t <;> funext z <;> simp [simTM, MultiTapeNTM.initCfg, Cfg.init, toCfg, listTape_nil,
          stkTape_nil]
      · funext i
        obtain ⟨t, rfl⟩ := (tapeIdx p M).surjective i
        cases t <;> simp [simTM, MultiTapeNTM.initCfg, Cfg.init, toCfg]
    have hfull : Reaches p M s ((simTM p M).initCfg w)
        (toCfg p M (w := w) ⟨none, ⟨w.length + 1, by omega⟩, w.length, fun _ => 0,
          List.replicate m false, 0, cFinal,
          if cFinal[m]'(by omega) then (m + 1 : ℕ) else m,
          fun _ => [], fun _ => 0, [decide (2 ^ (m - 1) ≤ leVal cFinal)]⟩) := by
      rw [hinit]
      have h0 : beOfNat m 0 = List.replicate m false := beOfNat_zero m
      rw [h0] at hD
      have hAB := hA.trans hB
      have hABC := hAB.trans hC
      have hABCD := hABC.trans hD
      exact hABCD.trans hE
    obtain ⟨path, hhead, hlast, hwin⟩ := hfull
    have hind : decide (2 ^ (m - 1) ≤ leVal cFinal) =
        MultiTapeTM.indicator (langOf L) w := by
      obtain ⟨htrue, hfalse⟩ := hBPP w
      rw [hcf_ncard]
      set n := Set.ncard {r : Fin m → Bool | R (w, List.ofFn r) = true}
      cases hLw : L w
      · have hle : 3 * n ≤ 2 ^ m := hfalse hLw
        have hlt : n < 2 ^ (m - 1) := by
          cases hm : m with
          | zero => rw [hm] at hle; simp at hle ⊢; omega
          | succ m' =>
            rw [hm] at hle
            have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
            have hpos := Nat.two_pow_pos m'
            simp only [Nat.add_sub_cancel]
            omega
        have hnot : w ∉ langOf L := by simp [langOf, hLw]
        simp [MultiTapeTM.indicator, hnot, not_le.2 hlt]
      · have hge : 3 * n ≥ 2 * 2 ^ m := htrue hLw
        have hge' : 2 ^ (m - 1) ≤ n := by
          cases hm : m with
          | zero => rw [hm] at hge; simp at hge ⊢; omega
          | succ m' =>
            rw [hm] at hge
            have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
            simp only [Nat.add_sub_cancel]
            omega
        have hmem : w ∈ langOf L := by simp [langOf, hLw]
        simp [MultiTapeTM.indicator, hmem, hge']
    have hcomp := (MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath (tm := simTM p M)
      (input := w) (output := [MultiTapeTM.indicator (langOf L) w])
      (t := path.length) (s := mT * (2 * s + 1))).mpr
      ⟨path, hhead, hlast ▸ rfl, by rw [hlast]; simp [toCfg, hind], le_rfl, hwin.space_le⟩
    have hsp_le : mT * (2 * s + 1) ≤ mT * (2 * a₁) * w.length ^ d + mT * (2 * a₂ + 1) := by
      have hsw := hW w.length
      have h2a : 2 * (a₁ * w.length ^ d) = 2 * a₁ * w.length ^ d := by ring
      have : 2 * s + 1 ≤ 2 * a₁ * w.length ^ d + (2 * a₂ + 1) := by omega
      calc mT * (2 * s + 1) ≤ mT * (2 * a₁ * w.length ^ d + (2 * a₂ + 1)) :=
            Nat.mul_le_mul_left mT this
        _ = mT * (2 * a₁) * w.length ^ d + mT * (2 * a₂ + 1) := by ring
    exact ⟨hcomp.1, hcomp.2.2.mono hsp_le⟩
  exact ⟨mT * (2 * a₁), mT * (2 * a₂ + 1), d, fun w => (hall w).1, fun w => (hall w).2⟩

end Simulator

/-- **Bounded-error probabilistic polynomial time is contained in exponential time.** Every
binary language decided in polynomial time with independent fair random bits and error at
most $1/3$ on each input is decidable deterministically in time $2^{n^{O(1)}}$, where $n$ is
the input length.

Source: B. Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Theorem 20.7, pp. 567–568.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, online version of
8 January 2007, Chapter 7, p. 117 (enumeration of random choices). -/
public theorem bpp_subset_exp : BPP ⊆ EXP := by
  rintro L ⟨p, R, ⟨M⟩, hBPP⟩
  obtain ⟨c₁, c₂, d, hdec, hspace⟩ := simTM_decides_in_pspace p M hBPP
  obtain ⟨D, A, B, htime⟩ := hspace.exists_exponential_timeBoundedBy hdec
  exact ⟨D, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨A, B, ntapes p M, Control p M, instFiniteControl p M, simTM p M, hdec, htime, _, hspace⟩⟩

end

end Cslib.Complexity.Classes


