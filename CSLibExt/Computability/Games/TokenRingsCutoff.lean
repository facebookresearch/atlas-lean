/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.TokenRings
public import CSLibExt.Logics.LTL.Stutter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# The cutoff for $\forall i.\ \varphi(i)$ can fail when $\varphi$ reads scheduling variables

Jacobs and Bloem cite a cutoff theorem of Emerson and Namjoshi: for implementations with fair
token passing, parameterized realizability of a specification $\forall i.\ \varphi(i)$ with an
LTL$\setminus$X body reduces to isomorphic realizability in the token rings of size at most $2$.
In their architectures the scheduling variable $s_i$ is an environment output indexed by $i$, so
the body $\varphi(i)$ may read it. This file shows that the reduction then fails for one ring and
one body (`ParamTokenRing.exists_forallOne_cutoff_counterexample`), in the token-ring semantics of
`TokenRing.IsRun`. There a token-passing step schedules both processes involved, as Section 2.1
of the source requires (an unscheduled process keeps its state, and both processes of a
token-passing step change their state), and every step schedules a system process, as in the
source's encoding in Section 4.2 (Section 2.1 also admits steps that schedule none). That
encoding schedules only the receiver in a token-passing step; under it this witness fails already
in the ring of size $2$, and that encoding is not covered here.

The witness has one environment name, the scheduling variable $s$, and the system outputs
$\mathit{send}$ and $\mathit{sure}$, with the body
$$\mathbf{G}((\mathit{sure} \wedge \mathit{send}) \to s) \wedge
(\mathbf{G}\mathbf{F}\, s \to (\mathbf{G}\mathbf{F}(\mathit{sure} \wedge \mathit{send})
\vee \mathbf{F}\mathbf{G}(\mathit{send} \wedge s))).$$
The implementation that always raises $\mathit{send}$ and raises $\mathit{sure}$ exactly in the
state after a move that received the token satisfies it in the rings of size $1$ and $2$, where
every step schedules the token holder. In the ring of size $3$ the environment never schedules
process $2$, so process $1$ keeps the token, and it schedules process $3$ whenever process $1$
shows $\mathit{sure} \wedge \mathit{send}$ and processes $1$ and $3$ alternately otherwise; no
implementation satisfies the body at process $1$ against it.

## References

* S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science*
  10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
  arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
  systems, token rings), Section 3.1 (parameterized token rings and specifications, isomorphic
  and parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi), Corollary 3.3 and
  Section 4.2 (adaption to token rings).
-/

namespace Cslib.ReactiveSynthesis.ParamTokenRing

open Cslib.LTL Filter

/-- Form (a) unfolded. -/
private theorem satisfies_forallOne {Name : Type} {n : ℕ} (φ : Formula Name)
    (w : ωSequence (Set (Name × Fin n))) :
    (ParamSpec.forallOne φ).Satisfies w ↔
      ∀ i : Fin n, Word.Satisfies (fun σ a => (a, i) ∈ σ) w φ := by
  simp only [ParamSpec.Satisfies, ParamSpec.forallOne, Quantifier.PrefixHolds,
    Word.satisfies_formula_map]
  refine forall_congr' fun i => ?_
  have : ∀ σ : Set (Name × Fin n), ∀ a : Name,
      IndexedAtom.Holds (Fin.cons i Fin.elim0 : Fin 1 → Fin n) σ (.var a ⟨0, 0⟩) ↔ (a, i) ∈ σ := by
    intro σ a
    simp [IndexedAtom.Holds, IndexTerm.eval]
  simp only [this]

/-! The parameterized token ring and the body. -/

/-- One environment name (the scheduling variable `s`); outputs `true = send`, `false = sure`. -/
private def P : ParamTokenRing Unit Bool where
  sched := ()
  envIn := Set.univ
  sched_mem_envIn := trivial
  send := true

private abbrev V (n : ℕ) := (Unit ⊕ Bool) × Fin n

/-- The atoms `s`, `send`, `sure` of the template. -/
private def aS : Formula (Unit ⊕ Bool) := .atom (.inl ())
private def aSend : Formula (Unit ⊕ Bool) := .atom (.inr true)
private def aSure : Formula (Unit ⊕ Bool) := .atom (.inr false)

open Formula in
/-- `G((sure ∧ send) → s) ∧ (G F s → (G F (sure ∧ send) ∨ F G (send ∧ s)))`. -/
private def φ : Formula (Unit ⊕ Bool) :=
  .and (always (imp (.and aSure aSend) aS))
    (imp (always (eventually aS))
      (or (always (eventually (.and aSure aSend))) (eventually (always (.and aSend aS)))))

private theorem nextFree_φ : Word.NextFree φ := by
  have hs : Word.NextFree aS := .atom _
  have hd : Word.NextFree aSend := .atom _
  have hr : Word.NextFree aSure := .atom _
  have himp : ∀ {a b : Formula (Unit ⊕ Bool)}, Word.NextFree a → Word.NextFree b →
      Word.NextFree (Formula.imp a b) := fun ha hb => .not (.and (.not (.not ha)) (.not hb))
  have hor : ∀ {a b : Formula (Unit ⊕ Bool)}, Word.NextFree a → Word.NextFree b →
      Word.NextFree (Formula.or a b) := fun ha hb => .not (.and (.not ha) (.not hb))
  refine .and (Word.nextFree_always.mpr (himp (.and hr hd) hs)) (himp ?_ (hor ?_ ?_))
  · exact Word.nextFree_always.mpr (Word.nextFree_eventually.mpr hs)
  · exact Word.nextFree_always.mpr (Word.nextFree_eventually.mpr (.and hr hd))
  · exact Word.nextFree_eventually.mpr (Word.nextFree_always.mpr (.and hd hs))

/-- Evaluation of the body at process `i` of a word. -/
private theorem satisfies_φ_iff {n : ℕ} (w : ωSequence (Set (V n))) (i : Fin n) :
    Word.Satisfies (fun σ a => (a, i) ∈ σ) w φ ↔
      (∀ t, ((.inr false, i) ∈ w t ∧ (.inr true, i) ∈ w t) → (.inl (), i) ∈ w t) ∧
      ((∃ᶠ t in atTop, (.inl (), i) ∈ w t) →
        (∃ᶠ t in atTop, (.inr false, i) ∈ w t ∧ (.inr true, i) ∈ w t) ∨
        (∀ᶠ t in atTop, (.inr true, i) ∈ w t ∧ (.inl (), i) ∈ w t)) := by
  simp only [φ, Word.Satisfies.and_iff, Word.Satisfies.imp_iff, Word.Satisfies.or_iff,
    Word.Satisfies.always_eventually_iff, Word.Satisfies.eventually_always_iff]
  simp only [Word.Satisfies.always_iff, Word.Satisfies.imp_iff, Word.SatisfiesAt,
    Word.Satisfies, aS, aSend, aSure, ωSequence.get_drop, Nat.add_zero]

/-! Membership in the label of a composition of copies. -/

private theorem mem_label_iff {n : ℕ} {S : Type} (M : Implementation S (Option P.envIn) Bool)
    (x : Fin n → S) (v : V n) :
    v ∈ (P.ring n).toArchitecture.label ((P.copies n).copy M) x ↔
      ∃ o, v = (.inr o, v.2) ∧ o ∈ M.out (x v.2) := by
  obtain ⟨a, j⟩ := v
  simp only [Architecture.label, Set.mem_iUnion, Set.mem_image, IsoCopies.copy,
    Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨i, hi, o, ho, he⟩
    simp only [ParamTokenRing.copies, ParamTokenRing.outCopy, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨o, rfl, ho⟩
  · rintro ⟨o, he, ho⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    refine ⟨j, ?_, o, ho, rfl⟩
    exact ⟨o, rfl⟩

private theorem inl_not_mem_label {n : ℕ} {S : Type} (M : Implementation S (Option P.envIn) Bool)
    (x : Fin n → S) (j : Fin n) :
    ((.inl (), j) : V n) ∉ (P.ring n).toArchitecture.label ((P.copies n).copy M) x := by
  rw [mem_label_iff]
  rintro ⟨o, h, -⟩
  simp at h

/-! Ring of size 3: no implementation satisfies form (a) of the body. -/

section Three

variable {S : Type} (M : Implementation S (Option P.envIn) Bool)

/-- The environment of the refuting run. -/
private noncomputable def envOut (x : Fin 3 → S) (t : ℕ) : Set (V 3) := by
  classical
  exact if (.inr false, 0) ∈ (P.ring 3).toArchitecture.label ((P.copies 3).copy M) x ∧
      (.inr true, 0) ∈ (P.ring 3).toArchitecture.label ((P.copies 3).copy M) x
    then {(.inl (), 2)} else if t % 2 = 0 then {(.inl (), 0)} else {(.inl (), 2)}

/-- The states of the refuting run. -/
private noncomputable def xs : ℕ → Fin 3 → S
  | 0 => fun i => ((P.copies 3).copy M i).start
  | t + 1 => (P.ring 3).step ((P.copies 3).copy M) (xs t) 0 (envOut M (xs t) t)

private theorem envOut_cases (x : Fin 3 → S) (t : ℕ) :
    envOut M x t = {(.inl (), 0)} ∨ envOut M x t = {(.inl (), 2)} := by
  unfold envOut
  split_ifs <;> simp

private theorem isRun_xs :
    (P.ring 3).IsRun ((P.copies 3).copy M) (xs M) (fun _ => 0) (fun t => envOut M (xs M t) t) := by
  have hrot : finRotate 3 0 = 1 := by decide
  have hnp : ∀ t, ¬ (P.ring 3).PassesToken ((P.copies 3).copy M) (xs M t) 0
      (envOut M (xs M t) t) := by
    rintro t ⟨-, h⟩
    change ((.inl (), finRotate 3 0) : V 3) ∈ envOut M (xs M t) t at h
    rw [hrot] at h
    rcases envOut_cases M (xs M t) t with he | he <;> rw [he] at h <;> simp at h
  refine ⟨rfl, rfl, ?_, ?_, fun _ => rfl, fun t h => absurd h (hnp t), fun _ _ => rfl⟩
  · intro t v hv
    rcases envOut_cases M (xs M t) t with he | he <;> rw [he] at hv <;>
      (rw [Set.mem_singleton_iff] at hv; subst hv; exact ⟨(), rfl⟩)
  · intro t
    rcases envOut_cases M (xs M t) t with he | he
    · refine ⟨0, fun i => ?_⟩
      change ((.inl (), i) : V 3) ∈ envOut M (xs M t) t ↔ _
      rw [he, hrot]
      fin_cases i <;> simp
    · refine ⟨2, fun i => ?_⟩
      change ((.inl (), i) : V 3) ∈ envOut M (xs M t) t ↔ _
      rw [he, hrot]
      fin_cases i <;> simp

private theorem not_satisfiesAt_three : ¬ P.SatisfiesAt 3 M (.forallOne φ) := by
  classical
  intro hsat
  have h := (satisfies_forallOne φ _).mp (hsat _ _ _ (isRun_xs M)) 0
  rw [satisfies_φ_iff] at h
  obtain ⟨hsafe, hlive⟩ := h
  set L := fun t => (P.ring 3).toArchitecture.label ((P.copies 3).copy M) (xs M t)
  have htr : ∀ t (v : V 3), v ∈ (P.ring 3).toArchitecture.trace ((P.copies 3).copy M) (xs M)
      (fun t => envOut M (xs M t) t) t ↔ v ∈ L t ∨ v ∈ envOut M (xs M t) t := fun _ _ => Iff.rfl
  have hinr : ∀ t (o : Bool), ((.inr o, 0) : V 3) ∈ envOut M (xs M t) t → False := by
    intro t o h
    rcases envOut_cases M (xs M t) t with he | he <;> rw [he] at h <;> simp at h
  have hS : ∀ t, ((.inl (), 0) : V 3) ∈ (P.ring 3).toArchitecture.trace ((P.copies 3).copy M)
      (xs M) (fun t => envOut M (xs M t) t) t ↔ ((.inl (), 0) : V 3) ∈ envOut M (xs M t) t := by
    intro t
    rw [htr]
    exact or_iff_right (inl_not_mem_label M _ 0)
  have hO : ∀ t (o : Bool), ((.inr o, 0) : V 3) ∈ (P.ring 3).toArchitecture.trace
      ((P.copies 3).copy M) (xs M) (fun t => envOut M (xs M t) t) t ↔
        ((.inr o, 0) : V 3) ∈ L t := by
    intro t o
    rw [htr]
    exact or_iff_left (hinr t o)
  simp only [hS, hO] at hsafe hlive
  by_cases hex : ∃ t, ((.inr false, 0) : V 3) ∈ L t ∧ ((.inr true, 0) : V 3) ∈ L t
  · obtain ⟨t, ht⟩ := hex
    have := hsafe t ht
    simp only [envOut, L] at this ht
    rw [ite_eq_left ht] at this
    simp at this
  · simp only [not_exists, not_and] at hex
    have hev : ∀ t, envOut M (xs M t) t = if t % 2 = 0 then {(.inl (), 0)} else {(.inl (), 2)} :=
      fun t => by simp only [envOut]; rw [ite_eq_right (fun h => hex t h.1 h.2)]
    have hfreq : ∃ᶠ t in atTop, ((.inl (), 0) : V 3) ∈ envOut M (xs M t) t := by
      rw [frequently_atTop]
      intro a
      refine ⟨2 * a, by omega, ?_⟩
      rw [hev, ite_eq_left (by omega)]
      simp
    rcases hlive hfreq with h1 | h2
    · obtain ⟨t, ht⟩ := h1.exists
      exact hex t ht.1 ht.2
    · rw [eventually_atTop] at h2
      obtain ⟨a, ha⟩ := h2
      have := (ha (2 * a + 1) (by omega)).2
      rw [hev, ite_eq_right (by omega)] at this
      simp at this

end Three

/-! The implementation `T`: always raises `send`; `sure` iff the last move received the token. -/

open Classical in
private noncomputable def T : Implementation Bool (Option P.envIn) Bool where
  start := false
  step q U := if P.schedIn ∈ U then decide (none ∈ U) else q
  out q := if q then Set.univ else {true}

open Classical in
private theorem T_step_eq (q : Bool) (U : Set (Option P.envIn)) :
    T.step q U = if P.schedIn ∈ U then decide (none ∈ U) else q := rfl

private theorem keepsState_T : T.KeepsState P.schedIn := by
  intro x U hU
  simp [T, hU]

section General

variable {n : ℕ}

private theorem send_mem_label (x : Fin n → Bool) (i : Fin n) :
    ((.inr true, i) : V n) ∈ (P.ring n).toArchitecture.label ((P.copies n).copy T) x := by
  rw [mem_label_iff]
  refine ⟨true, rfl, ?_⟩
  simp only [T]
  split_ifs <;> simp

private theorem sure_mem_label_iff (x : Fin n → Bool) (i : Fin n) :
    ((.inr false, i) : V n) ∈ (P.ring n).toArchitecture.label ((P.copies n).copy T) x ↔
      x i = true := by
  rw [mem_label_iff]
  simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, exists_eq_left', T]
  split_ifs with h <;> simp [h]

private theorem passesToken_iff (x : Fin n → Bool) (h : Fin n) (e : Set (V n)) :
    (P.ring n).PassesToken ((P.copies n).copy T) x h e ↔ ((.inl (), finRotate n h) : V n) ∈ e :=
  ⟨fun hp => hp.2, fun he => ⟨send_mem_label x h, he⟩⟩

open Classical in
private theorem step_apply (x : Fin n → Bool) (h : Fin n) (e : Set (V n))
    (he : e ⊆ (P.ring n).outputs none) (i : Fin n) :
    (P.ring n).step ((P.copies n).copy T) x h e i =
      if ((.inl (), i) : V n) ∈ e then decide (h = (finRotate n).symm i) else x i := by
  classical
  have hsched : (P.schedIn ∈ (P.copies n).inCopy i ⁻¹' (Subtype.val ''
      (Subtype.val ⁻¹' ((P.ring n).deliveredLabel ((P.copies n).copy T) x h ∪ e) :
        Set ((P.ring n).inputs i)))) ↔ ((.inl (), i) : V n) ∈ e := by
    rw [Set.mem_preimage, Subtype.image_preimage_coe, Set.mem_inter_iff, Set.mem_union]
    change (_ ∧ (((.inl (), i) : V n) ∈ (P.ring n).deliveredLabel ((P.copies n).copy T) x h ∨
      ((.inl (), i) : V n) ∈ e)) ↔ _
    constructor
    · rintro ⟨-, hm | hm⟩
      · exact absurd hm.1 (inl_not_mem_label T x i)
      · exact hm
    · intro hm
      exact ⟨⟨P.schedIn, rfl⟩, Or.inr hm⟩
  have hrcv : (none ∈ (P.copies n).inCopy i ⁻¹' (Subtype.val ''
      (Subtype.val ⁻¹' ((P.ring n).deliveredLabel ((P.copies n).copy T) x h ∪ e) :
        Set ((P.ring n).inputs i)))) ↔ h = (finRotate n).symm i := by
    rw [Set.mem_preimage, Subtype.image_preimage_coe, Set.mem_inter_iff, Set.mem_union]
    change (_ ∧ (((.inr true, (finRotate n).symm i) : V n) ∈
      (P.ring n).deliveredLabel ((P.copies n).copy T) x h ∨
      ((.inr true, (finRotate n).symm i) : V n) ∈ e)) ↔ _
    constructor
    · rintro ⟨-, hm | hm⟩
      · by_contra hne
        exact hm.2 ⟨(finRotate n).symm i, Ne.symm hne, rfl⟩
      · obtain ⟨a, ha⟩ := he hm
        simp at ha
    · intro hh
      refine ⟨⟨none, rfl⟩, Or.inl ⟨send_mem_label x _, ?_⟩⟩
      rintro ⟨k, hk, hv⟩
      have hk' : (finRotate n).symm i = k := congrArg Prod.snd hv
      exact hk (hk'.symm.trans hh.symm)
  change T.step (x i) _ = _
  rw [T_step_eq]
  by_cases hs : ((.inl (), i) : V n) ∈ e
  · rw [ite_eq_left (hsched.mpr hs), ite_eq_left hs]
    exact decide_eq_decide.mpr hrcv
  · rw [ite_eq_right (fun hh => hs (hsched.mp hh)), ite_eq_right hs]

private theorem fairTokenPassing_T : P.FairTokenPassing T := by
  intro n x h e hrun hfair
  by_contra hno
  rw [not_frequently, eventually_atTop] at hno
  obtain ⟨N, hN⟩ := hno
  have hconst : ∀ t, N ≤ t → h t = h N := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hrun.holder_keep t (hN t ht), ih]
  obtain ⟨t, ht, hs⟩ := (frequently_atTop.mp (hfair (finRotate n (h N)))) N
  exact hN t ht ((passesToken_iff _ _ _).mpr (by rw [hconst t ht]; exact hs))

end General

/-! Rings of size 1 and 2: `T` satisfies form (a) of the body. -/

section Small

variable {n : ℕ} {x : ℕ → Fin n → Bool} {h : ℕ → Fin n} {e : ℕ → Set (V n)}

open Classical in
private theorem run_x_succ (hrun : (P.ring n).IsRun ((P.copies n).copy T) x h e) (t : ℕ)
    (i : Fin n) :
    x (t + 1) i = if ((.inl (), i) : V n) ∈ e t then decide (h t = (finRotate n).symm i)
      else x t i := by
  classical
  rw [hrun.step_eq t]
  convert step_apply (x t) (h t) (e t) (hrun.env_subset t) i

private theorem run_h_succ (hrun : (P.ring n).IsRun ((P.copies n).copy T) x h e) (t : ℕ) :
    ((.inl (), finRotate n (h t)) : V n) ∈ e t → h (t + 1) = finRotate n (h t) :=
  fun hs => hrun.holder_pass t ((passesToken_iff _ _ _).mpr hs)

private theorem run_h_keep (hrun : (P.ring n).IsRun ((P.copies n).copy T) x h e) (t : ℕ) :
    ((.inl (), finRotate n (h t)) : V n) ∉ e t → h (t + 1) = h t :=
  fun hs => hrun.holder_keep t (fun hp => hs ((passesToken_iff _ _ _).mp hp))

/-- In a ring of size at most 2, the holder is scheduled at every step. -/
private theorem holder_scheduled (hn : n ≤ 2) (hrun : (P.ring n).IsRun ((P.copies n).copy T) x h e)
    (t : ℕ) : ((.inl (), h t) : V n) ∈ e t := by
  obtain ⟨j, hj⟩ := hrun.admissible t
  refine (hj (h t)).mpr ?_
  have hor : h t = j ∨ finRotate n (h t) = j := by
    interval_cases n
    · exact (h t).elim0
    · exact Or.inl (Subsingleton.elim _ _)
    · have key : ∀ a b : Fin 2, a = b ∨ finRotate 2 a = b := by decide
      exact key _ _
  rcases hor with hor | hor
  · exact Or.inl hor
  · exact Or.inr ⟨rfl, send_mem_label _ _, hor⟩

private theorem trace_inl (x' : ℕ → Fin n → Bool) (e' : ℕ → Set (V n)) (t : ℕ) (i : Fin n) :
    ((.inl (), i) : V n) ∈ (P.ring n).toArchitecture.trace ((P.copies n).copy T) x' e' t ↔
      ((.inl (), i) : V n) ∈ e' t :=
  or_iff_right (inl_not_mem_label T _ i)

private theorem trace_inr (hrun : (P.ring n).IsRun ((P.copies n).copy T) x h e) (t : ℕ) (o : Bool)
    (i : Fin n) :
    ((.inr o, i) : V n) ∈ (P.ring n).toArchitecture.trace ((P.copies n).copy T) x e t ↔
      ((.inr o, i) : V n) ∈ (P.ring n).toArchitecture.label ((P.copies n).copy T) (x t) := by
  refine or_iff_left fun hm => ?_
  obtain ⟨a, ha⟩ := hrun.env_subset t hm
  simp at ha

private theorem sure_holder_two {x : ℕ → Fin 2 → Bool} {h : ℕ → Fin 2} {e : ℕ → Set (V 2)}
    (hrun : (P.ring 2).IsRun ((P.copies 2).copy T) x h e) :
    ∀ t i, x t i = true → h t = i := by
  intro t
  induction t with
  | zero => intro i hi; rw [hrun.init_eq] at hi; simp [IsoCopies.copy, T] at hi
  | succ t ih =>
    intro i hi
    rw [run_x_succ hrun] at hi
    split_ifs at hi with hs
    · have hti : h t = (finRotate 2).symm i := of_decide_eq_true hi
      have hr : finRotate 2 (h t) = i := by rw [hti, Equiv.apply_symm_apply]
      rw [run_h_succ hrun t (hr ▸ hs), hr]
    · exact absurd (ih i hi ▸ holder_scheduled (by norm_num) hrun t) hs

private theorem satisfiesAt_T : ∀ n ≤ 2, P.SatisfiesAt n T (.forallOne φ) := by
  intro n hn x h e hrun
  rw [satisfies_forallOne]
  intro i
  rw [satisfies_φ_iff]
  simp only [trace_inl, trace_inr hrun, send_mem_label, sure_mem_label_iff, and_true, true_and]
  interval_cases n
  · exact (i.elim0)
  · have hall : ∀ t, ((.inl (), i) : V 1) ∈ e t := fun t => by
      have := holder_scheduled (by norm_num) hrun t
      rwa [Subsingleton.elim (h t) i] at this
    exact ⟨fun t _ => hall t, fun _ => Or.inr (Eventually.of_forall hall)⟩
  · refine ⟨fun t ht => sure_holder_two hrun t i ht ▸ holder_scheduled (by norm_num) hrun t, ?_⟩
    intro hfreq
    by_cases hx : ∃ᶠ t in atTop, x t i = true
    · exact Or.inl hx
    right
    rw [not_frequently, eventually_atTop] at hx
    obtain ⟨N, hN⟩ := hx
    have hsymm : ∀ a : Fin 2, (finRotate 2).symm a = finRotate 2 a := by decide
    have hne : ∀ a : Fin 2, finRotate 2 a ≠ a := by decide
    have htwo : ∀ a b : Fin 2, a ≠ b → a = finRotate 2 b := by decide
    -- at a scheduling of `i` after `N`, the holder is `i`
    have hA : ∀ t, N ≤ t → ((.inl (), i) : V 2) ∈ e t → h t = i := by
      intro t ht hs
      have h1 := hN (t + 1) (by omega)
      rw [run_x_succ hrun, ite_eq_left hs] at h1
      have h2 : h t ≠ (finRotate 2).symm i := fun hh => by simp [hh] at h1
      by_contra h3
      exact h2 (by rw [hsymm]; exact htwo _ _ h3)
    -- after `N`, once the token is away from `i`, it never returns
    have hB : ∀ t₁, N ≤ t₁ → h t₁ ≠ i → ∀ t, t₁ ≤ t → h t ≠ i := by
      intro t₁ ht₁ hne₁ t ht
      induction t, ht using Nat.le_induction with
      | base => exact hne₁
      | succ t ht ih =>
        have hoth : h t = finRotate 2 i := htwo _ _ ih
        by_cases hs : ((.inl (), finRotate 2 (h t)) : V 2) ∈ e t
        · have h1 := hN (t + 1) (by omega)
          have hff : ∀ a : Fin 2, finRotate 2 (finRotate 2 a) = a := by decide
          have hii : finRotate 2 (h t) = i := by rw [hoth, hff]
          rw [run_x_succ hrun, ite_eq_left (hii ▸ hs)] at h1
          have : h t = (finRotate 2).symm i := by rw [hsymm, hoth]
          simp [this] at h1
        · rw [run_h_keep hrun t hs]; exact ih
    have hC : ∀ t, N ≤ t → h t = i := by
      intro t ht
      by_contra hti
      obtain ⟨t', ht', hs'⟩ := frequently_atTop.mp hfreq t
      exact hB t ht hti t' ht' (hA t' (by omega) hs')
    rw [eventually_atTop]
    exact ⟨N, fun t ht => hC t ht ▸ holder_scheduled (by norm_num) hrun t⟩

end Small

/-- **The cutoff $2$ for $\forall i.\ \varphi(i)$ can fail when $\varphi$ reads the scheduling
variable.** There are a parameterized token ring $\Pi$, with one environment name, the
scheduling variable $s$, and two system outputs, and an LTL$\setminus$X formula $\varphi$
(`Word.NextFree`) over its template variables $s$, $\mathit{send}$ and a second output, such
that:
* some implementation $\mathcal{T}$ with the template input and output sets that keeps its state
  when its scheduling input is false and has fair token passing satisfies
  $\forall i.\ \varphi(i)$ in $\Pi(n)$, with $\mathcal{T}$ at every process, for every
  $n \le 2$;
* no implementation with the template input and output sets satisfies
  $\forall i.\ \varphi(i)$ in $\Pi(3)$;
* in particular, $\forall i.\ \varphi(i)$ is not parameterized realizable in $\Pi$
  (`ParamTokenRing.ParameterizedRealizable`).

So for $\Pi$ and $\forall i.\ \varphi(i)$, isomorphic realizability in the rings of size at most
$2$ by an implementation with fair token passing does not imply parameterized realizability.
This holds in the token-ring semantics of `TokenRing.IsRun`, where a token-passing step schedules
both processes involved, as Section 2.1 of the source requires (an unscheduled process keeps its
state, and both processes of a token-passing step change their state), and where every step
schedules a system process, as in the source's encoding in Section 4.2 (Section 2.1 also admits
steps that schedule none); it does not cover that encoding, which schedules only the receiver in
a token-passing step.
Derived here; it refutes, for bodies that read the scheduling variable and in this semantics,
the reduction that the source states for specifications of the form $\forall i.\ \varphi(i)$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Theorem 3.2 (Emerson and Namjoshi), Corollary 3.3, Section 2.1
(architectures, implementations, composition, asynchronous systems, token rings) and
Section 4.2 (adaption to token rings). -/
public theorem exists_forallOne_cutoff_counterexample :
    ∃ (R : ParamTokenRing Unit Bool) (φ : Formula (Unit ⊕ Bool)), Word.NextFree φ ∧
      (∃ (S : Type) (M : Implementation S (Option R.envIn) Bool),
        M.KeepsState R.schedIn ∧ R.FairTokenPassing M ∧
          ∀ n ≤ 2, R.SatisfiesAt n M (.forallOne φ)) ∧
      (∀ (S : Type) (M : Implementation S (Option R.envIn) Bool),
        ¬ R.SatisfiesAt 3 M (.forallOne φ)) ∧
      ¬ R.ParameterizedRealizable (.forallOne φ) :=
  ⟨P, φ, nextFree_φ, ⟨Bool, T, keepsState_T, fairTokenPassing_T, satisfiesAt_T⟩,
    fun _ M => not_satisfiesAt_three M,
    fun ⟨_, M, _, hM⟩ => not_satisfiesAt_three M (hM 3)⟩

end Cslib.ReactiveSynthesis.ParamTokenRing
