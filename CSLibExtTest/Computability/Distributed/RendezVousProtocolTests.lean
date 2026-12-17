/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.RendezVousProtocol

/-!
# Tests for rendez-vous protocols with non-blocking semantics

* The protocol of Figure 1 of Guillou, Sangnier and Sznajder (arXiv:2307.04546v1), with final
  state `f`: the execution of their Example 2.2 shows that it covers `q₁` and that it synchronizes
  when `f = q₂`. As their Example 2.5 says, it does not synchronize when `f = q₁`, and it does not
  cover `q₄`: each follows from an invariant of the step relation (at most as many processes in
  `q₁` as in `q₆` and `q₂` together; at most one process in `q₅`, none in `q₄`).
* A request that no other process can answer moves on alone, even from a state that could answer
  it: the condition is on the other processes. With a second process in that state the request is
  answered instead.
* Two processes in the same state may meet when that state can both send and receive the message,
  but a single process cannot meet itself.
* The protocol of Figure 1 is not wait-only; a two-state protocol is.
-/

@[expose] public section

namespace Cslib.Distributed.RendezVous.Tests

open Relation Protocol

/-- The states of the protocol of Figure 1. -/
inductive St
  | qin | q1 | q2 | q3 | q4 | q5 | q6
  deriving DecidableEq

/-- The messages of the protocol of Figure 1. -/
inductive Msg
  | a | b | c
  deriving DecidableEq

/-- The protocol of Figure 1 of Guillou, Sangnier and Sznajder, with final state `f`. -/
def fig1 (f : St) : Protocol St Msg where
  init := .qin
  final := f
  trans := {(.qin, .answer .b, .q1), (.q1, .request .c, .q2), (.qin, .request .a, .q5),
    (.q5, .answer .a, .q3), (.q5, .answer .b, .q4), (.q5, .request .b, .q6),
    (.q6, .answer .c, .q2)}

/-- Two processes in `qin` form an initial configuration. -/
theorem fig1_isInitial (f : St) : (fig1 f).IsInitial {.qin, .qin} :=
  ⟨by simp, by simp [fig1]⟩

/-- The execution of Example 2.2: `{qin, qin} → {q5, qin} → {q6, q1} → {q2, q2}`. The first step
is a non-blocking request of `a`, which no process in `qin` can answer. -/
theorem fig1_execution (f : St) :
    ReflTransGen (fig1 f).Step {.qin, .qin} {.q6, .q1} ∧
      ReflTransGen (fig1 f).Step {.qin, .qin} {.q2, .q2} := by
  have h₁ : (fig1 f).Step {.qin, .qin} {.q5, .qin} :=
    .nonBlocking (m := .a) {St.qin} (by simp [fig1]) (by simp [fig1])
  have h₂ : (fig1 f).Step {.q5, .qin} {.q6, .q1} :=
    .rendezVous (m := .b) 0 (by simp [fig1]) (by simp [fig1])
  have h₃ : (fig1 f).Step {.q6, .q1} {.q2, .q2} := by
    rw [Multiset.pair_comm]
    exact .rendezVous (m := .c) 0 (by simp [fig1]) (by simp [fig1])
  exact ⟨(ReflTransGen.single h₁).tail h₂, ((ReflTransGen.single h₁).tail h₂).tail h₃⟩

/-- The protocol of Figure 1 covers `q₁` (Example 2.2). -/
theorem fig1_stateCoverable : (fig1 .q1).StateCoverable :=
  ⟨_, _, fig1_isInitial _, (fig1_execution _).1, by simp [fig1]⟩

/-- With final state `q₂`, the protocol of Figure 1 synchronizes (Example 2.5). -/
theorem fig1_synchronizable : (fig1 .q2).Synchronizable :=
  ⟨_, _, fig1_isInitial _, (fig1_execution _).2, by simp [fig1]⟩

-- The membership of a request in the transitions of Figure 1.
theorem fig1_request {f : St} {q q' : St} {m : Msg} :
    (q, Action.request m, q') ∈ (fig1 f).trans ↔
      (q = .q1 ∧ m = .c ∧ q' = .q2) ∨ (q = .qin ∧ m = .a ∧ q' = .q5) ∨
        (q = .q5 ∧ m = .b ∧ q' = .q6) := by
  simp [fig1]

-- The membership of an answer in the transitions of Figure 1.
theorem fig1_answer {f : St} {q q' : St} {m : Msg} :
    (q, Action.answer m, q') ∈ (fig1 f).trans ↔
      (q = .qin ∧ m = .b ∧ q' = .q1) ∨ (q = .q5 ∧ m = .a ∧ q' = .q3) ∨
        (q = .q5 ∧ m = .b ∧ q' = .q4) ∨ (q = .q6 ∧ m = .c ∧ q' = .q2) := by
  simp [fig1]

-- The protocol of Figure 1 has no internal transition.
theorem fig1_internal {f : St} {q q' : St} : (q, Action.internal, q') ∉ (fig1 f).trans := by
  simp [fig1]

-- Every step keeps at most as many processes in `q₁` as in `q₆` and `q₂` together: a process
-- enters `q₁` together with one entering `q₆`, and leaves `q₆` only to `q₂`, which it never leaves.
theorem fig1_step_count_q1 {f : St} {C C' : Multiset St} (h : (fig1 f).Step C C')
    (hC : C.count .q1 ≤ C.count .q6 + C.count .q2) :
    C'.count .q1 ≤ C'.count .q6 + C'.count .q2 := by
  cases h with
  | internal D ht => exact absurd ht fig1_internal
  | rendezVous D h₁ h₂ =>
    rw [fig1_request] at h₁
    rw [fig1_answer] at h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ <;>
    simp_all <;> omega
  | nonBlocking D h₁ hD =>
    rw [fig1_request] at h₁
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp_all <;> omega

/-- With final state `q₁`, the protocol of Figure 1 does not synchronize (Example 2.5). -/
theorem fig1_not_synchronizable : ¬ (fig1 .q1).Synchronizable := by
  rintro ⟨C₀, C, ⟨hne, h₀⟩, hreach, hall⟩
  have hinv : C.count .q1 ≤ C.count .q6 + C.count .q2 := by
    clear hall
    induction hreach with
    | refl =>
      have h6 : C₀.count .q6 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using h₀ _ h
      have h2 : C₀.count .q2 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using h₀ _ h
      have h1 : C₀.count .q1 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using h₀ _ h
      omega
    | tail _ hstep ih => exact fig1_step_count_q1 hstep ih
  have hC : C ≠ 0 := by
    rw [← Multiset.card_pos, card_eq_of_reflTransGen hreach, Multiset.card_pos]
    exact hne
  have h1 : 0 < C.count .q1 := by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hC
    have hq1 : q = St.q1 := hall q hq
    subst hq1
    exact Multiset.count_pos.2 hq
  have h6 : C.count .q6 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using hall _ h
  have h2 : C.count .q2 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using hall _ h
  omega

-- Every step keeps at most one process in `q₅` and none in `q₄`: a second process requesting `a`
-- from `qin` meets the process in `q₅`, which then leaves `q₅`, and entering `q₄` needs two
-- processes in `q₅`.
theorem fig1_step_count_q5 {f : St} {C C' : Multiset St} (h : (fig1 f).Step C C')
    (hC : C.count .q5 ≤ 1 ∧ C.count .q4 = 0) : C'.count .q5 ≤ 1 ∧ C'.count .q4 = 0 := by
  cases h with
  | internal D ht => exact absurd ht fig1_internal
  | rendezVous D h₁ h₂ =>
    rw [fig1_request] at h₁
    rw [fig1_answer] at h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩ <;>
    simp_all
  | nonBlocking D h₁ hD =>
    rw [fig1_request] at h₁
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp_all
    · have h5 : D.count .q5 = 0 :=
        Multiset.count_eq_zero.2 fun h => hD _ h .q3 (by simp [fig1])
      simp_all
    · simp_all

/-- With final state `q₄`, the protocol of Figure 1 does not cover it (Example 2.5). -/
theorem fig1_not_stateCoverable : ¬ (fig1 .q4).StateCoverable := by
  rintro ⟨C₀, C, ⟨-, h₀⟩, hreach, hq4⟩
  have hinv : C.count .q5 ≤ 1 ∧ C.count .q4 = 0 := by
    clear hq4
    induction hreach with
    | refl =>
      have h5 : C₀.count .q5 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using h₀ _ h
      have h4 : C₀.count .q4 = 0 := Multiset.count_eq_zero.2 fun h => by simpa [fig1] using h₀ _ h
      omega
    | tail _ hstep ih => exact fig1_step_count_q5 hstep ih
  exact absurd (Multiset.count_pos.2 hq4) (by simp [fig1, hinv.2])

/-- A protocol whose initial state can both request and answer the message `a`. -/
def both : Protocol St Msg where
  init := .qin
  final := .q1
  trans := {(.qin, .request .a, .q1), (.qin, .answer .a, .q2)}

/-- A single process in `qin` requests `a` alone: no other process can answer it, although
`qin` itself answers `a`. -/
theorem both_nonBlocking : both.Step {.qin} {.q1} :=
  .nonBlocking (m := .a) 0 (by simp [both]) (by simp)

/-- With two processes in `qin`, a request of `a` cannot move on alone. -/
theorem both_not_step : ¬ both.Step {.qin, .qin} {.q1, .qin} := by
  intro h
  generalize hC : ({.qin, .qin} : Multiset St) = C at h
  generalize hC' : ({.q1, .qin} : Multiset St) = C' at h
  cases h with
  | internal D ht => simp [both] at ht
  | rendezVous D h₁ h₂ =>
    simp [both] at h₁ h₂
    obtain ⟨rfl, -, rfl⟩ := h₂
    have : St.q2 ∈ ({.q1, .qin} : Multiset St) := by rw [hC']; simp
    simp at this
  | nonBlocking D h₁ hD =>
    simp [both] at h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    have hD' : D = {.qin} := (Multiset.cons_inj_right _).1 hC.symm
    exact hD .qin (by simp [hD']) .q2 (by simp [both])

/-- Two processes in `qin` meet on `a`. -/
theorem both_rendezVous : both.Step {.qin, .qin} {.q1, .q2} :=
  .rendezVous (m := .a) 0 (by simp [both]) (by simp [both])

/-- A single process in `qin` does not meet itself. -/
theorem both_not_step_self : ¬ both.Step {.qin, .q1} {.q1, .q2} := by
  intro h
  generalize hC : ({.qin, .q1} : Multiset St) = C at h
  generalize hC' : ({.q1, .q2} : Multiset St) = C' at h
  cases h with
  | internal D ht => simp [both] at ht
  | rendezVous D h₁ h₂ =>
    simp [both] at h₁ h₂
    obtain ⟨rfl, -, rfl⟩ := h₁
    obtain ⟨rfl, -, rfl⟩ := h₂
    have := congrArg (Multiset.count St.qin) hC
    simp at this
  | nonBlocking D h₁ hD =>
    simp [both] at h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    have hD' : D = {.q1} := (Multiset.cons_inj_right _).1 hC.symm
    subst hD'
    have := congrArg (Multiset.count St.q2) hC'
    simp at this

/-- The protocol of Figure 1 is not wait-only: `qin` answers `b`. -/
theorem fig1_not_isWaitOnly (f : St) : ¬ (fig1 f).IsWaitOnly := by
  rw [isWaitOnly_iff]
  exact fun h => h.1 .b .q1 (by simp [fig1])

/-- A protocol in which `qin` requests `a` and moves to `q1`, where it waits for `a`. -/
def ping : Protocol St Msg where
  init := .qin
  final := .q1
  trans := {(.qin, .request .a, .q1), (.q1, .answer .a, .qin)}

/-- `ping` is wait-only, with active states all states but `q1`, and the waiting state `q1`. -/
theorem ping_isWaitOnly : ping.IsWaitOnly :=
  ⟨{.q1}ᶜ, {.q1}, isCompl_compl.symm, by simp [ping], fun _ _ _ h => by simp_all [ping],
    fun _ _ _ h => by simp_all [ping], by simp [ping]⟩

end Cslib.Distributed.RendezVous.Tests
