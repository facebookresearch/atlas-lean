/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Constraints
public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Semantics

/-!
# Soundness of closure analysis

Every solution of the closure-analysis constraints of a program over-approximates the closures
that arise when the CEK machine runs the program, and in particular so does their least solution.
The machine is that of `Semantics`; a closure is predicted when the label of its abstraction lies
in the solution at the relevant constraint variable.

* `Reachable.operator_label_mem`: for a well-labelled program, every closure returned to the
  argument frame of an application `app fn arg l` is predicted at `fn`, the operator of that
  application. This is soundness at every application site.
* `Reachable.call_label_mem`: for a well-labelled program, when an argument is returned to the
  function frame of `app fn arg l`, the called closure is predicted at `fn` and the argument at
  `arg`.
* `Reachable.result_label_mem`: a closure returned to the empty continuation is predicted for the
  whole program.
* `Reachable.lookup_label_mem`: every closure bound to a name in the environment of a reachable
  state is predicted at the variable of that name.

The `_leastSolution` forms state the same for `leastSolution (constraints P)`. Unique binders and
closedness are not assumed. Well-labelledness is assumed only where an argument or function frame
must be matched with its application: a frame records the label and the argument of its
application but not the operator.

## References

* A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University, February 2022
  edition, §9.1 *Closure Analysis for the λ-calculus* (§10.1 in later editions), for the
  constraints.
* D. Van Horn and M. Might, *Abstracting Abstract Machines*, ICFP 2010 (arXiv:1007.4446), §2.1,
  for the machine.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

universe u v

mutual

/-- **Closures approximated by a solution.** `ClosOK σ c` says that the environment of the
closure `c` is approximated by the assignment `σ` (`EnvOK σ`). -/
private inductive ClosOK {Var : Type u} {Lab : Type v} (σ : Tok Var Lab → Set Lab) :
    Clos Var Lab → Prop
  /-- A closure whose environment is approximated by `σ`. -/
  | mk {x : Var} {body : Tm Var Lab} {l : Lab} {env : Env Var Lab} :
      EnvOK σ env → ClosOK σ (.mk x body l env)

/-- **Environments approximated by a solution.** `EnvOK σ env` says that every binding `(x, c)`
of `env` has the label of the abstraction of `c` in `σ (var x)` and a closure `c` approximated by
`σ` (`ClosOK σ`). -/
private inductive EnvOK {Var : Type u} {Lab : Type v} (σ : Tok Var Lab → Set Lab) :
    Env Var Lab → Prop
  /-- The empty environment. -/
  | nil : EnvOK σ []
  /-- A binding of `x` to an approximated closure predicted at `var x`, in front of an
  approximated environment. -/
  | cons {x : Var} {c : Clos Var Lab} {env : Env Var Lab} :
      c.term.label ∈ σ (.var x) → ClosOK σ c → EnvOK σ env → EnvOK σ ((x, c) :: env)

end

/-- **Continuations approximated by a solution.** `KontOK P σ k S` says that every closure whose
label lies in `S` may be returned to the continuation `k` without leaving the prediction `σ`: the
empty continuation needs `S ⊆ σ P.tok`; an argument frame `ar l arg env k` needs an application
`app fn arg l` of `P` with `S ⊆ σ fn.tok`, an approximated `env`, and `KontOK P σ k (σ (node l))`;
a function frame `fn l c k` needs an application `app fn arg l` of `P` whose operator predicts the
label of the abstraction of `c`, an approximated `c`, `S ⊆ σ arg.tok`, and
`KontOK P σ k (σ (node l))`. -/
private def KontOK {Var : Type u} {Lab : Type v} (P : Tm Var Lab) (σ : Tok Var Lab → Set Lab) :
    Kont Var Lab → Set Lab → Prop
  | .mt, S => S ⊆ σ P.tok
  | .ar l arg env k, S => ∃ fn, Tm.app fn arg l ∈ P.subterms ∧ S ⊆ σ fn.tok ∧ EnvOK σ env ∧
      KontOK P σ k (σ (.node l))
  | .fn l c k, S => ∃ fn arg, Tm.app fn arg l ∈ P.subterms ∧ c.term.label ∈ σ fn.tok ∧
      ClosOK σ c ∧ S ⊆ σ arg.tok ∧ KontOK P σ k (σ (.node l))

/-- **States approximated by a solution.** An evaluating state `ev e env k` is approximated when
`env` is and every closure predicted for `e` may be returned to `k`; a returning state `ret v k`
is approximated when `v` is and `v` may be returned to `k`. -/
private def Good {Var : Type u} {Lab : Type v} (P : Tm Var Lab) (σ : Tok Var Lab → Set Lab) :
    State Var Lab → Prop
  | .ev e env k => EnvOK σ env ∧ KontOK P σ k (σ e.tok)
  | .ret v k => ClosOK σ v ∧ KontOK P σ k {v.term.label}

/-- **Looking a name up in an approximated environment.** If `env` is approximated by `σ` and
binds `x` to `c`, then the label of the abstraction of `c` lies in `σ (var x)` and `c` is
approximated by `σ`. -/
private theorem envOK_lookup {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {σ : Tok Var Lab → Set Lab} {env : Env Var Lab} {x : Var} {c : Clos Var Lab}
    (h : EnvOK σ env) (hx : Env.lookup env x = some c) :
    c.term.label ∈ σ (.var x) ∧ ClosOK σ c := by
  induction env with
  | nil => simp [Env.lookup] at hx
  | cons b env ih =>
    obtain ⟨y, c'⟩ := b
    cases h with
    | cons hlab hc' henv =>
      by_cases hxy : x = y
      · subst hxy
        simp only [Env.lookup, List.lookup_cons_self, Option.some.injEq] at hx
        subst hx
        exact ⟨hlab, hc'⟩
      · simp only [Env.lookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hxy] at hx
        exact ih henv hx

/-- **Approximated continuations accept smaller sets.** If `KontOK P σ k S` and `S' ⊆ S`, then
`KontOK P σ k S'`. -/
private theorem kontOK_anti {Var : Type u} {Lab : Type v} {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} {k : Kont Var Lab} {S S' : Set Lab} (h : KontOK P σ k S)
    (hS : S' ⊆ S) : KontOK P σ k S' := by
  cases k with
  | mt => exact hS.trans h
  | ar l arg env k =>
    obtain ⟨fn, happ, h, henv, hk⟩ := h
    exact ⟨fn, happ, hS.trans h, henv, hk⟩
  | fn l c k =>
    obtain ⟨fn, arg, happ, hc, hcok, h, hk⟩ := h
    exact ⟨fn, arg, happ, hc, hcok, hS.trans h, hk⟩

/-- **A transition preserves approximation.** Let `σ` solve the closure-analysis constraints of
`P`. If the state `s` comes from `P` and is approximated by `σ`, and `s` steps to `s'`, then `s'`
is approximated by `σ`. -/
private theorem good_step {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ) {s s' : State Var Lab}
    (hin : StateIn P s) (hs : Good P σ s) (hst : Step s s') : Good P σ s' := by
  cases hst with
  | @var x l env k c hx =>
    obtain ⟨henv, hk⟩ := hs
    obtain ⟨hlab, hc⟩ := envOK_lookup henv hx
    exact ⟨hc, kontOK_anti hk (Set.singleton_subset_iff.2 hlab)⟩
  | @lam x body l env k =>
    obtain ⟨henv, hk⟩ := hs
    cases hin with
    | ev he _ _ =>
      have hl : l ∈ σ (.node l) :=
        hσ (.mem l (.node l)) (mem_constraints_iff.2 (Or.inl ⟨x, body, l, he, rfl⟩))
      exact ⟨.mk henv, kontOK_anti hk (Set.singleton_subset_iff.2 hl)⟩
  | @app fn arg l env k =>
    obtain ⟨henv, hk⟩ := hs
    cases hin with
    | ev he _ _ => exact ⟨henv, fn, he, subset_rfl, henv, hk⟩
  | @arg c l arg env k =>
    obtain ⟨hc, fn, happ, hS, henv, hk⟩ := hs
    exact ⟨henv, fn, arg, happ, Set.singleton_subset_iff.1 hS, hc, subset_rfl, hk⟩
  | @call v l x body l' env k =>
    obtain ⟨hv, fn, arg, happ, hl', hcok, hS, hk⟩ := hs
    cases hcok with
    | mk henv =>
      cases hin with
      | ret _ hkin =>
        cases hkin with
        | fn _ hcin _ =>
          cases hcin with
          | mk hlam _ =>
            have h₁ : σ arg.tok ⊆ σ (.var x) :=
              hσ (.cond l' fn.tok arg.tok (.var x))
                (mem_constraints_iff.2 (Or.inr ⟨fn, arg, l, x, body, l', happ, hlam, Or.inl rfl⟩))
                hl'
            have h₂ : σ body.tok ⊆ σ (.node l) :=
              hσ (.cond l' fn.tok body.tok (.node l))
                (mem_constraints_iff.2 (Or.inr ⟨fn, arg, l, x, body, l', happ, hlam, Or.inr rfl⟩))
                hl'
            exact ⟨.cons (h₁ (Set.singleton_subset_iff.1 hS)) hv henv, kontOK_anti hk h₂⟩

/-- **Reachable states are approximated by every solution.** If `σ` solves the closure-analysis
constraints of `P`, then every state reachable by the machine running `P` is approximated by
`σ`. -/
private theorem good_of_reachable {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ)
    {s : State Var Lab} (h : Reachable P s) : Good P σ s := by
  unfold Reachable at h
  induction h with
  | refl => exact ⟨.nil, subset_rfl⟩
  | tail hsteps hst ih => exact good_step hσ (Reachable.stateIn hsteps) ih hst

/-- **Closure analysis is sound at every application site.** Let `P` be a well-labelled program
and let `σ` solve the closure-analysis constraints of `P`. If a reachable state of the machine
running `P` returns the closure `c` to an argument frame `ar l arg env k`, and `app fn arg l` is
an application of `P`, then the label of the abstraction of `c` lies in `σ fn.tok`. -/
theorem Reachable.operator_label_mem {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {σ : Tok Var Lab → Set Lab} (hP : P.WellLabelled)
    (hσ : IsSolution (constraints P) σ) {c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab}
    {env : Env Var Lab} {k : Kont Var Lab} (h : Reachable P (.ret c (.ar l arg env k)))
    (happ : Tm.app fn arg l ∈ P.subterms) : c.term.label ∈ σ fn.tok := by
  obtain ⟨_, fn', happ', hS, _, _⟩ := good_of_reachable hσ h
  cases List.inj_on_of_nodup_map hP happ' happ rfl
  exact Set.singleton_subset_iff.1 hS

/-- **Closure analysis is sound at every call.** Let `P` be a well-labelled program and let `σ`
solve the closure-analysis constraints of `P`. If a reachable state of the machine running `P`
returns the closure `v` to a function frame `fn l c k`, and `app fn arg l` is an application of
`P`, then the label of the abstraction of `c` lies in `σ fn.tok` and the label of the abstraction
of `v` lies in `σ arg.tok`. -/
theorem Reachable.call_label_mem {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {σ : Tok Var Lab → Set Lab} (hP : P.WellLabelled)
    (hσ : IsSolution (constraints P) σ) {v c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab}
    {k : Kont Var Lab} (h : Reachable P (.ret v (.fn l c k)))
    (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ σ fn.tok ∧ v.term.label ∈ σ arg.tok := by
  obtain ⟨_, fn', arg', happ', hc, _, hS, _⟩ := good_of_reachable hσ h
  cases List.inj_on_of_nodup_map hP happ' happ rfl
  exact ⟨hc, Set.singleton_subset_iff.1 hS⟩

/-- **Closure analysis predicts the value of a program.** Let `σ` solve the closure-analysis
constraints of the program `P`. If a reachable state of the machine running `P` returns the
closure `v` to the empty continuation, then the label of the abstraction of `v` lies in
`σ P.tok`. -/
theorem Reachable.result_label_mem {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ)
    {v : Clos Var Lab} (h : Reachable P (.ret v .mt)) : v.term.label ∈ σ P.tok := by
  obtain ⟨_, hS⟩ := good_of_reachable hσ h
  exact Set.singleton_subset_iff.1 hS

/-- **Closure analysis predicts every binding.** Let `σ` solve the closure-analysis constraints of
the program `P`. If a reachable state `ev e env k` of the machine running `P` has an environment
`env` that binds the name `x` to the closure `c`, then the label of the abstraction of `c` lies in
`σ (var x)`. -/
theorem Reachable.lookup_label_mem {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ)
    {e : Tm Var Lab} {env : Env Var Lab} {k : Kont Var Lab} {x : Var} {c : Clos Var Lab}
    (h : Reachable P (.ev e env k)) (hx : Env.lookup env x = some c) :
    c.term.label ∈ σ (.var x) := by
  obtain ⟨henv, _⟩ := good_of_reachable hσ h
  exact (envOK_lookup henv hx).1

/-- **The least solution is sound at every application site.** Let `P` be a well-labelled
program. If a reachable state of the machine running `P` returns the closure `c` to an argument
frame `ar l arg env k`, and `app fn arg l` is an application of `P`, then the label of the
abstraction of `c` lies in `leastSolution (constraints P) fn.tok`. -/
theorem Reachable.operator_label_mem_leastSolution {Var : Type u} {Lab : Type v}
    [DecidableEq Var] {P : Tm Var Lab} (hP : P.WellLabelled) {c : Clos Var Lab} {l : Lab}
    {fn arg : Tm Var Lab} {env : Env Var Lab} {k : Kont Var Lab}
    (h : Reachable P (.ret c (.ar l arg env k))) (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ leastSolution (constraints P) fn.tok := by
  exact h.operator_label_mem hP (isSolution_leastSolution _) happ

/-- **The least solution is sound at every call.** Let `P` be a well-labelled program. If a
reachable state of the machine running `P` returns the closure `v` to a function frame
`fn l c k`, and `app fn arg l` is an application of `P`, then the label of the abstraction of `c`
lies in `leastSolution (constraints P) fn.tok` and the label of the abstraction of `v` lies in
`leastSolution (constraints P) arg.tok`. -/
theorem Reachable.call_label_mem_leastSolution {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} (hP : P.WellLabelled) {v c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab}
    {k : Kont Var Lab} (h : Reachable P (.ret v (.fn l c k)))
    (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ leastSolution (constraints P) fn.tok ∧
      v.term.label ∈ leastSolution (constraints P) arg.tok := by
  exact h.call_label_mem hP (isSolution_leastSolution _) happ

/-- **The least solution predicts the value of a program.** If a reachable state of the machine
running the program `P` returns the closure `v` to the empty continuation, then the label of the
abstraction of `v` lies in `leastSolution (constraints P) P.tok`. -/
theorem Reachable.result_label_mem_leastSolution {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {v : Clos Var Lab} (h : Reachable P (.ret v .mt)) :
    v.term.label ∈ leastSolution (constraints P) P.tok := by
  exact h.result_label_mem (isSolution_leastSolution _)

/-- **The least solution predicts every binding.** If a reachable state `ev e env k` of the
machine running the program `P` has an environment `env` that binds the name `x` to the closure
`c`, then the label of the abstraction of `c` lies in `leastSolution (constraints P) (var x)`. -/
theorem Reachable.lookup_label_mem_leastSolution {Var : Type u} {Lab : Type v} [DecidableEq Var]
    {P : Tm Var Lab} {e : Tm Var Lab} {env : Env Var Lab} {k : Kont Var Lab} {x : Var}
    {c : Clos Var Lab} (h : Reachable P (.ev e env k)) (hx : Env.lookup env x = some c) :
    c.term.label ∈ leastSolution (constraints P) (.var x) := by
  exact h.lookup_label_mem (isSolution_leastSolution _) hx

end Cslib.Languages.LambdaCalculus.ZeroCFA
