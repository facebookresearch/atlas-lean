/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Incoming outputs in minimum state-display simulations -/

@[expose] public section
namespace EdgeToState
open Finset

/-- **A history records the current state and the symbol emitted on the last traversed edge.**
The empty history retains the prescribed initial display. Later updates ignore the
old display and consult just the machine state and input letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transitions. The displayed edge symbol is local. Defined here. -/
def arrive {Q A B : Type*} (edge : Q → A → Q × B) (v : Q × B) (w : List A) :=
  w.foldl (fun s a => edge s.1 a) v

/-- **A signature records the current display and every nonempty continuation response.**
A nonempty continuation is represented by its first letter and the remaining input.
Its answer does not depend on the old display.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite-state runs. The edge-output signature is local. Defined here. -/
def signature {Q A B : Type*} (edge : Q → A → Q × B) (v : Q × B) :=
  (v.2, fun aw : A × List A => (arrive edge (edge v.1 aw.1) aw.2).2)

open scoped Classical in
/-- **Minimum state-display size sums the attainable incoming labels per future response.**
At any input prefix the current display matters as well as the responses to later
inputs. A common state in any simulation must agree on both. Conversely the reachable
pairs of these two observations support a deterministic simulation, including the
initial display. Comparing every prefix reproduces the entire emitted trace.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic word runs. The sharp conversion size is local. Proved here. -/
theorem minimum {Q A B : Type*} [Fintype Q] [Fintype B] (edge : Q → A → Q × B) (start : Q × B) :
    let live := (univ : Finset (Q × B)).filter (fun v => ∃ w,arrive edge start w=v)
    let K := live.image (signature edge)
    let labelCount := ∑ f ∈ K.image Prod.snd,(K.filter (fun p => p.2=f)).card
    let fits := fun n => ∃ (init : Fin n) (go : Fin n → A → Fin n) (out : Fin n → B),
      ∀ w : List A,out (w.foldl go init)=(arrive edge start w).2
    IsLeast {n | fits n} labelCount := by
  classical
  intro live K labelCount fits
  let code := fun w : List A => signature edge (arrive edge start w)
  have mem w : code w ∈ K := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,w,rfl⟩)
  have repr (s : K) : ∃ w,code w=s.val := by
    obtain ⟨v,vm,eq⟩ := mem_image.mp s.property
    obtain ⟨w,rfl⟩ := (mem_filter.mp vm).2; exact ⟨w,eq⟩
  choose name named using repr
  have ext (u v : List A) : code u=code v ↔
      ∀ t,(arrive edge start (u++t)).2=(arrive edge start (v++t)).2 := by
    constructor
    · intro eq t; cases t with
      | nil => simpa only [List.append_nil,code,signature] using congrArg Prod.fst eq
      | cons a w => have h := congrFun (congrArg Prod.snd eq) (a,w)
                    simpa only [code,signature,arrive,List.foldl_append,List.foldl_cons] using h
    · intro h; apply Prod.ext
      · simpa only [List.append_nil,code,signature] using h []
      · funext ⟨a,w⟩
        simpa only [code,signature,arrive,List.foldl_append,List.foldl_cons] using h (a::w)
  have count : Fintype.card K=labelCount := by
    rw [Fintype.card_coe]; exact card_eq_sum_card_fiberwise (fun s sm => mem_image_of_mem _ sm)
  let mark (w : List A) : K := ⟨code w,mem w⟩
  let delta (s : K) (a : A) := mark (name s++[a])
  have advance (u : List A) a : delta (mark u) a=mark (u++[a]) := by
    apply Subtype.ext; apply (ext ..).2; intro t; simp only [List.append_assoc]
    exact (ext ..).1 (named (mark u)) _
  let F := Fintype.equivFin K
  let go (i : Fin (Fintype.card K)) a := F (delta (F.symm i) a)
  have walk (u : List A) : u.foldl go (F (mark []))=F (mark u) := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u a ih => rw [List.foldl_append,ih]; simp [go,advance]
  rw [←count]; constructor
  · exact ⟨F (mark []),go,fun i => (F.symm i).val.1,
      fun w => by simp only [walk,F.symm_apply_apply]; rfl⟩
  · rintro n ⟨init,step,out,correct⟩; rw [←Fintype.card_fin n]
    apply Fintype.card_le_of_injective (fun s : K => (name s).foldl step init)
    intro a b same; apply Subtype.ext; rw [←named a,←named b]; apply (ext ..).2; intro t
    dsimp only at same; rw [←correct,←correct,List.foldl_append,List.foldl_append,same]

end EdgeToState
