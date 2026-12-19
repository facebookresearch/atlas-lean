/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Adversarial selection among independent tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §2.2.3, independent repetitions, pp. 22–23. Vadhan
characterizes statistical distance by events and discusses repetitions. The sharp distortion from
postselecting one available output is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdversarialTicketChoiceDistance
open Finset
variable {A Y : Type*} [Fintype A] [DecidableEq Y] {r : ℕ}

open Classical in
/-- **Selected-event count.** Draw a nonempty list of independent uniform tickets from
a finite ticket space. A selector that can see the entire tuple names one index, and the
value at that ticket is returned. Count tuples for which the selected value lies in a fixed
event. Repeated tickets and many-to-one value maps are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §2.2.3, independent repetitions, pp. 22–23. Vadhan
tests a law by an event. Here the law is modified by selecting a member of an independently
generated batch. -/
noncomputable def selected (v : A → Y) (pick : (Fin (r + 1) → A) → Fin (r + 1)) (E : Finset Y) :=
  #{u : Fin (r + 1) → A | v (u (pick u)) ∈ E}

/-- **Exact worst distortion under postselection.** For a nonempty finite ticket space
of size $N$, draw $r+1$ tickets independently. If an event has $m$ favorable tickets, the
largest possible number of selected hits is $N^{r+1}-(N-m)^{r+1}$. It is attained by choosing
an event hit whenever present. Consequently the worst variation from the original value law
is the largest, over output events, of this hit count minus $mN^r$, divided by $N^{r+1}$.
The theorem supplies one event and one deterministic selector that attain that global bound;
the one-sided event maximum equals total variation for probability laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §2.2.3, independent repetitions, pp. 22–23. The
source defines event distance and discusses independent repetitions. This matching upper bound
and attaining selector concern adaptive selection among the completed draws. -/
theorem extremal [Finite Y] (v : A → Y) (r : ℕ) :
    let N := Fintype.card A; let m := fun E : Finset Y ↦ #{a | v a ∈ E}
    let M := fun E ↦ N^(r+1)-(N-m E)^(r+1)
    (∀ E, (∀ pick, selected v (r := r) pick E ≤ M E) ∧ ∃ pick, selected v (r := r) pick E=M E) ∧
      ∃ E pick, selected v (r := r) pick E=M E ∧ ∀ U other,
        (selected v (r := r) other U : ℤ)-(m U:ℤ)*N^r ≤ (M E:ℤ)-(m E:ℤ)*N^r := by
  classical
  let _ := Fintype.ofFinite Y
  intro N m M
  have attain (E : Finset Y) : (∀ pick, selected v (r := r) pick E ≤ M E) ∧
      ∃ pick, selected v (r := r) pick E = M E := by
    let B := univ.filter (fun a ↦ v a ∈ E)
    let H := univ.filter (fun u : Fin (r + 1) → A ↦ ∃ i, u i ∈ B)
    have size : H.card=M E := by
      have eq : Hᶜ = Fintype.piFinset (fun _ : Fin (r + 1) ↦ Bᶜ) := by ext u; simp [H]
      have z := congrArg Finset.card eq
      simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,card_compl,
        Fintype.card_fun] at z
      have h := card_le_univ H; simp only [Fintype.card_fun,Fintype.card_fin] at h
      change _ = (Fintype.card A)^(r+1)-(Fintype.card A-B.card)^(r+1); omega
    constructor
    · intro pick; rw [← size]; apply card_le_card; intro u hu
      exact mem_filter.mpr ⟨mem_univ _,pick u,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩⟩
    · let choose := fun (u : Fin (r + 1) → A) ↦ if h : ∃ i, u i ∈ B then Classical.choose h else 0
      refine ⟨choose,?_⟩; unfold selected; rw [← size]; congr 1; ext u
      simp only [H,mem_filter,mem_univ,true_and]; constructor
      · intro h; exact ⟨choose u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      · intro h
        simpa only [choose,dite_eq_left h] using (mem_filter.mp (Classical.choose_spec h)).2
  refine ⟨attain,?_⟩
  obtain ⟨E,_,best⟩ := (univ : Finset (Finset Y)).exists_max_image
    (fun U ↦ (M U:ℤ)-(m U:ℤ)*N^r) univ_nonempty
  obtain ⟨pick,fit⟩ := (attain E).2; refine ⟨E,pick,fit,?_⟩; intro U other
  have ub : (selected v (r := r) other U:ℤ) ≤ M U := by exact_mod_cast (attain U).1 other
  exact (sub_le_sub_right ub _).trans (best U (mem_univ _))

end MathlibExt.Probability.AdversarialTicketChoiceDistance
