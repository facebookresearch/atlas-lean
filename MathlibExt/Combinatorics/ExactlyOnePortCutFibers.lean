/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Exactly-one-incidence tests on three-port rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, labeled bipartite multigraphs, p. 82; §4.5, Problem 4.10, p. 126. Vadhan defines labeled
neighbors and asks about unique incidence. The inverse problem for weighted three-port inventories
with repeated endpoints is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ExactlyOnePortCutFibers
open Finset
variable {A I : Type*} [DecidableEq A] [Fintype I]

/-- **Weight seen by an exactly-one-incidence probe of three ports.** A row contributes
its weight when precisely one of its three ports lands in the target. Repeated ports are
counted with multiplicity rather than collapsed into one neighboring label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, labeled bipartite multigraphs, p. 82; §4.5, Problem 4.10, p. 126. Vadhan allows labeled
edges to have repeated endpoints. This weighted exactly-one-port probe is defined here. -/
noncomputable def probe (w : I → ℝ) (a b c : I → A) (S : Finset A) :=
  ∑ i,if ((if a i∈S then 1 else 0)+(if b i∈S then 1 else 0)+(if c i∈S then 1 else 0) : ℕ)=1
    then w i else 0

/-- **Incidence balance carried by a set of bucket labels.** Count single ports of a row
with coefficient one, pairs with coefficient minus two and the triple with coefficient
three, using their sets of labels. For a set of size three only the last term can occur,
so its balance is three times its distinct-triple weight. A row with three identical ports
has zero balance on every set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, labeled bipartite multigraphs, p. 82; §4.5, Problem 4.10, p. 126. Vadhan treats unique
incidences. The signed balances on support sets for three-port inventory measurements are defined
here. -/
noncomputable def balance (w : I → ℝ) (a b c : I → A) (U : Finset A) :=
  let h := fun (T : Finset A) ↦ if T=U then (1:ℝ) else 0
  ∑ i,w i*(h {a i}+h {b i}+h {c i}-2*(h {a i,b i}+h {b i,c i}+h {a i,c i})+3*h {a i,b i,c i})

private theorem small (x y z : A) : ({x,y,z} : Finset A).card ≤ 3 := by
    calc _ ≤ ({y,z} : Finset A).card+1 := card_insert_le ..
         _ ≤ _ := by have := card_insert_le y ({z} : Finset A); simp at this; omega

private theorem large {K : Type*} [Fintype K] (u : K → ℝ) (x y z : K → A) (S : Finset A)
    (big : 3 < S.card) :
      balance u x y z S=0 := by
    unfold balance; apply sum_eq_zero; intro i _
    have no (T : Finset A) (h : T.card ≤ 3) : T≠S := fun eq ↦ by subst T; omega
    have one (t : A) : ({t} : Finset A)≠S := no _ (by simp)
    have two (t a : A) : ({t,a} : Finset A)≠S := no _ (by
      have h := card_insert_le t ({a} : Finset A); simp at h; omega)
    simp [one,two,no _ (small ..)]

private theorem sumForm {K : Type*} [Fintype K] (u : K → ℝ) (x y z : K → A) (S : Finset A) :
      (∑ T ∈ S.powerset,balance u x y z T)=probe u x y z S := by
    unfold probe balance; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← mul_sum]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
    have atom (T : Finset A) : (∑ U ∈ S.powerset,if T=U then (1:ℝ) else 0)=
        if T ⊆ S then 1 else 0 := by
      simp [mem_powerset]
    simp_rw [atom]; by_cases hx : x i∈S <;> by_cases hy : y i∈S <;> by_cases hz : z i∈S <;>
      simp [Finset.insert_subset_iff,hx,hy,hz] <;> ring_nf <;> simp

/-- **Three-label probes characterize all indistinguishable port inventories.**
Allow arbitrary finite weighted inventories on the same label set, including repeated
endpoints. Equal balances at every set of size at most three, equal probe readings on such
sets, and equal readings on all finite targets are equivalent. The balance on a named
three-element set identifies its total triple weight, even in the presence of repeated ports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, labeled bipartite multigraphs, p. 82; §4.5, Problem 4.10, p. 126. Vadhan counts
incidences into a neighborhood. The complete low-order criterion for equality of these weighted
observations is proved here. -/
theorem fibers {J : Type*} [Fintype J] (w : I → ℝ) (a b c : I → A)
    (v : J → ℝ) (d e f : J → A) :
    let M := balance w a b c; let N := balance v d e f
    let P := probe w a b c; let Q := probe v d e f
    ((∀ S,P S=Q S) ↔ ∀ S : Finset A,S.card ≤ 3 → P S=Q S) ∧
      ((∀ S,P S=Q S) ↔ ∀ S : Finset A,S.card ≤ 3 → M S=N S) ∧
      ∀ S : Finset A,S.card=3 → M S=3*(∑ i,if ({a i,b i,c i} : Finset A)=S then w i else 0) := by
  classical
  intro M N P Q
  have get (h : ∀ S : Finset A,S.card ≤ 3 → P S=Q S) S (sz : S.card ≤ 3) : M S=N S := by
    induction S using Finset.strongInductionOn
    rename_i S ih; have t := h S sz; dsimp only [P,Q] at t; rw [← sumForm,← sumForm] at t
    have ss : S∈S.powerset := mem_powerset.mpr Subset.rfl
    have sub : ∀ T ∈ S.powerset.erase S,M T=N T := by
      intro T mem; obtain ⟨ne,ms⟩ := mem_erase.mp mem; have incl := mem_powerset.mp ms
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨incl,ne⟩) ((card_le_card incl).trans sz)
    have l := sum_erase_add S.powerset M ss; have r := sum_erase_add S.powerset N ss
    change (∑ T ∈ S.powerset,M T)=(∑ T ∈ S.powerset,N T) at t
    rw [sum_congr rfl sub] at l; linarith only [l,r,t]
  have allOf (h : ∀ S : Finset A,S.card ≤ 3 → M S=N S) S : P S=Q S := by
    dsimp only [P,Q]; rw [← sumForm,← sumForm]; apply sum_congr rfl; intro T _
    by_cases sm : T.card ≤ 3
    · exact h _ sm
    · rw [large _ _ _ _ T (by omega),large _ _ _ _ T (by omega)]
  refine ⟨⟨fun h S _ ↦ h S,fun h ↦ allOf (get h)⟩,⟨fun h ↦ get (fun S _ ↦ h S),allOf⟩,?_⟩
  intro S sz; unfold M balance; rw [mul_sum]; apply sum_congr rfl; intro i _
  have one (t : A) : ({t} : Finset A)≠S := by intro eq; rw [← eq] at sz; simp at sz
  have two (t u : A) : ({t,u} : Finset A)≠S := by
    intro eq; have h := card_insert_le t ({u} : Finset A); simp only [card_singleton] at h
    rw [← eq] at sz; omega
  simp [one,two]; split <;> simp_all; ring

end MathlibExt.Combinatorics.ExactlyOnePortCutFibers
