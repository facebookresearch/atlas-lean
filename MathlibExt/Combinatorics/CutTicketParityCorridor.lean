/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Cyclic consistency of cut-ticket inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines cuts by separated endpoints. The finite-ticket
realization problem with prescribed edge multiplicities is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CutTicketParityCorridor
open Finset

/-- **Endpoint ticket sets realizable by a sequence of prescribed edge-cut counts.**
Start every ticket on the zero shore. Reading the list from tail to head, a ticket
crosses an edge exactly when its membership changes. A step permits any two shore
sets whose two set differences together have the prescribed cardinality. The final
set is the endpoint disagreement set, and an empty set closes all ticket cuts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines a cut by the edges with endpoints on different
shores. This finite-ticket path realization predicate is defined here. -/
def reach (K : ℕ) : List ℕ → Finset (Fin K) → Prop
  | [],T => T=∅
  | a::L,T => ∃ S,reach K L S ∧ (S\T).card+(T\S).card=a

/-- **The two parity-aligned extrema for the endpoint count.** At a step of size $a$,
if the previous corridor was $[l,h]$, its least reachable distance to $a$ and
greatest reachable distance from an $a$-flip both account for the required parity.
Integer arithmetic here avoids truncating intermediate deficits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan uses cut-edge membership to encode separation. The
extremal recurrence for finite cut-ticket margins is defined here. -/
def window (K : ℤ) : List ℕ → ℤ × ℤ
  | [] => (0,0)
  | a::L => let (l,h) := window K L
            (max ((a+l)%2) (max (l-a) (a-h)),min (K-(K-a-l)%2) (min (a+h) (2*K-a-l)))

/-- **Every allowed count of the correct parity is realized by any named endpoint set.**
The edge-cut counts lie between zero and the common ticket budget $K$. Compute the
two integer bounds of `window`. Both are attainable; between them a particular set
of labeled tickets is realizable exactly when its size has the lower bound's parity.
In particular all cuts can close around a cycle exactly when the lower bound is zero.
No independent choices of endpoint counts or rational mixture of cuts are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan describes separated endpoints for individual cuts. The
sharp corridor, all intermediate realizations and integral cycle closure are derived here. -/
theorem realize (K : ℕ) (L : List ℕ) (size : ∀ a ∈ L, a ≤ K) :
    let W := window K L
    ((∀ T,reach K L T ↔ W.1≤T.card ∧ (T.card:ℤ)≤W.2 ∧ ((T.card:ℤ)-W.1)%2=0) ∧
      (∃ S T,reach K L S ∧ reach K L T ∧ (S.card:ℤ)=W.1 ∧ (T.card:ℤ)=W.2)) ∧
        (reach K L ∅ ↔ W.1=0) := by
  classical
  intro W
  have step (T : Finset (Fin K)) (j a : ℕ) : (∃ S : Finset (Fin K),S.card=j ∧
      (S\T).card+(T\S).card=a) ↔ a≤j+T.card ∧ j≤a+T.card ∧ T.card≤a+j ∧
        a+j+T.card≤2*K ∧ (j+T.card-a)%2=0 := by
    constructor
    · rintro ⟨S,rfl,e⟩
      have v := card_sdiff_add_card_inter S T; have u := card_sdiff_add_card_inter T S
      rw [inter_comm T S] at u; have z := card_union_add_card_inter S T
      have b : (S∪T).card≤K := by simpa using card_le_univ (S∪T)
      omega
    · rintro ⟨p,q,r,s,t⟩; let c := (j+T.card-a)/2
      obtain ⟨U,u,uc⟩ := exists_subset_card_eq (show c≤T.card by dsimp [c]; omega)
      have ct := card_sdiff_add_card_eq_card (subset_univ T); rw [card_univ,Fintype.card_fin] at ct
      obtain ⟨V,v,vc⟩ := exists_subset_card_eq (show j-c≤(univ\T).card by dsimp [c]; omega)
      have d : Disjoint U V := disjoint_left.mpr (fun i h h' ↦ (mem_sdiff.mp (v h')).2 (u h))
      have inter : (U∪V)∩T=U := by
        ext i; simp only [mem_inter,mem_union]; constructor
        · rintro ⟨h|h,m⟩
          · exact h
          · exact ((mem_sdiff.mp (v h)).2 m).elim
        · exact fun h ↦ ⟨.inl h,u h⟩
      refine ⟨U∪V,?_,?_⟩
      · rw [card_union_of_disjoint d,uc,vc]; dsimp [c]; omega
      · have z := card_sdiff_add_card_inter (U∪V) T; have y := card_sdiff_add_card_inter T (U∪V)
        rw [inter_comm,inter,uc] at y
        rw [inter,uc,card_union_of_disjoint d,uc,vc] at z; dsimp [c] at *; omega
  have main (L : List ℕ) (ok : ∀ a∈L,a≤K) : let w := window K L
      0≤w.1 ∧ w.1≤w.2 ∧ w.2≤K ∧ (w.2-w.1)%2=0 ∧ ∀ T,reach K L T ↔
        w.1≤T.card ∧ (T.card:ℤ)≤w.2 ∧ ((T.card:ℤ)-w.1)%2=0 := by
    induction L with
    | nil => simp [window,reach,Finset.card_eq_zero]
    | cons a L ih =>
      have ak := ok a (by simp)
      obtain ⟨l,h,cap,par,old⟩ := ih (fun b hb ↦ ok _ (List.mem_cons_of_mem _ hb))
      generalize e : window (K:ℤ) L=w at *; obtain ⟨lo,hi⟩ := w; simp only at l h cap par old
      simp only [window,e]; refine ⟨by omega,by omega,by omega,by omega,?_⟩; intro T
      have tk : T.card≤K := by simpa using card_le_univ T
      constructor
      · rintro ⟨S,r,c⟩; have p := (old S).mp r; have v := (step T S.card a).mp ⟨S,rfl,c⟩; omega
      · intro t; let J : ℤ := max lo (max ((T.card:ℤ)-a) ((a:ℤ)-T.card))
        have jp : 0≤J := by dsimp [J]; omega
        let j := J.toNat; have jc : (j:ℤ)=J := Int.toNat_of_nonneg jp
        obtain ⟨S,c,hit⟩ := (step T j a).mpr (by dsimp only [J] at jc; omega)
        exact ⟨S,(old S).mpr (by rw [c]; dsimp only [J] at jc; omega),hit⟩
  obtain ⟨l,h,cap,par,all⟩ := main L size; change _≤W.1 at l; change W.1≤W.2 at h
  have atW z (p : W.1≤z) (q : z≤W.2) (r : (z-W.1)%2=0) : ∃ T,reach K L T ∧ (T.card:ℤ)=z := by
    have nz : 0≤z := l.trans p
    have b : z.toNat≤K := by change W.2≤K at cap; omega
    obtain ⟨T,_,c⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin K))) (n := z.toNat)
      (by simpa only [card_univ,Fintype.card_fin] using b)
    have eq : (T.card:ℤ)=z := by rw [c,Int.toNat_of_nonneg nz]
    exact ⟨T,(all T).mpr (by rw [eq]; exact ⟨p,q,r⟩),eq⟩
  obtain ⟨S,ss,cs⟩ := atW _ le_rfl h (by simp); obtain ⟨T,st,ct⟩ := atW _ h le_rfl par
  refine ⟨⟨all,S,T,ss,st,cs,ct⟩,?_⟩; constructor
  · intro e; have z := ((all ∅).mp e).1; change W.1≤(0:ℤ) at z; exact le_antisymm z l
  · intro e; apply (all ∅).mpr; change W.1≤(0:ℤ) ∧ 0≤W.2 ∧ (0-W.1)%2=0
    rw [e]; exact ⟨le_rfl,l.trans h,by decide⟩

end MathlibExt.Combinatorics.CutTicketParityCorridor
