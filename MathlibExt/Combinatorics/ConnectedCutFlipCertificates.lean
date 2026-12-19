/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Connected flip witnesses for cut improvements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
Vadhan defines MaxCut and gives a greedy construction. The local move test, including signed
weights, and its connected witnesses are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ConnectedCutFlipCertificates
open Finset
variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- **Weighted cut score.** Assign one Boolean side to each vertex and sum the weights of
edges whose endpoints differ. Oriented edge indices allow arbitrary parallel copies; a loop
always has zero contribution. Weights may be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
Vadhan defines the unweighted cut objective. This signed weight notation is local. -/
noncomputable def score (a b : E → V) (w : E → ℝ) (c : V → Bool) :=
  ∑ e, if c (a e) = c (b e) then 0 else w e

/-- **Flip a vertex set.** Negate the current side on the given finite set and do not
change any other vertex. Only edges with exactly one flipped endpoint can change status.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
The source constructs a cut by sequentially placing vertices. Simultaneous changes to an existing
cut are considered here. -/
def flip (c : V → Bool) (S : Finset V) (x : V) := if x ∈ S then !(c x) else c x

/-- **Cut gain from a simultaneous flip.** For a finite edge table and a finite move set,
the change is a signed boundary sum: an edge crossing the move boundary earns its weight
when its original endpoints agree and loses its weight otherwise. Edges internal to the
move set, even if their endpoints originally disagree, contribute zero to the change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
The signed boundary gain of a local move is derived here from the book's cut objective. -/
theorem boundary (a b : E → V) (w : E → ℝ) (c : V → Bool) (S : Finset V) :
    score a b w (flip c S) - score a b w c = ∑ e,
      if (a e ∈ S) = (b e ∈ S) then 0 else if c (a e)=c (b e) then w e else -w e := by
  classical
  unfold score; rw [← sum_sub_distrib]; apply sum_congr rfl; intro e _
  by_cases l : a e ∈ S <;> by_cases r : b e ∈ S <;>
    cases x : c (a e) <;> cases y : c (b e) <;> simp [flip,l,r,x,y]

/-- **Connected move set.** A finite nonempty vertex set is connected when every split
into a nonempty part and a nonempty remainder has an edge joining them in either orientation.
This is graph connectivity on the induced vertex set; zero-weight edges can still join parts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
The book asks about ordinary path reachability in Problem 2.40. This finite
no-separating-partition test is used here. -/
def Connected (a b : E → V) (S : Finset V) := S.Nonempty ∧ ∀ T ⊆ S, T.Nonempty →
  (S \ T).Nonempty → ∃ e, (a e ∈ T ∧ b e ∈ S \ T) ∨ (b e ∈ T ∧ a e ∈ S \ T)

private lemma additive (a b : E → V) (w : E → ℝ) (c : V → Bool) (S T : Finset V) (sub : T ⊆ S)
    (sep : ∀ e, ¬((a e ∈ T ∧ b e ∈ S \ T) ∨ (b e ∈ T ∧ a e ∈ S \ T))) :
    score a b w (flip c S)-score a b w c = (score a b w (flip c T)-score a b w c) +
      (score a b w (flip c (S \ T))-score a b w c) := by
  classical
  simp_rw [boundary]; rw [← sum_add_distrib]; apply sum_congr rfl; intro e _
  have h := sep e; simp only [mem_sdiff] at *
  by_cases l : a e ∈ T <;> by_cases r : b e ∈ T <;> by_cases u : a e ∈ S <;>
    by_cases v : b e ∈ S <;> simp_all <;> grind

/-- **Every improving move has a connected improving submove.** For a weighted finite edge
set and any current cut, if flipping a finite vertex set strictly raises the score then a
connected subset of those same vertices raises it strictly. Thus a budget on the number of
vertices need only test connected moves. No nonnegativity, degree bound, or assumption about
the current cut being locally stable is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32; §3.4.2, Algorithm 3.17, p. 61.
Vadhan analyzes a greedy construction of a cut. This reduction of bounded move certificates to
connected witnesses is derived here. -/
theorem witness (a b : E → V) (w : E → ℝ) (c : V → Bool) (S : Finset V)
    (h : score a b w c < score a b w (flip c S)) :
    ∃ T ⊆ S, Connected a b T ∧ score a b w c < score a b w (flip c T) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have ns : S.Nonempty := by
      by_contra! empty; have eq : flip c S = c := by funext i; simp [flip,empty]
      rw [eq] at h; exact (lt_irrefl _ h)
    by_cases conn : Connected a b S
    · exact ⟨S,Subset.rfl,conn,h⟩
    · obtain ⟨T,sub,nt,nr,no⟩ : ∃ T ⊆ S, T.Nonempty ∧ (S \ T).Nonempty ∧
          ∀ e, ¬((a e ∈ T ∧ b e ∈ S \ T) ∨ (b e ∈ T ∧ a e ∈ S \ T)) := by
        unfold Connected at conn
        push Not at conn
        obtain ⟨T,sub,nt,nr,no⟩ := conn ns
        refine ⟨T,sub,nt,nr,?_⟩; intro e; rintro (⟨l,r⟩|⟨l,r⟩)
        · exact (no e).1 l r
        · exact (no e).2 l r
      have eq := additive a b w c S T sub no
      have pick (U : Finset V) (lt : U ⊂ S) (good : score a b w c < score a b w (flip c U)) :
          ∃ T ⊆ S, Connected a b T ∧ score a b w c < score a b w (flip c T) := by
        obtain ⟨T,tu,hT,g⟩ := ih U lt good; exact ⟨T,tu.trans lt.subset,hT,g⟩
      by_cases gt : score a b w c < score a b w (flip c T)
      · apply pick T _ gt; exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e ↦ by simp [e] at nr⟩
      · apply pick (S \ T) _ (by linarith)
        obtain ⟨i,hi⟩ := nt; exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨i,sub hi,by simp [hi]⟩

end MathlibExt.Combinatorics.ConnectedCutFlipCertificates
