/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Incomplete local counts of error-free windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing sites.
The spatial clean-window completion criterion is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PuncturedCleanWindowSpectrum

/-- **Window counts at widths one through six from a clean-run inventory.** The first
four parameters count runs of exact lengths one through four. Every remaining run
is represented by its length minus five in the list $T$. A run of length $l$ contains
$\max(0,l+1-j)$ clean starts at width $j$. Runs are separated by at least one error;
placing such separators between the recorded runs realizes the inventory in a word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. This local clean-window measurement on the mismatch pattern is defined here. -/
def scan (a b c d : ℕ) (T : List ℕ) :=
  let f := T.sum; let e := T.length+f; let z := d+T.length+e
  let w := c+d+T.length+z; let v := b+c+d+T.length+w
  (a+b+c+d+T.length+v,v,w,z,e,f)

/-- **Two erased widths have a joint sharp completion criterion with a tail-capacity cut.**
The clean counts at widths one, two, four and six are $A,B,D,F$. The possible
width-three and width-five counts $C,E$ form an integer region: the consecutive
first losses must be nonincreasing and nonnegative, and $F$ units of excess length
must fit into the $E-F$ long runs with per-run budget $J$. A fully bounded run list
exists whenever these inequalities hold. Projecting away width five yields the exact
integer interval for width three below, provided the common tail cut holds at the
largest permitted width-five count. No positivity of any observed count is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses relative Hamming distance to describe errors. The sharp
partial-data window region and its one-width projection are derived here. -/
theorem complete (J A B D F : ℕ) :
    let ok := fun C E ↦ ∃ a b c d T,(∀ x∈T,x≤J) ∧ scan a b c d T=(A,B,C,D,E,F)
    let top := (D+F)/2
    (∀ C E,ok C E ↔ F≤E ∧ 2*E≤D+F ∧ 2*D≤C+E ∧ 2*C≤B+D ∧ 2*B≤A+C ∧ F≤(E-F)*J) ∧
      (∀ C,(∃ E,ok C E) ↔ F≤top ∧ F≤(top-F)*J ∧ 2*D≤C+top ∧ 2*C≤B+D ∧ 2*B≤A+C) := by
  intro ok top
  have fill m s (able : s≤m*J) : ∃ T : List ℕ,T.length=m ∧ T.sum=s ∧ ∀ x∈T,x≤J := by
    induction m generalizing s with
    | zero => simp only [Nat.zero_mul,Nat.le_zero] at able; exact ⟨[],rfl,by simp [able],by simp⟩
    | succ m ih =>
      rw [Nat.succ_mul] at able
      obtain ⟨T,n,u,p⟩ := ih (s-min s J) (by omega)
      refine ⟨min s J::T,by simp [n],by simp [u],?_⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl|h
      · exact min_le_right ..
      · exact p _ h
  have bound (T : List ℕ) (p : ∀ t∈T,t≤J) : T.sum≤T.length*J := by
    induction T with
    | nil => simp
    | cons a T ih =>
      have q := ih (fun x hx ↦ p _ (List.mem_cons_of_mem _ hx)); have h := p a (by simp)
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have whole C E : ok C E ↔ F≤E ∧ 2*E≤D+F ∧ 2*D≤C+E ∧ 2*C≤B+D ∧ 2*B≤A+C ∧ F≤(E-F)*J := by
    constructor
    · rintro ⟨a,b,c,d,T,p,h⟩; simp only [scan,Prod.mk.injEq] at h
      obtain ⟨r,s,u,v,w,f⟩ := h; have m : E-F=T.length := by omega
      rw [m]; have z := bound T p; omega
    · rintro ⟨lo,hi,e,d,c,cap⟩; obtain ⟨T,m,f,p⟩ := fill (E-F) F cap
      refine ⟨A+C-2*B,B+D-2*C,C+E-2*D,D+F-2*E,T,p,?_⟩
      have h4 : (D+F-2*E)+(E-F)+E=D := by omega
      have h3 : (C+E-2*D)+(D+F-2*E)+(E-F)+D=C := by omega
      have h2 : (B+D-2*C)+(C+E-2*D)+(D+F-2*E)+(E-F)+C=B := by omega
      have h1 : (A+C-2*B)+(B+D-2*C)+(C+E-2*D)+(D+F-2*E)+(E-F)+B=A := by omega
      simp only [scan,m,f,show E-F+F=E by omega,h4,h3,h2,h1]
  refine ⟨whole,?_⟩; intro C; constructor
  · rintro ⟨E,h⟩; obtain ⟨lo,hi,e,d,c,cap⟩ := (whole _ _).mp h
    have le : E≤top := by dsimp [top]; omega
    exact ⟨lo.trans le,cap.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right le _)),by omega,d,c⟩
  · rintro ⟨lo,cap,e,d,c⟩; exact ⟨top,(whole _ _).mpr ⟨lo,by dsimp [top]; omega,e,d,c,cap⟩⟩

end MathlibExt.InformationTheory.PuncturedCleanWindowSpectrum
