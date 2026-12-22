/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # The least starting point of two consecutive quadratic residues -/

namespace MetaMathlibExt
private def answer (r : ℕ) := if r%8=1 ∨ r%8=7 then 1 else if r%12=1 ∨ r%12=11 then 3
  else if r%5=1 ∨ r%5=4 then 4 else if (r%7=1 ∨ r%7=2 ∨ r%7=4) ↔ r%4=1 then 6 else 9
private def pair (p a : ℕ) [Fact p.Prime] : Prop := legendreSym p a=1 ∧ legendreSym p (a+1)=1
private lemma symbols (p : ℕ) [Fact p.Prime] (P : 7 < p) :
    legendreSym p 2=(if p%8=1 ∨ p%8=7 then 1 else -1) ∧
    legendreSym p 3=(if p%12=1 ∨ p%12=11 then 1 else -1) ∧
    legendreSym p 5=(if p%5=1 ∨ p%5=4 then 1 else -1) ∧
    legendreSym p 7=(if ((p%7=1 ∨ p%7=2 ∨ p%7=4) ↔ p%4=1) then 1 else -1) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have pr := (Fact.out : p.Prime); have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have m4 : p%4=1 ∨ p%4=3 := by omega
  have small (d : ℕ) (h : d.Prime) (l : d<p) : p%d≠0 := by
    intro M; have D := Nat.dvd_of_mod_eq_zero M; exact h.ne_one
      ((Nat.dvd_prime pr).mp D |>.resolve_right (by omega))
  have n3 := small 3 (by decide) (by omega); have n5 := small 5 (by decide) (by omega)
  have n7 := small 7 (by decide) P
  have flip (q : ℕ) [Fact q.Prime] (Q : q%4=3) : legendreSym p q=
      if p%4=1 then legendreSym q p else -legendreSym q p := by
    rcases m4 with H|H
    · simp only [ite_eq_left H]
      exact (legendreSym.quadratic_reciprocity_one_mod_four H (by omega)).symm
    · simp only [ite_eq_right (by omega : p%4≠1)]
      exact legendreSym.quadratic_reciprocity_three_mod_four Q H
  have mod (q : ℕ) [Fact q.Prime] : legendreSym q p=legendreSym q (p%q:ℕ) := by
    simpa only [Int.natCast_mod] using legendreSym.mod q (p:ℤ)
  refine ⟨by rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]; simp [odd],?_,?_,?_⟩
  · rw [show (3:ℤ)=((3:ℕ):ℤ) by rfl,flip 3 (by decide),mod]
    have c : ∀ r : Fin 12, r.val%2=1 → r.val%3≠0 →
        (if r.val%4=1 then legendreSym 3 (r.val%3:ℕ) else -legendreSym 3 (r.val%3:ℕ))=
        (if r.val=1 ∨ r.val=11 then 1 else -1) := by decide +kernel
    simpa only [Nat.mod_mod_of_dvd p (by decide : 2∣12),Nat.mod_mod_of_dvd p (by decide : 3∣12),
      Nat.mod_mod_of_dvd p (by decide : 4∣12)] using c ⟨p%12,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mod_of_dvd p (by decide : 2∣12)] using odd)
      (by simpa only [Nat.mod_mod_of_dvd p (by decide : 3∣12)] using n3)
  · rw [show (5:ℤ)=((5:ℕ):ℤ) by rfl,legendreSym.quadratic_reciprocity_one_mod_four (p:=5)
      (by decide) (by omega),mod]
    have H := Nat.mod_lt p (by decide : 0<5)
    interval_cases M : p%5 <;> first | omega | decide +kernel
  · rw [show (7:ℤ)=((7:ℕ):ℤ) by rfl,flip 7 (by decide),mod]
    have H := Nat.mod_lt p (by decide : 0<7); rcases m4 with g|g <;> rw [g] <;>
      interval_cases M : p%7 <;> first | omega | decide +kernel
private lemma least (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    IsLeast {a : ℕ | 0<a ∧ pair p a} (answer p) := by
  rcases hp.eq_or_lt with eq|P
  · subst p; change _ ∧ _; refine ⟨⟨by decide,?_⟩,fun j J ↦ J.1⟩
    change legendreSym 7 1=1 ∧ legendreSym 7 2=1; norm_num
  obtain ⟨A,B,C,D⟩ := symbols p P
  have prod (a b : ℕ) : legendreSym p ↑(a*b)=legendreSym p a*legendreSym p b := by
    rw [Nat.cast_mul,legendreSym.mul]
  have e1 : legendreSym p 1=1 := legendreSym.at_one p
  have e4 : legendreSym p 4=legendreSym p 2*legendreSym p 2 := prod 2 2
  have e6 : legendreSym p 6=legendreSym p 2*legendreSym p 3 := prod 2 3
  have e8 : legendreSym p 8=legendreSym p 2*legendreSym p 4 := prod 2 4
  have e9 : legendreSym p 9=legendreSym p 3*legendreSym p 3 := prod 3 3
  have e10 : legendreSym p 10=legendreSym p 2*legendreSym p 5 := prod 2 5
  let pred (j : ℕ) := legendreSym p j=1 ∧ legendreSym p (j+1:ℕ)=1
  have answerLe : answer p ≤ 9 := by unfold answer; split_ifs <;> decide
  have certificate : (0 < answer p ∧ pred (answer p)) ∧
      ∀ i : Fin 10, 0 < i.val → pred i.val → answer p ≤ i.val := by
    by_cases a : p%8=1 ∨ p%8=7 <;> by_cases b : p%12=1 ∨ p%12=11 <;>
      by_cases c : p%5=1 ∨ p%5=4 <;> by_cases d : ((p%7=1 ∨ p%7=2 ∨ p%7=4) ↔ p%4=1) <;>
      simp only [a,b,c,d,ite_true,ite_false] at A B C D <;> constructor
    all_goals first
    | intro i; fin_cases i <;> norm_num [answer,pred,a,b,c,d,e1,e4,e6,e8,e9,e10,A,B,C,D]
    | norm_num [answer,pred,a,b,c,d,e1,e4,e6,e8,e9,e10,A,B,C,D]
  refine ⟨⟨certificate.1.1,?_,?_⟩,?_⟩
  · exact certificate.1.2.1
  · simpa only [Nat.cast_add,Nat.cast_one] using certificate.1.2.2
  · intro a ha; by_contra! H
    exact (Nat.not_le.mpr H) (certificate.2 ⟨a,by omega⟩ ha.1 ⟨ha.2.1,by
      simpa only [Nat.cast_add,Nat.cast_one] using ha.2.2⟩)

/-- **The first pair of consecutive nonzero squares has one of five possible starting points.**
For a prime $p\ge7$, the least $n\ge1$ with $n$ and $n+1$ both nonzero squares modulo $p$ is one of
$1,3,4,6,9$, so $9$ is a sharp bound. It is given by $r=p\bmod 840$ through ordered tests: $1$ if
$r\equiv\pm1\pmod 8$; else $3$ if $r\equiv\pm1\pmod{12}$; else $4$ if $r\equiv\pm1\pmod 5$; else $6$
if $r\bmod 7\in\{1,2,4\}$ exactly when $r\equiv1\pmod 4$; else $9$. These values occur on
$96,48,24,12,12$ of the $192$ unit classes modulo $840$, and the least primes $p\ge7$ giving the
starts $1,3,4,6,9$ are $7,11,19,53,43$ respectively.

Source: K. Conrad, [*Quadratic residue patterns modulo a prime*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf),
Example 2.2, pp. 4–5, for the three witness pairs. The least starts and counts are derived here. -/
public theorem
  the_first_pair_of_consecutive_quadratic_residues_is_determined_modulo_eight_hundred_forty :
    let a (r : ℕ) := if r%8=1 ∨ r%8=7 then 1 else if r%12=1 ∨ r%12=11 then 3
      else if r%5=1 ∨ r%5=4 then 4 else if ((r%7=1 ∨ r%7=2 ∨ r%7=4) ↔ r%4=1) then 6 else 9
    (∀ p : ℕ, p.Prime → 7≤p → IsLeast {n : ℕ | 0<n ∧ (n:ZMod p)≠0 ∧ IsSquare (n:ZMod p) ∧
      (n+1:ZMod p)≠0 ∧ IsSquare (n+1:ZMod p)} (a (p%840))) ∧
    (∀ i : Fin 5, ((Finset.range 840).filter fun r ↦
      r.Coprime 840 ∧ a r=(![1,3,4,6,9]:Fin 5 → ℕ) i).card=
      (![96,48,24,12,12]:Fin 5 → ℕ) i) ∧ ∀ i : Fin 5,
      IsLeast {p : ℕ | p.Prime ∧ 7≤p ∧ a (p%840)=(![1,3,4,6,9]:Fin 5 → ℕ) i}
        ((![7,11,19,53,43]:Fin 5 → ℕ) i) := by
  have e (p : ℕ) : answer (p%840)=answer p := by
    unfold answer; simp only [Nat.mod_mod_of_dvd p (by decide : 8∣840),
      Nat.mod_mod_of_dvd p (by decide : 12∣840),
      Nat.mod_mod_of_dvd p (by decide : 5∣840),Nat.mod_mod_of_dvd p (by decide : 7∣840),
      Nat.mod_mod_of_dvd p (by decide : 4∣840)]
  dsimp only; constructor
  · intro p P hp; let _ : Fact p.Prime := ⟨P⟩
    change IsLeast _ (answer (p%840)); rw [e]
    have iff' (z : ℤ) : legendreSym p z=1 ↔ (z:ZMod p)≠0 ∧ IsSquare (z:ZMod p) := by
      by_cases h : (z:ZMod p)=0
      · simp [h,(legendreSym.eq_zero_iff p z).mpr h]
      · simp [h,legendreSym.eq_one_iff p h]
    convert least p hp using 1; ext n
    simp only [Set.mem_ofPred_eq,pair,iff',Int.cast_add,Int.cast_one,Int.cast_natCast]; tauto
  · refine ⟨by decide +kernel,?_⟩; intro i
    let x (i : Fin 5) : ℕ := ![7,11,19,53,43] i; let v (i : Fin 5) : ℕ := ![1,3,4,6,9] i
    have P : ∀ i, (x i).Prime ∧ 7≤x i ∧ answer ((x i)%840)=v i := by decide
    have M : ∀ i, ∀ p : Fin 54, p.val.Prime → 7≤p.val → answer (p.val%840)=v i → x i≤p.val := by
      decide +kernel
    refine ⟨P i,?_⟩; rintro p ⟨pr,lo,eq⟩; change x i≤p; by_contra! H
    have bound := (show ∀ i, x i<54 by decide) i
    exact (Nat.not_le.mpr H) (M i ⟨p,by omega⟩ pr lo eq)

end MetaMathlibExt
