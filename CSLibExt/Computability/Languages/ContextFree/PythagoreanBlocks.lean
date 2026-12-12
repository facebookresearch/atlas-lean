/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping
public import CSLibExt.Computability.Languages.ContextFree.Regular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered blocks with Pythagorean lengths

A short pump cannot reach both outer blocks. On the other hand, pumping a scaled $(3,4,5)$
triple while preserving the square identity forces the added letter counts to point along the
same ray. A nonempty pump cannot do both.
-/

namespace Cslib.Language

/-- **A language defined by three block lengths.**
Use the alphabet $\{0,1,2\}$, representing $a,b,c$ in that order. If $m,n,k$ count the three
letters of a word, it belongs exactly when it consists of $m$ zeros, then $n$ ones, then $k$
twos, and $m^2+n^2=k^2$. All three lengths are nonnegative integers, so blocks may be empty.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.20(5), p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a pumping-lemma proof of nonregularity for ordered blocks with nonnegative
Pythagorean lengths. The stated alphabet encoding of that language is defined here. -/
@[expose] public def pythagoreanBlocks : Language (Fin 3) :=
  {w | w = List.replicate (w.count 0) 0 ++ List.replicate (w.count 1) 1 ++
      List.replicate (w.count 2) 2 ∧ (w.count 0)^2 + (w.count 1)^2 = (w.count 2)^2}

private abbrev blocks (m n k : ℕ) : List (Fin 3) :=
  List.replicate m 0 ++ List.replicate n 1 ++ List.replicate k 2

-- A window no longer than the middle block fits in one of the two adjacent pairs of blocks.
private theorem localWindow {α : Type*} {A B C pre mid post : List α}
    (eq : pre ++ mid ++ post = A ++ B ++ C) (short : mid.length ≤ B.length) :
    mid ⊆ A ++ B ∨ mid ⊆ B ++ C := by
  by_cases starts : pre.length ≤ A.length
  · left
    have pref := List.prefix_of_prefix_length_le (show (pre ++ mid) <+: A ++ B ++ C from ⟨post, eq⟩)
      (List.prefix_append (A ++ B) C) (by simp only [List.length_append]; omega)
    exact fun _ h => pref.subset (List.mem_append_right pre h)
  · right
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    have suf := List.suffix_of_suffix_length_le
      (show (mid ++ post) <:+ A ++ B ++ C from ⟨pre, by simpa only [List.append_assoc] using eq⟩)
      (show (B ++ C) <:+ A ++ B ++ C from ⟨A, List.append_assoc .. |>.symm⟩)
      (by simp only [List.length_append]; omega)
    exact fun _ h => suf.subset (List.mem_append_left post h)

-- Two extra pump settings determine the quadratic and linear coefficients separately.
private theorem increments {p u v w : ℕ} (hp : 0 < p)
    (good : ∀ r : ℕ, (3*p + r*u)^2 + (4*p + r*v)^2 = (5*p + r*w)^2) :
    3*u + 4*v = 5*w ∧ 4*u = 3*v := by
  have one := good 1
  have two := good 2
  have scaled : p * (3*u + 4*v) = p * (5*w) := by nlinarith only [one, two]
  have lin := Nat.eq_of_mul_eq_mul_left hp scaled
  have quad : u^2 + v^2 = w^2 := by nlinarith only [one, two]
  have linZ : 3*(u : ℤ) + 4*(v : ℤ) = 5*(w : ℤ) := by exact_mod_cast lin
  have quadZ : (u : ℤ)^2 + (v : ℤ)^2 = (w : ℤ)^2 := by exact_mod_cast quad
  have perp : (4*(u : ℤ) - 3*(v : ℤ))^2 = 0 := by
    nlinarith only [congrArg (fun z : ℤ => z^2) linZ, quadZ]
  exact ⟨lin, by have := sq_eq_zero_iff.mp perp; omega⟩

private def pumped (r : ℕ) (u v x y z : List (Fin 3)) :=
  u ++ (List.replicate r v).flatten ++ x ++ (List.replicate r y).flatten ++ z

private theorem pumped_count (r : ℕ) (u v x y z : List (Fin 3)) (a : Fin 3) :
    (pumped (r+1) u v x y z).count a = (u ++ v ++ x ++ y ++ z).count a + r * (v ++ y).count a := by
  simp [pumped, List.count_flatten, Nat.add_mul, Nat.mul_add]; ring

/-- **Pythagorean block lengths cannot be enforced by a context-free grammar.**
Over the three symbols $a,b,c$ (encoded by $0,1,2$), take the ordered words $a^m b^n c^k$ with
$m,n,k$ nonnegative integers satisfying $m^2+n^2=k^2$. No context-free grammar generates exactly
these words, including those with empty blocks.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.20(5), p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a pumping-lemma proof of nonregularity for ordered blocks with nonnegative
Pythagorean lengths. Non-context-freeness, including the zero-length cases, is stronger and is
proved here. -/
public theorem pythagoreanBlocks_not_isContextFree : ¬ pythagoreanBlocks.IsContextFree := by
  intro h
  obtain ⟨p, hp, pump⟩ := IsContextFree.pumping h
  let W := blocks (3*p) (4*p) (5*p)
  have mem : W ∈ pythagoreanBlocks := by
    change W = blocks (W.count 0) (W.count 1) (W.count 2) ∧ _
    simp [W, blocks, List.count_replicate]; ring
  obtain ⟨u, v, x, y, z, splitW, nonempty, short, all⟩ := pump W mem (by simp [W]; omega)
  let d := fun a : Fin 3 => (v ++ y).count a
  have counts (r) (i : Fin 3) : (pumped (r+1) u v x y z).count i = W.count i + r * d i := by
    rw [pumped_count, ← splitW]
  have good (r : ℕ) : (3*p + r*d 0)^2 + (4*p + r*d 1)^2 = (5*p + r*d 2)^2 := by
    have law := (all (r+1)).2
    change ((pumped (r+1) u v x y z).count 0)^2 + ((pumped (r+1) u v x y z).count 1)^2 =
      ((pumped (r+1) u v x y z).count 2)^2 at law
    rw [counts, counts, counts] at law
    simpa [W, blocks, List.count_replicate] using law
  obtain ⟨dot, parallel⟩ := increments hp good
  have sub : v ++ y ⊆ v ++ x ++ y := by
    intro a ha; simp only [List.mem_append] at *; tauto
  have absent : d 0 = 0 ∨ d 2 = 0 := by
    have cut : u ++ (v ++ x ++ y) ++ z = blocks (3*p) (4*p) (5*p) := by
      simpa only [W, blocks, List.append_assoc] using splitW.symm
    obtain left | right := localWindow cut
      (by simpa only [List.length_replicate] using short.trans (by omega : p ≤ 4*p))
    · right; apply List.count_eq_zero.mpr
      intro hm; simpa [List.mem_replicate] using left (sub hm)
    · left; apply List.count_eq_zero.mpr
      intro hm; simpa [List.mem_replicate] using right (sub hm)
  apply nonempty
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a
  apply List.count_eq_zero.mp
  change d a = 0
  have zeros : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by rcases absent with h0 | h2 <;> omega
  fin_cases a
  · exact zeros.1
  · exact zeros.2.1
  · exact zeros.2.2

/-- **The ordered Pythagorean language is nonregular.**
There is no finite automaton recognizing just the strings $a^m b^n c^k$ over $\{a,b,c\}$
for nonnegative integers $m,n,k$ with $m^2+n^2=k^2$. The letters are represented by $0,1,2$,
respectively, and the exponents specify consecutive block lengths.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.20(5), p. 87, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a pumping-lemma proof of nonregularity for ordered blocks with nonnegative
Pythagorean lengths. Here nonregularity is deduced from the stronger context-free impossibility. -/
public theorem pythagoreanBlocks_not_isRegular : ¬ pythagoreanBlocks.IsRegular :=
  fun h => pythagoreanBlocks_not_isContextFree (IsRegular.isContextFree h)

end Cslib.Language
