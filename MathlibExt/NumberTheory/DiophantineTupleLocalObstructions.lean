/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic

/-!
# Congruence restrictions on positive Diophantine tuples

## References

* M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining smaller
  elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, p. 1 (defining condition).
-/

namespace MetaMathlibExt

private lemma compatible (a b d : ℕ) (hd : 0 < d) (h : IsSquare (a * b + 1)) :
    ∃ z : Fin d, ((a % d) * (b % d) + 1) % d = (z.val * z.val) % d := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨r % d, Nat.mod_lt _ hd⟩, ?_⟩
  change _ = (r % d * (r % d)) % d
  rw [← Nat.mul_mod]; rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.add_mod, hr]

/-- **Restrictions modulo three and four on a Diophantine pair.** If $ab+1$ is a square,
then $a\equiv2\pmod4$ implies $4\mid b$. If neither integer is divisible by four, they
cannot be congruent modulo four. Likewise, if $3\nmid a$, then $b$ cannot have the same
residue modulo three as $a$.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, p. 1;
the restrictions are derived here from the defining square condition. -/
public theorem diophantine_pair_residue_obstructions {a b : ℕ} (h : IsSquare (a * b + 1)) :
    (a % 4 = 2 → 4 ∣ b) ∧ (¬4 ∣ a → a % 4 ≠ b % 4) ∧ (¬3 ∣ a → a % 3 ≠ b % 3) := by
  have T : ∀ x y z : Fin 8, (x.val*y.val+1)%8 = (z.val*z.val)%8 →
      (x.val % 4 = 2 → y.val % 4 = 0) ∧ (x.val % 4 ≠ 0 → x.val % 4 ≠ y.val % 4) := by decide
  obtain ⟨z,hz⟩ := compatible a b 8 (by decide) h
  have H := T ⟨a%8,Nat.mod_lt _ (by decide)⟩ ⟨b%8,Nat.mod_lt _ (by decide)⟩ z hz
  have T' : ∀ x y z : Fin 3, (x.val*y.val+1)%3 = (z.val*z.val)%3 →
      x.val ≠ 0 → x.val ≠ y.val := by decide
  obtain ⟨w,hw⟩ := compatible a b 3 (by decide) h
  have H' := T' ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩ w hw
  dsimp only at H H'; omega

/-- **At most two exceptional elements modulo three or four.** In a finite set of natural
numbers with $ab+1$ square for each pair of distinct members, at most two members are not
divisible by three, and at most two are not divisible by four. In particular each triple
has a multiple of three and a multiple of four; these may be different members.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, p. 1;
the two cardinality bounds are derived here from the defining square condition. -/
public theorem diophantine_tuple_residue_counts {S : Finset ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → IsSquare (a * b + 1)) :
    (S.filter (fun a ↦ ¬3 ∣ a)).card ≤ 2 ∧ (S.filter (fun a ↦ ¬4 ∣ a)).card ≤ 2 := by
  have pair {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : IsSquare (a*b+1) := by
    rcases lt_or_gt_of_ne hab with hl|hl
    · exact h _ ha _ hb hl
    · simpa only [mul_comm b a] using h _ hb _ ha hl
  have main (d : ℕ) (hd : d = 3 ∨ d = 4) : (S.filter (fun a ↦ ¬d ∣ a)).card ≤ 2 := by
    by_contra! H
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp H
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    have AB := diophantine_pair_residue_obstructions (pair ha hb hab)
    have AC := diophantine_pair_residue_obstructions (pair ha hc hac)
    have BC := diophantine_pair_residue_obstructions (pair hb hc hbc)
    have BA := diophantine_pair_residue_obstructions (pair hb ha hab.symm)
    have CA := diophantine_pair_residue_obstructions (pair hc ha hac.symm)
    rcases hd with rfl | rfl
    · have h₁ := AB.2.2 ha'; have h₂ := AC.2.2 ha'; have h₃ := BC.2.2 hb'
      clear AB AC BC BA CA
      omega
    · have h₁ := AB.2.1 ha'; have h₂ := AC.2.1 ha'; have h₃ := BC.2.1 hb'
      have h₄ : a % 4 ≠ 2 := fun he ↦ hb' (AB.1 he)
      have h₅ : b % 4 ≠ 2 := fun he ↦ ha' (BA.1 he)
      have h₆ : c % 4 ≠ 2 := fun he ↦ ha' (CA.1 he)
      clear AB AC BC BA CA
      omega
  exact ⟨main 3 (Or.inl rfl), main 4 (Or.inr rfl)⟩

end MetaMathlibExt
