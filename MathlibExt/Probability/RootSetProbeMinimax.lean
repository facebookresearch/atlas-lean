/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimax identity probes without replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Vadhan bounds error for a uniform point.
The finite subset minimax game and its equality case are derived here; for univariate polynomials
the allowed root sets are attained by products of linear factors.
-/

@[expose] public section
namespace MathlibExt.Probability.RootSetProbeMinimax
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Miss weight on a root set.** A tester using $r$ distinct field points can be
represented by a ticket count for each $r$-subset of its finite grid. It misses when every
probed value is a root. For a one-sided adaptive tester with fixed random tape, use the
probe set encountered on the all-zero answer path; the calculation charges that transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Lemma 2.4 uses a uniform evaluation
point. This subset test gives the exact without-replacement combinatorics. -/
def miss (G : Finset A) (r : ℕ) (w : Finset A → ℕ) (Z : Finset A) :=
  ∑ T ∈ G.powersetCard r, if T ⊆ Z then w T else 0

private theorem extensions (G T : Finset A) (sub : T ⊆ G) (d : ℕ) (le : T.card ≤ d) :
    #((G.powersetCard d).filter (T ⊆ ·))=(G.card-T.card).choose (d-T.card) := by
  classical
  let V := (G \ T).powersetCard (d-T.card)
  have eq : ((G.powersetCard d).filter (T ⊆ ·)) = V.image (T ∪ ·) := by
    ext Z; simp only [mem_filter,mem_powersetCard,mem_image]; constructor
    · rintro ⟨⟨zg,sz⟩,tz⟩
      refine ⟨Z \ T,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset tz⟩
      · intro i hi; exact mem_sdiff.mpr ⟨zg (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
      · rw [card_sdiff_of_subset tz,sz]
    · rintro ⟨U,hu,rfl⟩; obtain ⟨small,c⟩ := mem_powersetCard.mp hu
      have dis : Disjoint T U := disjoint_left.mpr fun i ht ui ↦ (mem_sdiff.mp (small ui)).2 ht
      refine ⟨⟨union_subset sub (small.trans sdiff_subset),?_⟩,subset_union_left⟩
      rw [card_union_of_disjoint dis,c]; omega
  rw [eq,card_image_of_injOn,card_powersetCard,card_sdiff_of_subset sub]
  intro U hu V hv e; have a := (mem_powersetCard.mp hu).1; have b := (mem_powersetCard.mp hv).1
  ext i; have z := Finset.ext_iff.mp e i; simp only [mem_union] at z
  by_cases it : i ∈ T
  · have no (S : Finset A) (s : S ⊆ G \ T) : i ∉ S := fun m ↦ (mem_sdiff.mp (s m)).2 it
    simp [no _ a,no _ b]
  · simpa [it] using z

/-- **Minimax identity probing by uniform subsets.** On a finite field evaluation grid
with $r≤d≤N$, a polynomial in one variable with degree bounded by $d$ can realize any
$d$-subset as its root set there, by multiplying the corresponding linear factors. For
any finite probe-ticket weights some such root set catches at least the uniform tester's
miss fraction. The uniform tester misses on exactly $\binom d r$ subsets at every root set;
any design attaining its worst fraction must have equal miss weight at all these sets. The
integer certificate below is unnormalized and also applies to zero total ticket weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Vadhan bounds error via degree for
independent sampling. The exact finite-grid minimax comparison and balance condition for
correlated distinct probes are derived here. -/
theorem game (G : Finset A) (r d : ℕ) (rd : r ≤ d) (dg : d ≤ G.card) (w : Finset A → ℕ) :
    let R := G.powersetCard d; let Q := G.powersetCard r
    (∀ Z ∈ R,miss G r (fun _ ↦ 1) Z=d.choose r) ∧
      ∃ Z ∈ R, (∑ T ∈ Q,w T)*d.choose r ≤ Q.card*miss G r w Z ∧
        ((∑ T ∈ Q,w T)*d.choose r = Q.card*miss G r w Z ↔ ∀ Y ∈ R,miss G r w Y=miss G r w Z) := by
  classical
  intro R Q
  have uniform (Z : Finset A) (hz : Z ∈ R) : miss G r (fun _ ↦ 1) Z=d.choose r := by
    have s := mem_powersetCard.mp hz; unfold miss; rw [← card_filter]
    have eq : (G.powersetCard r).filter (· ⊆ Z) = Z.powersetCard r := by
      ext T; simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨h.1.trans s.1,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,s.2]
  have sum (v : Finset A → ℕ) : (∑ Z ∈ R,miss G r v Z) = (G.card-r).choose (d-r)*(∑ T ∈ Q,v T) := by
    unfold miss; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro T ht
    obtain ⟨tg,tc⟩ := mem_powersetCard.mp ht; rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [extensions G T tg d (tc ▸ rd),tc]; simp
  have double := sum (fun _ ↦ 1); rw [sum_eq_card_nsmul uniform] at double
  simp only [sum_const,nsmul_eq_mul,mul_one] at double
  have rp : 0 < R.card := by dsimp [R]; rw [card_powersetCard]; exact Nat.choose_pos dg
  obtain ⟨Z,hz,mx⟩ := R.exists_max_image (miss G r w) (card_pos.mp rp)
  have le := sum_le_sum (s := R) fun Y hy ↦ mx Y hy
  rw [sum,sum_const,nsmul_eq_mul] at le
  have cond : (∑ Y ∈ R,miss G r w Y)=R.card*miss G r w Z ↔ ∀ Y ∈ R,miss G r w Y=miss G r w Z := by
    simpa using sum_eq_sum_iff_of_le (s := R) (fun Y h ↦ mx Y h)
  have qp : 0 < Q.card := by dsimp [Q]; rw [card_powersetCard]; exact Nat.choose_pos (rd.trans dg)
  have cross : (∑ Y ∈ R,miss G r w Y)*Q.card = R.card*((∑ T ∈ Q,w T)*d.choose r) := by
    rw [sum]; nlinarith only [congrArg (fun x : ℕ ↦ x*(∑ T ∈ Q,w T)) double]
  refine ⟨uniform,Z,hz,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ rp
    rw [← cross,sum]; have q := Nat.mul_le_mul_right Q.card le
    simpa [mul_assoc,mul_left_comm,mul_comm] using q
  · rw [← cond]; constructor <;> intro e
    · rw [e] at cross; exact Nat.eq_of_mul_eq_mul_right qp (by nlinarith only [cross])
    · rw [e] at cross; exact Nat.eq_of_mul_eq_mul_left rp (by nlinarith only [cross])

end MathlibExt.Probability.RootSetProbeMinimax
