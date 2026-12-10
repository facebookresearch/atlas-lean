/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.CoveringSystem
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ErdosGrahamCovering
import MathlibExt.NumberTheory.KleinCoveringSystems

/-!
# Divisors forming an irreducible covering set

For every odd prime $p$, all divisors greater than one of $2^{p-1}p$ form a covering set, and
no proper subset is a covering set even if its residues are chosen anew. As there are infinitely
many odd primes and $2^{p-1}p$ increases with $p$, this answers the last part of Erdős Problem 1189.

For $0 \le i < p-1$, the classes of $2^i$ modulo $2^{i+1}$ cover everything except the multiples
of $2^{p-1}$. The Chinese remainder theorem assigns the remaining moduli one distinct residue
modulo $p$ each, completing the cover. Conversely, in any cover, the pure powers of two miss an
entire class modulo $2^{p-1}$ by the reciprocal-moduli bound. Covering that class uses every mixed
modulus and forces all their residues modulo $p$ to be distinct. In the residue modulo $p$ of the
largest mixed modulus, no other mixed class can contribute. Projecting to the coordinate modulo
$2^{p-1}$ then gives a cover with the original pure moduli and one additional modulus $2^{p-1}$.
Their full reciprocal sum is exactly one, so none of the pure moduli can be omitted either.

## References

* Zhi-Wei Sun, *On covering numbers*, INTEGERS 7(2) (2007), Article A33, Theorem 1.4(i) (p. 4)
  and Corollary 1.3 (p. 5), <http://maths.nju.edu.cn/~zwsun/84n.pdf>. The book version is in
  *Combinatorial Number Theory*, de Gruyter (2007), pp. 443–453,
  <https://doi.org/10.1515/9783110925098.443>.
* Sun's proof of Corollary 1.3 uses the lower bound on the size of a minimal cover conjectured by
  Štefan Znám and proved by R. J. Simpson, *Regular coverings of the integers by arithmetic
  progressions*, Acta Arithmetica 45 (1985), pp. 145–152, Corollary 2 to Theorem 2 (p. 151).
  The argument here instead uses the reciprocal-moduli bound
  `MathlibExt.NumberTheory.ErdosGrahamCoveringWanted.one_le_sum_inv_moduli` from
  `MathlibExt.NumberTheory.ErdosGrahamCovering`.
* The integer Chinese remainder step uses `MetaMathlibExt.exists_lift_modEq` from
  `MathlibExt.NumberTheory.KleinCoveringSystems`.
* An earlier formalization using the same witness family and a fibre obstruction is
  `Erdos1189.infinite_irreducible_divisor_sets` in
  <https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1189/SunDivisors.lean>.

Source: T. F. Bloom, Erdős Problems, Problem #1189, https://www.erdosproblems.com/1189 (status
OPEN). UnsolvedMath record UM-30007230 (`EP-1189`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

/-- A finite set `S` of integers `n > 1` is a covering set if residues `a n (mod n)`, `n ∈ S`, can
be chosen so that every integer satisfies at least one of the congruences (the classes
`(a n, n)` form an `Int.IsCoveringSystem`). -/
def IsCoveringSet (S : Finset ℕ) : Prop :=
  (∀ n ∈ S, 1 < n) ∧ ∃ a : ℕ → ℤ, Int.IsCoveringSystem (S.image fun n => (a n, n))

/-- An irreducible covering set: a covering set no proper subset of which is a covering set. -/
def IsIrreducibleCoveringSet (S : Finset ℕ) : Prop :=
  IsCoveringSet S ∧ ∀ T ⊂ S, ¬ IsCoveringSet T

/-- **Congruence criterion for a covering set.** A finite set `S` is a covering set if and only
if all moduli are greater than one and there is a choice of residues covering every integer. -/
theorem isCoveringSet_iff {S : Finset ℕ} :
    IsCoveringSet S ↔ (∀ n ∈ S, 1 < n) ∧ ∃ a : ℕ → ℤ,
      ∀ z : ℤ, ∃ n ∈ S, z ≡ a n [ZMOD (n : ℤ)] := by
  constructor
  · rintro ⟨hpos, a, hcov⟩
    refine ⟨hpos, a, fun z ↦ ?_⟩
    obtain ⟨c, hc, hz⟩ := hcov z
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨m, hm, hz⟩
  · rintro ⟨hpos, a, hcov⟩
    refine ⟨hpos, a, fun z ↦ ?_⟩
    obtain ⟨m, hm, hz⟩ := hcov z
    exact ⟨(a m, m), Finset.mem_image_of_mem _ hm, hz⟩

/-- **Irreducibility by single deletions.** A finite set of moduli is an irreducible covering
set if and only if it covers and deleting any one modulus leaves a set that cannot cover. -/
theorem isIrreducibleCoveringSet_iff {S : Finset ℕ} :
    IsIrreducibleCoveringSet S ↔ IsCoveringSet S ∧ ∀ d ∈ S, ¬ IsCoveringSet (S.erase d) := by
  constructor
  · rintro ⟨hcover, hproper⟩
    exact ⟨hcover, fun d hd ↦ hproper _ (Finset.erase_ssubset hd)⟩
  · rintro ⟨hcover, hmiss⟩
    refine ⟨hcover, fun T hT hcov ↦ ?_⟩
    obtain ⟨d, hd, hdT⟩ : ∃ d ∈ S, d ∉ T := by
      by_contra! h
      exact hT.ne (Finset.Subset.antisymm hT.subset h)
    have hsub : T ⊆ S.erase d := fun m hm ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hdT (h ▸ hm), hT.subset hm⟩
    obtain ⟨_, a, ha⟩ := isCoveringSet_iff.mp hcov
    have hpos := (isCoveringSet_iff.mp hcover).1
    apply hmiss d hd
    exact isCoveringSet_iff.mpr ⟨fun m hm ↦ hpos m (Finset.mem_of_mem_erase hm), a, fun z ↦ by
      obtain ⟨m, hm, hz⟩ := ha z
      exact ⟨m, hsub hm, hz⟩⟩

/-- The last question of Erdős Problem 1189: there are infinitely many `n` such that the divisors
of `n` that are `> 1` form an irreducible covering set. -/
def divisorsIrreducibleCoveringInfinitelyOften : Prop :=
  {n : ℕ | IsIrreducibleCoveringSet (n.divisors.erase 1)}.Infinite

end MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

end

namespace MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted

open scoped BigOperators Pointwise

private def pureModulus (i : ℕ) : ℕ := 2 ^ (i + 1)

private def mixedModulus (p i : ℕ) : ℕ := 2 ^ i * p

private theorem pureModulus_gt_one (i : ℕ) : 1 < pureModulus i := by
  rw [pureModulus, pow_succ]
  have : 0 < (2 : ℕ) ^ i := by positivity
  omega

private theorem mixedModulus_gt_one {p : ℕ} (hp : p.Prime) (i : ℕ) :
    1 < mixedModulus p i :=
  hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

private theorem mem_divisors_erase_one_iff {p d : ℕ} (hp : p.Prime) :
    d ∈ (2 ^ (p - 1) * p).divisors.erase 1 ↔
      (∃ i : Fin (p - 1), pureModulus i = d) ∨ (∃ j : Fin p, mixedModulus p j = d) := by
  rw [Finset.mem_erase, Nat.divisors_mul, hp.divisors, Finset.mem_mul]
  constructor
  · rintro ⟨hne, b, hb, c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_two _).mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · cases i with
      | zero => simp at hne
      | succ i => exact Or.inl ⟨⟨i, by omega⟩, (mul_one _).symm⟩
    · exact Or.inr ⟨⟨i, by have := hp.pos; omega⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨(pureModulus_gt_one i).ne', pureModulus i, by
        apply (Nat.mem_divisors_prime_pow Nat.prime_two _).mpr
        exact ⟨i + 1, i.isLt, rfl⟩, 1, by simp, mul_one _⟩
    · exact ⟨(mixedModulus_gt_one hp j).ne', 2 ^ (j : ℕ), by
        apply (Nat.mem_divisors_prime_pow Nat.prime_two _).mpr
        exact ⟨j, by have := j.isLt; omega, rfl⟩, p, by simp, rfl⟩

private theorem pure_class_or_dvd (k : ℕ) (z : ℤ) :
    (∃ i : Fin k, z ≡ (2 : ℤ) ^ (i : ℕ) [ZMOD (pureModulus i : ℤ)]) ∨ (2 : ℤ) ^ k ∣ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨i, hi⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨i.castSucc, hi⟩
    · rcases Int.emod_two_eq_zero_or_one t with h | h
      · obtain ⟨r, hr⟩ := Int.dvd_iff_emod_eq_zero.mpr h
        exact Or.inr ⟨r, by rw [ht, hr, pow_succ, mul_assoc]⟩
      · refine Or.inl ⟨Fin.last k, ?_⟩
        have ht₁ : t ≡ 1 [ZMOD 2] := by simpa [Int.ModEq] using h
        simpa [pureModulus, pow_succ, ht] using ht₁.mul_left' (c := (2 : ℤ) ^ k)

private theorem divisor_set_covers {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsCoveringSet ((2 ^ (p - 1) * p).divisors.erase 1) := by
  classical
  let m : Fin (p - 1) ⊕ Fin p → ℕ := Sum.elim (fun i => pureModulus i) (fun j => mixedModulus p j)
  have hcop := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have hnop (i : ℕ) : ¬ p ∣ pureModulus i := by
    exact hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)
  have hm : Function.Injective m := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Fin.ext (Nat.succ.inj ((Nat.pow_right_injective (by decide)) h)))
    · change pureModulus i = mixedModulus p j at h
      exact (hnop i (h.symm ▸ dvd_mul_left p (2 ^ (j : ℕ)))).elim
    · change mixedModulus p i = pureModulus j at h
      exact (hnop j (h ▸ dvd_mul_left p (2 ^ (i : ℕ)))).elim
    · exact congrArg Sum.inr (Fin.ext ((Nat.pow_right_injective (by decide))
        (Nat.eq_of_mul_eq_mul_right hp.pos h)))
  have hchoose (j : Fin p) : ∃ b : ℤ, b ≡ 0 [ZMOD ((2 ^ (j : ℕ) : ℕ) : ℤ)] ∧
      b ≡ (j : ℕ) [ZMOD (p : ℤ)] :=
    MetaMathlibExt.exists_lift_modEq (hcop.pow_left (j : ℕ)) 0 (j : ℕ)
  choose b hb₀ hbp using hchoose
  let v : Fin (p - 1) ⊕ Fin p → ℤ := Sum.elim (fun i => 2 ^ (i : ℕ)) b
  have : Nonempty (Fin (p - 1) ⊕ Fin p) := ⟨.inr ⟨0, hp.pos⟩⟩
  let a : ℕ → ℤ := v ∘ Function.invFun m
  have hav (i : Fin (p - 1) ⊕ Fin p) : a (m i) = v i :=
    congrArg v (Function.leftInverse_invFun hm i)
  refine ⟨?_, a, ?_⟩
  · intro d hd
    rcases (mem_divisors_erase_one_iff hp).mp hd with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact pureModulus_gt_one i
    · exact mixedModulus_gt_one hp j
  · intro z
    rcases pure_class_or_dvd (p - 1) z with ⟨i, hz⟩ | hz
    · have hmem := (mem_divisors_erase_one_iff hp).mpr (Or.inl ⟨i, rfl⟩)
      refine ⟨_, Finset.mem_image_of_mem _ hmem, ?_⟩
      rw [show a (pureModulus i) = (2 : ℤ) ^ (i : ℕ) from hav (.inl i)]
      exact hz
    · let j : Fin p := ⟨(z % p).toNat, by
        have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have h₁ := Int.emod_nonneg z hpz.ne'
        have h₂ := Int.emod_lt_of_pos z hpz
        omega⟩
      have hmem := (mem_divisors_erase_one_iff hp).mpr (Or.inr ⟨j, rfl⟩)
      refine ⟨_, Finset.mem_image_of_mem _ hmem, ?_⟩
      rw [show a (mixedModulus p j) = b j from hav (.inr j)]
      have hpow : z ≡ (0 : ℤ) [ZMOD ((2 ^ (j : ℕ) : ℕ) : ℤ)] := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Int.modEq_zero_iff_dvd]
        exact (pow_dvd_pow 2 (by have := j.isLt; omega : (j : ℕ) ≤ p - 1)).trans hz
      have hj : z ≡ (j : ℕ) [ZMOD (p : ℤ)] := by
        dsimp [j]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))]
        exact (Int.mod_modEq _ _).symm
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop.pow_left (j : ℕ))).mp
        ⟨hpow.trans (hb₀ j).symm, hj.trans (hbp j).symm⟩

private def completedModulus (k : ℕ) (i : Option (Fin k)) : ℕ :=
  i.elim (2 ^ k) (fun j => pureModulus j)

-- The full dyadic list, completed by one class modulo 2^k, has reciprocal sum exactly one.
private theorem sum_inv_completedModulus (k : ℕ) :
    ∑ i : Option (Fin k), (1 : ℚ) / (completedModulus k i : ℚ) = 1 := by
  rw [Fintype.sum_option]
  change (1 : ℚ) / ((2 ^ k : ℕ) : ℚ) +
    (∑ i : Fin k, (1 : ℚ) / ((2 ^ ((i : ℕ) + 1) : ℕ) : ℚ)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℚ) / ((2 ^ (i + 1) : ℕ) : ℚ))]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← one_div_pow]
  simp_rw [pow_succ' (1 / 2 : ℚ) (_ : ℕ)]
  have hhalf : (1 / 2 : ℚ) ≠ 1 := by
    intro h
    have heq := (div_eq_iff (by decide : (2 : ℚ) ≠ 0)).mp h
    rw [one_mul] at heq
    exact (by decide : (1 : ℚ) ≠ 2) heq
  rw [← Finset.mul_sum, geom_sum_eq hhalf]
  ring

-- Every subfamily of this list that covers the integers must include every index.
private theorem completedModulus_necessary (k : ℕ) (s : Finset (Option (Fin k)))
    (a : Option (Fin k) → ℤ)
    (h : ∀ z : ℤ, ∃ i ∈ s, z ≡ a i [ZMOD (completedModulus k i : ℤ)]) : s = Finset.univ := by
  classical
  let E := Fintype.equivFin ↥s
  have hpos (i : Option (Fin k)) : 0 < completedModulus k i := by
    cases i <;> simp [completedModulus, pureModulus, pow_pos]
  have hsum := ErdosGrahamCoveringWanted.one_le_sum_inv_moduli
    (fun i => completedModulus k (E.symm i)) (fun i => a (E.symm i))
    (fun i => hpos _) ((Int.indexedCoveringClasses_isCoveringSystem_iff _ _).mpr (fun z => by
      obtain ⟨i, hi, hz⟩ := h z
      exact ⟨E ⟨i, hi⟩, by simpa only [Equiv.symm_apply_apply] using hz⟩))
  let weight (i : Option (Fin k)) : ℚ := 1 / (completedModulus k i : ℚ)
  have hweight : (∑ i, weight (E.symm i)) = ∑ i ∈ s, weight i :=
    (E.symm.sum_comp (fun i : ↥s => weight i)).trans
      (Finset.sum_subtype s (fun _ => Iff.rfl) weight).symm
  change (1 : ℚ) ≤ ∑ i, weight (E.symm i) at hsum
  rw [hweight] at hsum
  by_contra hne
  obtain ⟨i, hi, hni⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
  have hwpos (j) : 0 < weight j := one_div_pos.mpr (Nat.cast_pos.mpr (hpos j))
  have hlt : ∑ j ∈ s, weight j < ∑ j, weight j :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ s) hi hni (hwpos i) (fun j _ _ => (hwpos j).le)
  exact (not_lt_of_ge hsum) (hlt.trans_eq (sum_inv_completedModulus k))

private theorem eq_of_covering_subset {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {T : Finset ℕ}
    (hsub : T ⊆ (2 ^ (p - 1) * p).divisors.erase 1) (hT : IsCoveringSet T) :
    T = (2 ^ (p - 1) * p).divisors.erase 1 := by
  classical
  let k := p - 1
  obtain ⟨_, a, ha⟩ := hT
  have hcover (z : ℤ) : ∃ d ∈ T, z ≡ a d [ZMOD (d : ℤ)] := by
    obtain ⟨c, hc, hz⟩ := ha z
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨d, hd, hz⟩
  let pure := Finset.univ.filter fun i : Fin k => pureModulus i ∈ T
  let s := pure.image (some : Fin k → Option (Fin k))
  let residues (r : ℤ) : Option (Fin k) → ℤ := fun i => i.elim r (fun j => a (pureModulus j))
  have hmiss : ∃ x : ℤ, ∀ i : Fin k, pureModulus i ∈ T →
      ¬ x ≡ a (pureModulus i) [ZMOD (pureModulus i : ℤ)] := by
    by_contra! hall
    have hs := completedModulus_necessary k s (residues 0) (fun z => by
      obtain ⟨i, hi, hz⟩ := hall z
      exact ⟨some i, Finset.mem_image_of_mem _ (by simpa [pure] using hi), hz⟩)
    have : none ∈ s := hs ▸ Finset.mem_univ _
    simp [s] at this
  obtain ⟨x, hx⟩ := hmiss
  have hcop := ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).pow_left k
  have hpureDvd (i : Fin k) : pureModulus i ∣ 2 ^ k := pow_dvd_pow 2 i.isLt
  have hpdvd (j : Fin p) : p ∣ mixedModulus p j := dvd_mul_left _ _
  let f : Fin p → ZMod p := fun j => (a (mixedModulus p j) : ZMod p)
  -- Over the missed dyadic class, every residue modulo p must occur among the mixed moduli.
  have hsurj (y : ℤ) : ∃ j : Fin p, mixedModulus p j ∈ T ∧ f j = (y : ZMod p) := by
    obtain ⟨z, hzx, hzy⟩ := MetaMathlibExt.exists_lift_modEq hcop x y
    obtain ⟨d, hd, hz⟩ := hcover z
    rcases (mem_divisors_erase_one_iff hp).mp (hsub hd) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (hx i hd ((hzx.of_dvd (by exact_mod_cast hpureDvd i)).symm.trans hz)).elim
    · exact ⟨j, hd, (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (((hz.of_dvd (by exact_mod_cast hpdvd j)).symm).trans hzy)⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsurj' : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    obtain ⟨j, _, hj⟩ := hsurj n
    exact ⟨j, by simpa using hj⟩
  have hinj := hsurj'.injective_of_finite (Fintype.equivOfCardEq (by simp))
  have hallMixed (j : Fin p) : mixedModulus p j ∈ T := by
    obtain ⟨i, hi, heq⟩ := hsurj (a (mixedModulus p j))
    simpa only [hinj heq] using hi
  let j₀ : Fin p := ⟨k, by have := hp.pos; dsimp [k]; omega⟩
  let r := a (mixedModulus p j₀)
  -- In the residue of the largest mixed modulus modulo p, no other mixed modulus can help.
  have hs := completedModulus_necessary k (insert none s) (residues r) (fun z => by
    obtain ⟨w, hwz, hwr⟩ := MetaMathlibExt.exists_lift_modEq hcop z r
    obtain ⟨d, hd, hw⟩ := hcover w
    rcases (mem_divisors_erase_one_iff hp).mp (hsub hd) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨some i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (by simpa [pure] using hd)), (hwz.of_dvd (by exact_mod_cast hpureDvd i)).symm.trans hw⟩
    · have hjeq := hinj ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
        ((hw.of_dvd (by exact_mod_cast hpdvd j)).symm.trans hwr))
      subst j
      have hdvd : 2 ^ k ∣ mixedModulus p j₀ := dvd_mul_right _ _
      exact ⟨none, Finset.mem_insert_self _ _, hwz.symm.trans (hw.of_dvd (by exact_mod_cast hdvd))⟩)
  apply Finset.Subset.antisymm hsub
  intro d hd
  rcases (mem_divisors_erase_one_iff hp).mp hd with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hi : some i ∈ insert none s := hs ▸ Finset.mem_univ _
    simpa [s, pure] using hi
  · exact hallMixed j

/-- **Sun's irreducible divisor covers.** For every prime `p` other than two, the divisors
strictly greater than one of $2^{p-1}p$ form an irreducible covering set.

Zhi-Wei Sun, *On covering numbers*, INTEGERS 7(2) (2007), Article A33,
proof of Corollary 1.3, p. 5, <http://maths.nju.edu.cn/~zwsun/84n.pdf>. -/
public theorem isIrreducibleCoveringSet_divisors_two_pow_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.erase 1) := by
  refine ⟨divisor_set_covers hp hp2, fun T hT hcov => ?_⟩
  exact hT.ne (eq_of_covering_subset hp hp2 hT.subset hcov)

/--
Resolved true: Sun proved that for every odd prime `p` the divisors `> 1` of `2^{p-1} p` form an
irreducible covering set, so there are infinitely many such `n`. Source: T. F. Bloom, Erdős
Problems, Problem #1189, https://www.erdosproblems.com/1189 (status OPEN); resolution: Z.-W. Sun,
On covering numbers, in Combinatorial Number Theory (B. Landman et al., eds.), de Gruyter, 2007,
443-453, abstract: 'In 1980 P. Erdős asked whether there are infinitely many positive integers n
such that among the subsets of D_n = {d ≥ 2 : d | n} only D_n can be the set of all the moduli in
a cover of Z with distinct moduli; we answer this question affirmatively'; erdosproblems.com/1189:
for any odd prime p the divisors (which are > 1) of 2^{p-1} p form an irreducible covering set,
'settling the final question', https://doi.org/10.1515/9783110925098.443.
-/
public theorem divisorsIrreducibleCoveringInfinitelyOften_holds :
    divisorsIrreducibleCoveringInfinitelyOften := by
  have hmono : StrictMono (fun p : ℕ => 2 ^ (p - 1) * p) := by
    intro a b hab
    exact (Nat.mul_lt_mul_of_pos_left hab (by positivity)).trans_le
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hab.le 1)))
  have hinf := (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).image
    hmono.injective.injOn
  refine hinf.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact isIrreducibleCoveringSet_divisors_two_pow_mul hp.1 hp.2

end MathlibExt.NumberTheory.DivisorIrreducibleCoveringSetErdosProblem1189Wanted
