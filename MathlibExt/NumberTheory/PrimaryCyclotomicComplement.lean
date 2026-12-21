/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# The primary and prime-to-primary parts of the full cyclotomic tower

## References

* J. S. Milne, *Class Field Theory*, Chapter I, Appendix, Example A.5(c).
-/

namespace IntermediateField
open Set Polynomial Module

/-- **The prime-power cyclotomic tower is disjoint from the tower of all conductors prime to $p$.**
Let $E$ be a field of characteristic zero and, for each $n\ne0$, let $C_n\subseteq E$ be an
$n$-th cyclotomic extension of $\mathbb{Q}$. Fix a prime $p$, let $P$ be the join of the
$C_{p^r}$ ($r\ge0$) and $T$ the join of the $C_m$ over all $m\ne0$ prime to $p$. Then for all
coprime nonzero $a,b$ the fields $C_a$ and $C_b$ are linearly disjoint over $\mathbb{Q}$;
moreover $P\cap T=\mathbb{Q}$, and $P$ and $T$ together generate the join of all $C_n$, $n\ge1$.

Source: K. Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf),
Theorem 3.4 and its proof, pp. 6-7, for the linear disjointness of $C_a$ and $C_b$ for coprime
$a$ and $b$. J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter I, Appendix, Example A.5(c), p. 54, for the decomposition of the full tower into
its primary parts. The assertion for one prime against all the other conductors together is
derived from Milne's printed primary decomposition. -/
public theorem prime_primary_cyclotomic_tower_disjoint_from_complement {E : Type*} [Field E]
    [CharZero E] (C : ℕ → IntermediateField ℚ E)
    (hc : ∀ n, n ≠ 0 → IsCyclotomicExtension {n} ℚ (C n)) {p : ℕ} (hp : p.Prime) :
    let P := ⨆ r : ℕ, C (p^r)
    let T := ⨆ m : {m : ℕ // m≠0 ∧ p.Coprime m}, C m.val
    (∀ a b : ℕ, a≠0 → b≠0 → a.Coprime b → (C a).LinearDisjoint (C b)) ∧
      P ⊓ T=⊥ ∧ P ⊔ T=⨆ n : ℕ+, C n.val := by
  classical
  intro P T
  have inc {a b : ℕ} (hb : b≠0) (h : a∣b) : C a≤C b := by
    have ha : a≠0 := fun ha => hb (zero_dvd_iff.mp (ha ▸ h)); let : NeZero b := ⟨hb⟩
    let :=  hc a ha; let :=  hc b hb; exact isCyclotomicExtension_le_of_dvd ℚ E a b _ _ h
  have join {a b : ℕ} (ha : a≠0) (hb : b≠0) (h : a.Coprime b) : C a ⊔ C b=C (a*b) := by
    let : NeZero a := ⟨ha⟩; let : NeZero b := ⟨hb⟩; let :=  hc a ha; let :=  hc b hb
    let :=  hc (a*b) (mul_ne_zero ha hb)
    have J := isCyclotomicExtension_lcm_sup ℚ E a b (C a) (C b)
    rw [h.lcm_eq_mul] at J; let :=  J
    exact isCyclotomicExtension_eq {a*b} ℚ E _ _
  have deg (a : ℕ) (ha : a≠0) : finrank ℚ (C a)=a.totient := by
    let : NeZero a := ⟨ha⟩; let :=  hc a ha
    exact IsCyclotomicExtension.finrank (C a) (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero ha))
  have dis {a b : ℕ} (ha : a≠0) (hb : b≠0) (h : a.Coprime b) : (C a).LinearDisjoint (C b) := by
    let :=  hc a ha; let :=  hc b hb; let : NeZero a := ⟨ha⟩; let : NeZero b := ⟨hb⟩
    let : FiniteDimensional ℚ (C a) := IsCyclotomicExtension.finite_of_singleton a ℚ (C a)
    let : FiniteDimensional ℚ (C b) := IsCyclotomicExtension.finite_of_singleton b ℚ (C b)
    apply LinearDisjoint.of_finrank_sup
    rw [join ha hb h,deg _ (mul_ne_zero ha hb),deg _ ha,deg _ hb,Nat.totient_mul h]
  let I := {m : ℕ // m≠0 ∧ p.Coprime m}; let : Nonempty I := ⟨⟨1,one_ne_zero,by simp⟩⟩
  have Pd : Directed (· ≤ ·) (fun r : ℕ => C (p^r)) := fun i j =>
    ⟨i+j,inc (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow _ (by omega)),
      inc (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow _ (by omega))⟩
  have Td : Directed (· ≤ ·) (fun m : I => C m.val) := fun i j =>
    ⟨⟨i.val*j.val,mul_ne_zero i.2.1 j.2.1,i.2.2.mul_right j.2.2⟩,
     inc (mul_ne_zero i.2.1 j.2.1) (dvd_mul_right ..),
     inc (mul_ne_zero i.2.1 j.2.1) (dvd_mul_left ..)⟩
  refine ⟨fun _ _ => dis,eq_bot_iff.mpr ?_,le_antisymm ?_ ?_⟩
  · intro x hx; obtain ⟨ha,hb⟩ := hx
    change x∈(P:Set E) at ha; change x∈(T:Set E) at hb
    rw [coe_iSup_of_directed Pd,mem_iUnion] at ha; rw [coe_iSup_of_directed Td,mem_iUnion] at hb
    obtain ⟨r,hr⟩ := ha; obtain ⟨m,hm⟩ := hb
    have e := (dis (pow_ne_zero r hp.ne_zero) m.2.1 (m.2.2.pow_left r)).inf_eq_bot
    exact e ▸ (show x∈C (p^r) ⊓ C m.val from ⟨hr,hm⟩)
  · apply sup_le <;> apply iSup_le
    · intro r; exact le_iSup_of_le (⟨p^r,pow_pos hp.pos _⟩ : ℕ+) le_rfl
    · intro m; exact le_iSup_of_le (⟨m.val,Nat.pos_of_ne_zero m.2.1⟩ : ℕ+) le_rfl
  · apply iSup_le; intro n
    obtain ⟨r,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.ne_zero p hp.ne_one
    have hm0 : m≠0 := by intro h; rw [h,mul_zero] at e; exact n.ne_zero e
    have cop := hp.coprime_iff_not_dvd.mpr hm
    rw [e,←join (pow_ne_zero _ hp.ne_zero) hm0 (cop.pow_left _)]
    exact sup_le_sup (le_iSup (fun i => C (p^i)) r) (le_iSup (fun m : I => C m.val) ⟨m,hm0,cop⟩)

end IntermediateField
