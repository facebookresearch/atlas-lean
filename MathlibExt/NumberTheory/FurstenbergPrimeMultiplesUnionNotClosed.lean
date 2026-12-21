/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Prime multiples in the arithmetic-progression topology on the integers -/

namespace MetaMathlibExt

private def prog (a : ℤ) (m : ℕ) : Set ℤ := {z | z ≡ a [ZMOD (m:ℤ)]}
private abbrev τ : TopologicalSpace ℤ where
  IsOpen U := ∀ a∈U, ∃ m : ℕ, 0<m ∧ prog a m ⊆ U
  isOpen_univ _ _ := ⟨1,by decide,Set.subset_univ _⟩
  isOpen_inter U V h k a A := by
    obtain ⟨m,M,H⟩ := h a A.1; obtain ⟨n,N,J⟩ := k a A.2
    refine ⟨m*n,Nat.mul_pos M N,fun z Z ↦ ⟨H ?_,J ?_⟩⟩
    · exact Int.ModEq.of_dvd (by exact_mod_cast dvd_mul_right m n) Z
    · exact Int.ModEq.of_dvd (by exact_mod_cast dvd_mul_left n m) Z
  isOpen_sUnion S h a A := by
    obtain ⟨s,M,H⟩ := A; obtain ⟨m,N,U⟩ := h s M a H
    exact ⟨m,N,U.trans (Set.subset_sUnion_of_mem M)⟩

/-- **The union of the prime-multiple sets is not closed in the progression topology.**
There is a topology on the set $\mathbb Z$ of all integers (not the usual discrete topology)
in which a set $U$ is open if and only if for every $a \in U$ there is an integer $m > 0$ such
that the whole two-sided progression $\{z \in \mathbb Z : z \equiv a \pmod m\}$ lies in $U$.
In this topology every such progression with $m > 0$ is both open and closed, and every
nonempty open set is infinite. For every finite set $S$ of primes, the union over $p \in S$ of
the sets $p\mathbb Z$ of multiples of $p$ is both open and closed. The union of $p\mathbb Z$ over
all primes $p$ equals $\mathbb Z \setminus \{-1, 1\}$, and this union is not closed.

Source: K. Conrad, [*The “topological” proof of the infinitude of primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/primestopology.pdf),
§§2–3, pp. 1–2, equation (2.1). -/
public theorem furstenberg_prime_multiples_union_not_closed : ∃ T : TopologicalSpace ℤ,
    letI := T
    (∀ U : Set ℤ, IsOpen U ↔ ∀ a ∈ U, ∃ m : ℕ, 0 < m ∧ {z : ℤ | z ≡ a [ZMOD (m:ℤ)]} ⊆ U) ∧
    (∀ (a : ℤ) (m : ℕ), 0 < m → IsClopen {z : ℤ | z ≡ a [ZMOD (m:ℤ)]}) ∧
    (∀ U : Set ℤ, IsOpen U → U.Nonempty → U.Infinite) ∧
    (∀ S : Finset Nat.Primes, IsClopen (⋃ p ∈ S, {z : ℤ | (p.val:ℤ) ∣ z})) ∧
    (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) = ({-1,1} : Set ℤ)ᶜ ∧
    ¬IsClosed (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) := by
  let _ := τ
  have cl (a : ℤ) (m : ℕ) (M : 0<m) : IsClopen (prog a m) := by
    constructor
    · apply isOpen_compl_iff.mp; intro b B; refine ⟨m,M,?_⟩
      intro z Z H; exact B ((Int.ModEq.symm Z).trans H)
    · intro b B; exact ⟨m,M,fun z Z ↦ Int.ModEq.trans Z B⟩
  have inf (U : Set ℤ) (H : IsOpen U) (N : U.Nonempty) : U.Infinite := by
    obtain ⟨a,A⟩ := N; obtain ⟨m,M,L⟩ := H a A
    apply Set.Infinite.mono (s:=Set.range (fun z : ℤ ↦ a + m*z))
    · rintro _ ⟨z,rfl⟩; apply L; change a+m*z ≡ a [ZMOD (m:ℤ)]; simp
    · apply Set.infinite_range_of_injective; intro x y E
      change a+m*x=a+m*y at E; exact mul_left_cancel₀ (by exact_mod_cast M.ne') (add_left_cancel E)
  let P (p : Nat.Primes) := {z : ℤ | (p.val:ℤ)∣z}
  have pCl (p : Nat.Primes) : IsClopen (P p) := by
    have E : P p=prog 0 p.val := by ext z; exact Int.modEq_zero_iff_dvd.symm
    rw [E]; exact cl 0 p.val p.property.pos
  have all : (⋃ p, P p)=({-1,1}:Set ℤ)ᶜ := by
    ext z; simp only [Set.mem_iUnion,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,P,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,D⟩ (rfl|rfl) <;> have J := Int.natAbs_dvd_natAbs.mpr D <;>
        simp only [Int.natAbs_neg,Int.natAbs_one,Int.natAbs_natCast,Nat.dvd_one] at J <;>
        exact p.property.ne_one J
    · intro H; have nz : z.natAbs≠1 := by
        intro E; rcases Int.natAbs_eq_iff.mp E with e|e <;> simp_all
      obtain ⟨p,q,D⟩ := Nat.exists_prime_and_dvd nz
      exact ⟨⟨p,q⟩,Int.natAbs_dvd_natAbs.mp (by simpa using D)⟩
  refine ⟨τ,fun _ ↦ Iff.rfl,cl,inf,?_,all,?_⟩
  · intro S; apply isClopen_biUnion_finset; intro p _; exact pCl p
  · intro H; change IsClosed (⋃ p, P p) at H; rw [all] at H
    have O := H.isOpen_compl; rw [compl_compl] at O
    exact (inf _ O (by simp)) (by simp)

end MetaMathlibExt
