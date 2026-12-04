/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Localization.Ideal

/-!
# Non-Jacobson rings have an isolated non-closed point

* `exists_isPrime_not_isMaximal_isField_of_not_isJacobsonRing`: a commutative ring that is not
  Jacobson has a prime `p` that is not maximal and an element `f ∉ p` with `V(p) ∩ D(f) = {p}` and
  `(R ⧸ p)_f` a field.

A prime `P` with `P.jacobson ≠ P` gives `f ∈ P.jacobson \ P`; by Zorn's lemma there is an ideal `q`
maximal among those containing `P` and disjoint from the powers of `f`, which is prime, not maximal
(every maximal ideal containing `P` contains `f`), and the only prime containing `q` and not
containing `f`. The localization `(R ⧸ q)_f` is then a domain whose maximal ideals pull back to `q`,
so its zero ideal is maximal.

Reference: the Stacks project, Algebra, Lemma 10.35.5 (Tag 034J), its first assertion.
-/

@[expose] public section

/-- **Non-Jacobson rings have an isolated non-closed point.** If a commutative ring `R` is not a
Jacobson ring, then there are a prime ideal `p` of `R` that is not maximal and an element `f ∉ p`
such that `p` is the only prime containing `p` and not containing `f` (that is,
`V(p) ∩ D(f) = {p}`) and `(R ⧸ p)_f` is a field. This is the Stacks project, Algebra, Lemma 10.35.5
(Tag 034J), its first assertion. -/
theorem exists_isPrime_not_isMaximal_isField_of_not_isJacobsonRing {R : Type*} [CommRing R]
    (h : ¬ IsJacobsonRing R) :
    ∃ p : Ideal R, p.IsPrime ∧ ¬ p.IsMaximal ∧ ∃ f ∉ p,
      (∀ q : Ideal R, q.IsPrime → p ≤ q → f ∉ q → q = p) ∧
      IsField (Localization.Away (Ideal.Quotient.mk p f)) := by
  rw [isJacobsonRing_iff_prime_eq] at h
  push Not at h
  obtain ⟨P, hP, hPj⟩ := h
  obtain ⟨f, hfj, hfP⟩ : ∃ f ∈ P.jacobson, f ∉ P := by
    by_contra hc
    push Not at hc
    exact hPj (le_antisymm (fun x hx => hc x hx) Ideal.le_jacobson)
  let s : Set (Ideal R) := {I | P ≤ I ∧ Disjoint (I : Set R) (Submonoid.powers f)}
  have hPs : P ∈ s :=
    ⟨le_rfl, ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfP).symm⟩
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, ⟨(hcs hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
    rw [Set.disjoint_left]
    intro x hx hxM
    obtain ⟨I, hI, hxI⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hx
    exact Set.disjoint_left.mp (hcs hI).2 hxI hxM
  obtain ⟨q, hPq, hqmax⟩ := zorn_le_nonempty₀ s hchain P hPs
  have hq : q.IsPrime := Ideal.isPrime_of_maximally_disjoint q _ hqmax.prop.2
    fun J hJ hdis => hJ.not_ge (hqmax.2 ⟨hPq.trans hJ.le, hdis⟩ hJ.le)
  have hfq : f ∉ q := fun hfq => Set.disjoint_left.mp hqmax.prop.2 hfq (Submonoid.mem_powers f)
  have hiso : ∀ q' : Ideal R, q'.IsPrime → q ≤ q' → f ∉ q' → q' = q := fun q' _ hqq' hfq' =>
    le_antisymm (hqmax.2 ⟨hPq.trans hqq',
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfq').symm⟩ hqq') hqq'
  refine ⟨q, hq, fun hqm => hfq (Ideal.mem_sInf.mp hfj ⟨hPq, hqm⟩), f, hfq, hiso, ?_⟩
  set g := Ideal.Quotient.mk q f
  have hg : g ≠ 0 := fun hg => hfq (Ideal.Quotient.eq_zero_iff_mem.mp hg)
  have : IsDomain (Localization.Away g) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  rw [Ring.isField_iff_maximal_bot]
  obtain ⟨Mx, hMx⟩ := Ideal.exists_maximal (Localization.Away g)
  suffices hM : Mx = ⊥ by rwa [← hM]
  obtain ⟨hU, hUd⟩ :=
    (IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers g) _ Mx).mp hMx.isPrime
  have hq2 : (Ideal.under (R ⧸ q) Mx).comap (Ideal.Quotient.mk q) = q := by
    refine hiso _ (Ideal.comap_isPrime _ _) (fun x hx => ?_) fun hf =>
      Set.disjoint_left.mp hUd (Submonoid.mem_powers g) hf
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hU0 : ∀ a : R ⧸ q, a ∈ Ideal.under (R ⧸ q) Mx → a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hq2]
    exact ha
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
  have ha : algebraMap (R ⧸ q) (Localization.Away g) a ∈ Mx := by
    have hmul := Ideal.mul_mem_right (algebraMap (R ⧸ q) (Localization.Away g) m) Mx hx
    rwa [IsLocalization.mk'_spec] at hmul
  rw [Ideal.mem_bot, hU0 a ha]
  exact IsLocalization.mk'_zero _
