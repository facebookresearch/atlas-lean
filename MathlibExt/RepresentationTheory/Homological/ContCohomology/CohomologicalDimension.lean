/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.PositiveDegreeTorsion
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-!
# Cohomological dimension of a profinite group

Let `G` be a profinite group. A discrete `G`-module is here a topological representation
`A : TopRep ℤ G` with the discrete topology on which `G` acts jointly continuously, and its
cohomology `H^q(G, A)` is Mathlib's `continuousCohomology q A`, as on the blueprint page
"Cohomology of a profinite group with discrete coefficients". Following the blueprint page
"Cohomological dimension of a profinite group":

* `ContinuousCohomology.cohomologicalDimension G` (`cd G`) is the least `n` with `H^q(G, A) = 0`
  for all `q > n` and all torsion discrete `G`-modules `A`, and `⊤` if there is none;
* `ContinuousCohomology.strictCohomologicalDimension G` (`scd G`) is the same over all discrete
  `G`-modules;
* `ContinuousCohomology.cohomologicalPDimension G p` and
  `ContinuousCohomology.strictCohomologicalPDimension G p` (`cd_p G`, `scd_p G`, for a prime `p`)
  ask only that the `p`-primary part of `H^q(G, A)` vanish.

The modules range over the universe of `G`. The definitions make sense for any topological group.

## Main results

* `ContinuousCohomology.cohomologicalDimension_le_iff` and its three companions: `cd G ≤ n` if
  and only if the vanishing condition holds at `n`.
* `ContinuousCohomology.cohomologicalDimension_le_strictCohomologicalDimension`,
  `ContinuousCohomology.cohomologicalPDimension_le_cohomologicalDimension` and their companions.
* `ContinuousCohomology.cohomologicalDimension_eq_iSup_and_strictCohomologicalDimension_eq_iSup`:
  for a compact, zero-dimensional (for example profinite) `G`, `cd G = ⨆ p, cd_p G` and
  `scd G = ⨆ p, scd_p G`, the suprema over the primes `p`.
-/

@[expose] public section

namespace ContinuousCohomology

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The cohomological dimension `cd G` of `G`, as on the blueprint page "Cohomological dimension
of a profinite group": the least `n` such that `H^q(G, A) = 0` for all `q > n` and all torsion
discrete `G`-modules `A` (in the universe of `G`), and `⊤` if no such `n` exists. -/
noncomputable def cohomologicalDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
      ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat})

/-- The strict cohomological dimension `scd G` of `G`, as on the blueprint page "Cohomological
dimension of a profinite group": the least `n` such that `H^q(G, A) = 0` for all `q > n` and all
discrete `G`-modules `A` (in the universe of `G`), and `⊤` if no such `n` exists. -/
noncomputable def strictCohomologicalDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
      ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat})

variable (p : ℕ)

/-- The cohomological `p`-dimension `cd_p G` of `G` for a prime `p`, as on the blueprint page
"Cohomological dimension of a profinite group": the least `n` such that the `p`-primary part of
`H^q(G, A)` vanishes for all `q > n` and all torsion discrete `G`-modules `A` (in the universe of
`G`), and `⊤` if no such `n` exists. -/
noncomputable def cohomologicalPDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
      ∀ q, n < q → AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥})

/-- The strict cohomological `p`-dimension `scd_p G` of `G` for a prime `p`, as on the blueprint
page "Cohomological dimension of a profinite group": the least `n` such that the `p`-primary part
of `H^q(G, A)` vanishes for all `q > n` and all discrete `G`-modules `A` (in the universe of `G`),
and `⊤` if no such `n` exists. -/
noncomputable def strictCohomologicalPDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
      ∀ q, n < q → AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥})

-- For an upward-closed set `S` of natural numbers, `sInf S ≤ n` in `ℕ∞` exactly when `n ∈ S`.
private lemma sInf_image_natCast_le_iff {S : Set ℕ} (hS : ∀ m n, m ≤ n → m ∈ S → n ∈ S)
    (n : ℕ) : sInf (((↑) : ℕ → ℕ∞) '' S) ≤ n ↔ n ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · simp [hS0] at h
  · rw [sInf_image, ← ENat.natCast_sInf hS0, Nat.cast_le] at h
    exact hS _ _ h (Nat.sInf_mem hS0)

-- The `p`-primary part of a trivial group vanishes.
private lemma primaryComponent_eq_bot_of_subsingleton (M : Type*) [AddCommMonoid M]
    [Subsingleton M] : AddCommMonoid.primaryComponent M p = ⊥ :=
  eq_bot_iff.2 fun x _ ↦ (AddSubmonoid.mem_bot).2 (Subsingleton.elim x 0)

lemma cohomologicalDimension_le_iff (n : ℕ) :
    cohomologicalDimension G ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
        ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc ht q hq
  exact hm A hc ht q (hmk.trans_lt hq)

lemma strictCohomologicalDimension_le_iff (n : ℕ) :
    strictCohomologicalDimension G ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
        ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc q hq
  exact hm A hc q (hmk.trans_lt hq)

lemma cohomologicalPDimension_le_iff (n : ℕ) :
    cohomologicalPDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
        ∀ q, n < q →
          AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥ := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc ht q hq
  exact hm A hc ht q (hmk.trans_lt hq)

lemma strictCohomologicalPDimension_le_iff (n : ℕ) :
    strictCohomologicalPDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
        ∀ q, n < q →
          AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥ := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc q hq
  exact hm A hc q (hmk.trans_lt hq)

/-- `cd G ≤ scd G`. -/
lemma cohomologicalDimension_le_strictCohomologicalDimension :
    cohomologicalDimension G ≤ strictCohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc _ q hq
  exact hn A hc q hq

/-- `cd_p G ≤ scd_p G`. -/
lemma cohomologicalPDimension_le_strictCohomologicalPDimension :
    cohomologicalPDimension G p ≤ strictCohomologicalPDimension G p := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc _ q hq
  exact hn A hc q hq

/-- `cd_p G ≤ cd G`. -/
lemma cohomologicalPDimension_le_cohomologicalDimension :
    cohomologicalPDimension G p ≤ cohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc ht q hq
  have := hn A hc ht q hq
  exact primaryComponent_eq_bot_of_subsingleton p _

/-- `scd_p G ≤ scd G`. -/
lemma strictCohomologicalPDimension_le_strictCohomologicalDimension :
    strictCohomologicalPDimension G p ≤ strictCohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc q hq
  have := hn A hc q hq
  exact primaryComponent_eq_bot_of_subsingleton p _

-- An element of an additive group killed by a positive integer is zero once every primary part
-- of the group vanishes: otherwise a multiple of it has prime order `p`.
private lemma eq_zero_of_forall_primaryComponent_eq_bot {M : Type*} [AddCommGroup M]
    (h : ∀ p : Nat.Primes, AddCommMonoid.primaryComponent M p = ⊥) (x : M)
    (hx : ∃ m : ℕ, 0 < m ∧ m • x = 0) : x = 0 := by
  by_contra hne
  have hfin : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.2 hx
  have hd0 : 0 < addOrderOf x := hfin.addOrderOf_pos
  have hd1 : addOrderOf x ≠ 1 := fun h1 ↦
    hne (by rw [← one_nsmul x, ← h1, addOrderOf_nsmul_eq_zero])
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hk : addOrderOf x / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos).ne'
  have hy : addOrderOf ((addOrderOf x / p) • x) = p := by
    rw [addOrderOf_nsmul_of_dvd hk (Nat.div_dvd_of_dvd hpd), Nat.div_div_self hpd hd0.ne']
  have hmem : (addOrderOf x / p) • x ∈ AddCommMonoid.primaryComponent M p :=
    ⟨1, by
      have h0 := addOrderOf_nsmul_eq_zero ((addOrderOf x / p) • x)
      rw [pow_one]
      rwa [hy] at h0⟩
  rw [h ⟨p, hp⟩, AddSubmonoid.mem_bot] at hmem
  rw [hmem, addOrderOf_zero] at hy
  exact hp.one_lt.ne hy

-- For `G` compact and zero-dimensional and `A` a discrete `G`-module with a jointly continuous
-- action, `H^q(G, A)` in a positive degree `q` is trivial once all of its primary parts vanish:
-- its classes are killed by positive integers (`exists_nsmul_eq_zero_of_discreteTopology`).
private lemma subsingleton_of_forall_primaryComponent_eq_bot [CompactSpace G]
    [ZeroDimensionalSpace G] (A : TopRep.{u} ℤ G) [DiscreteTopology A]
    (hc : Continuous (fun x : G × A ↦ A.ρ x.1 x.2)) (q : ℕ) (hq : 0 < q)
    (h : ∀ p : Nat.Primes,
      AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥) :
    Subsingleton (continuousCohomology q A).toModuleCat := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hA : ∀ a : A, IsOpen {g | A.ρ g a = a} := fun a ↦
    (hc.comp (continuous_id.prodMk continuous_const)).isOpen_preimage {a} (isOpen_discrete _)
  exact subsingleton_of_forall_eq 0 fun x ↦ eq_zero_of_forall_primaryComponent_eq_bot h x
    (exists_nsmul_eq_zero_of_discreteTopology A hA n x)

-- `cd G = ⨆ p, cd_p G` over the primes `p`, for compact, zero-dimensional `G`.
theorem cohomologicalDimension_eq_iSup_cohomologicalPDimension [CompactSpace G]
    [ZeroDimensionalSpace G] :
    cohomologicalDimension G = ⨆ p : Nat.Primes, cohomologicalPDimension G p := by
  refine le_antisymm ?_ (iSup_le fun p ↦ cohomologicalPDimension_le_cohomologicalDimension G p)
  by_cases htop : (⨆ p : Nat.Primes, cohomologicalPDimension G p) = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hn, cohomologicalDimension_le_iff]
  intro A _ hc ht q hq
  refine subsingleton_of_forall_primaryComponent_eq_bot G A hc q (by omega) fun p ↦ ?_
  exact (cohomologicalPDimension_le_iff G p n).1
    ((le_iSup (fun p : Nat.Primes ↦ cohomologicalPDimension G p) p).trans hn.ge) A hc ht q hq

-- `scd G = ⨆ p, scd_p G` over the primes `p`, for compact, zero-dimensional `G`.
theorem strictCohomologicalDimension_eq_iSup_strictCohomologicalPDimension [CompactSpace G]
    [ZeroDimensionalSpace G] :
    strictCohomologicalDimension G = ⨆ p : Nat.Primes, strictCohomologicalPDimension G p := by
  refine le_antisymm ?_
    (iSup_le fun p ↦ strictCohomologicalPDimension_le_strictCohomologicalDimension G p)
  by_cases htop : (⨆ p : Nat.Primes, strictCohomologicalPDimension G p) = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hn, strictCohomologicalDimension_le_iff]
  intro A _ hc q hq
  refine subsingleton_of_forall_primaryComponent_eq_bot G A hc q (by omega) fun p ↦ ?_
  exact (strictCohomologicalPDimension_le_iff G p n).1
    ((le_iSup (fun p : Nat.Primes ↦ strictCohomologicalPDimension G p) p).trans hn.ge) A hc q hq

/-- **The cohomological dimension is the supremum of the cohomological $p$-dimensions.**
Let $G$ be a compact, zero-dimensional (for example profinite) topological group. Here a
discrete $G$-module is an abelian group $A$ in the universe of $G$, with the discrete
topology and an action of $G$ by group automorphisms for which the action map
$G \times A \to A$ is continuous, and $H^q(G, A)$ is its continuous cohomology. The
cohomological dimension $\operatorname{cd} G$ (respectively the strict cohomological
dimension $\operatorname{scd} G$) is the smallest integer $n \ge 0$ such that
$H^q(G, A) = 0$ for all $q > n$ and all discrete $G$-modules $A$ that are torsion as
abelian groups (respectively all discrete $G$-modules $A$), and is $\infty$ if no such
integer exists. For a prime $p$, the cohomological $p$-dimension $\operatorname{cd}_p G$
and the strict cohomological $p$-dimension $\operatorname{scd}_p G$ are defined in the
same way, asking only that the $p$-primary part of $H^q(G, A)$, its elements of $p$-power
order, vanish. Then, with the suprema taken over the prime numbers $p$,

$$\operatorname{cd} G = \sup_p \operatorname{cd}_p G \qquad \text{and} \qquad
\operatorname{scd} G = \sup_p \operatorname{scd}_p G.$$

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3, Chapter III, §3, the remark after Definition (3.3.1), p. 172
(not read; unverified), for a profinite group $G$; the statement for compact,
zero-dimensional $G$, with discrete modules modelled as above, is derived here. -/
theorem cohomologicalDimension_eq_iSup_and_strictCohomologicalDimension_eq_iSup [CompactSpace G]
    [ZeroDimensionalSpace G] :
    cohomologicalDimension G = ⨆ p : Nat.Primes, cohomologicalPDimension G p ∧
      strictCohomologicalDimension G = ⨆ p : Nat.Primes, strictCohomologicalPDimension G p :=
  ⟨cohomologicalDimension_eq_iSup_cohomologicalPDimension G,
    strictCohomologicalDimension_eq_iSup_strictCohomologicalPDimension G⟩

end ContinuousCohomology
