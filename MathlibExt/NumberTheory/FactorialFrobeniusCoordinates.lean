/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
import Mathlib.Tactic

/-!
# Factorial coordinates on the absolute Galois group of a finite field

## References

* J. S. Milne, *Fields and Galois Theory*, Proposition 4.24 and Example 7.17.
-/

open Filter Set Polynomial IntermediateField Module
open scoped Topology
namespace FiniteField

private noncomputable def stage (p n : ℕ) [Fact p.Prime] :=
  (IsAlgClosed.lift : GaloisField p n.factorial →ₐ[ZMod p] AlgebraicClosure (ZMod p)).fieldRange

private lemma stageDim (p n : ℕ) [Fact p.Prime] : finrank (ZMod p) (stage p n)=n.factorial := by
  rw [stage, ←(AlgHom.equivFieldRange
    (IsAlgClosed.lift : GaloisField p n.factorial →ₐ[ZMod p] _)).toLinearEquiv.finrank_eq]
  exact GaloisField.finrank p (Nat.factorial_ne_zero _)

private instance ffcInst1 (p n : ℕ) [Fact p.Prime] : Finite (stage p n) :=
  Finite.of_equiv _
    (IsAlgClosed.lift : GaloisField p n.factorial →ₐ[ZMod p] _).equivFieldRange.toEquiv

private lemma charStage (p n : ℕ) [Fact p.Prime] (x : AlgebraicClosure (ZMod p)) :
    x∈stage p n ↔ x^(p^n.factorial)=x := by
  classical
  let k := ZMod p; let E := AlgebraicClosure (ZMod p)
  let f := (X^(p^n.factorial)-X : k[X]); have card : Nat.card (stage p n)=p^n.factorial :=
    calc
      _ = Nat.card (GaloisField p n.factorial) := Nat.card_congr
        (IsAlgClosed.lift : GaloisField p n.factorial →ₐ[ZMod p] _).equivFieldRange.symm.toEquiv
      _ = _ := GaloisField.card p n.factorial (Nat.factorial_ne_zero _)
  have nz : f≠0 := X_pow_sub_X_ne_zero (R := k)
    (Nat.one_lt_pow (Nat.factorial_ne_zero _) (Fact.out : p.Prime).one_lt)
  have inside : (stage p n : Set E) ⊆ f.rootSet E := by
    rintro y hy; rw [mem_rootSet_of_ne nz]; change aeval y f=0
    simp only [f,map_sub,map_pow,aeval_X,sub_eq_zero]
    let := Fintype.ofFinite (stage p n); have h := pow_card (⟨y,hy⟩ : stage p n)
    rw [←Nat.card_eq_fintype_card,card] at h; exact congrArg Subtype.val h
  have all : (stage p n : Set E)=f.rootSet E := Set.eq_of_subset_of_ncard_le inside (by calc
    _ ≤ f.natDegree := f.ncard_rootSet_le E
    _ = p^n.factorial := natDegree_X_pow_sub_X
      (Nat.one_lt_pow (Nat.factorial_ne_zero _) (Fact.out : p.Prime).one_lt)
    _ = _ := card.symm.trans (Nat.card_coe_set_eq _)) (f.rootSet_finite E)
  change x∈(stage p n : Set E) ↔ _; rw [all,mem_rootSet_of_ne nz]; simp [f,sub_eq_zero]

private lemma cofinal (p : ℕ) [Fact p.Prime]
    (K : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)))
    [FiniteDimensional (ZMod p) K] (n : ℕ) (hn : finrank (ZMod p) K ≤ n) : K≤stage p n := by
  classical
  have h := dvd_pow_pow_sub_self_of_dvd (r := (X : (ZMod p)[X])) (p := p)
    (Nat.dvd_factorial (finrank_pos : 0<finrank (ZMod p) K) hn)
  intro x hx; apply (charStage ..).mpr
  let := Module.finite_of_finite (ZMod p) (M := K); let := Fintype.ofFinite K
  have e := pow_card (⟨x,hx⟩ : K)
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card] at e
  have zero : aeval x (X^(p^finrank (ZMod p) K)-X : (ZMod p)[X])=0 := by
    simp only [map_sub,map_pow,aeval_X,sub_eq_zero]; exact congrArg Subtype.val e
  obtain ⟨v,hv⟩ := h
  have z := congrArg (aeval x) hv; simpa [zero,sub_eq_zero] using z

/-- **Factorial Frobenius coordinates approximate every automorphism of an algebraic closure
of $\mathbb{F}_p$.** Let $p$ be prime, $E$ an algebraic closure of $\mathbb{F}_p = \mathbb{Z}/p$,
and $F$ the Frobenius automorphism $x \mapsto x^p$ of $E$ over $\mathbb{F}_p$. The subfields
$K_n = \{x \in E : x^{p^{n!}} = x\}$ have supremum $E$. For every automorphism $\sigma$ of $E$
over $\mathbb{F}_p$ and every $n$ there is a unique $r_n \in \{0,\ldots,n!-1\}$ such that
$F^{r_n}$ agrees with
$\sigma$ on $K_n$; these exponents satisfy $r_{n+1} \equiv r_n \pmod{n!}$, and
$F^{r_n} \to \sigma$ in the Krull topology. Moreover $F^{n!} \to 1$ in the Krull topology, and
$F^{n!} \ne 1$ for every $n$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, the factorial tower in Proposition 4.24, p. 54 and Example 7.17, pp. 99–100. The bounded
coordinates and convergence of the nonidentity factorial powers to one are derived here. -/
public theorem factorial_frobenius_approximation_in_absolute_galois_group (p : ℕ) [Fact p.Prime] :
    let k := ZMod p; let E := AlgebraicClosure k
    let F := frobeniusAlgEquivOfAlgebraic k E
    ∃ K : ℕ → IntermediateField k E, (∀ n x, x∈K n ↔ x^(p^n.factorial)=x) ∧ iSup K=⊤ ∧
      (∀ σ : E ≃ₐ[k] E, ∃ r : ∀ n, Fin n.factorial,
        (∀ n (i : Fin n.factorial), (∀ x∈K n, (F^i.val) x=σ x) ↔ i=r n) ∧
        (∀ n, (r (n+1)).val ≡ (r n).val [MOD n.factorial]) ∧
          Tendsto (fun n => F^(r n).val) atTop (𝓝 σ)) ∧
      Tendsto (fun (n : ℕ) => F^n.factorial) atTop (𝓝 1) ∧ ∀ n : ℕ, F^n.factorial≠1 := by
  classical
  intro k E F
  let K : ℕ → IntermediateField k E := fun n => stage p n
  have inc (n) : K n≤K (n+1) := by
    intro x hx; rw [charStage] at hx ⊢
    have h := dvd_pow_pow_sub_self_of_dvd (r := x) (p := p)
      (Nat.factorial_dvd_factorial (Nat.le_succ n))
    rw [sub_eq_zero.mpr hx,zero_dvd_iff,sub_eq_zero] at h; exact h
  have rest (n : ℕ) : AlgEquiv.restrictNormalHom (K n) F=frobeniusAlgEquivOfAlgebraic k (K n) := by
    ext x
    rw [AlgEquiv.restrictNormalHom_apply]; change (x.val)^Fintype.card k=(x.val)^Fintype.card k; rfl
  have same (n j : ℕ) (σ : E ≃ₐ[k] E) : (∀ x∈K n, (F^j) x=σ x) ↔
      (frobeniusAlgEquivOfAlgebraic k (K n))^j=AlgEquiv.restrictNormalHom (K n) σ := by
    rw [←rest,←map_pow]
    refine ⟨fun h => AlgEquiv.ext (fun x => Subtype.ext ?_),fun eq x hx => ?_⟩
    · simpa only [AlgEquiv.restrictNormalHom_apply] using h x x.2
    · simpa only [AlgEquiv.restrictNormalHom_apply] using
        congrArg Subtype.val (DFunLike.congr_fun eq (⟨x,hx⟩ : K n))
  have lift (n : ℕ) (σ : E ≃ₐ[k] E) : ∃! i : Fin n.factorial, ∀ x∈K n, (F^i.val) x=σ x := by
    let e := finCongr (stageDim p n).symm
    have bij := (bijective_frobeniusAlgEquivOfAlgebraic_pow k (K n)).comp e.bijective
    obtain ⟨i,hi⟩ := bij.surjective (AlgEquiv.restrictNormalHom (K n) σ)
    exact ⟨i,(same n _ σ).mpr hi,fun j hj => bij.injective (((same n _ σ).mp hj).trans hi.symm)⟩
  have topology (g : E ≃ₐ[k] E) (seq : ℕ → E ≃ₐ[k] E)
      (agree : ∀ A : IntermediateField k E, FiniteDimensional k A →
        ∀ᶠ n in atTop, ∀ x∈A, seq n x=g x) :
      Tendsto seq atTop (𝓝 g) := by
    have conv : Tendsto (fun n => g⁻¹*seq n) atTop (𝓝 1) := by
      apply tendsto_def.mpr; intro U hu
      obtain ⟨A,fin,sub⟩ := (krullTopology_mem_nhds_one_iff k E U).mp hu
      filter_upwards [agree A fin] with n hn; apply sub
      apply (mem_fixingSubgroup_iff _ _).mpr; intro x hx; simp [AlgEquiv.mul_apply,hn x hx]
    simpa [←mul_assoc] using (tendsto_const_nhds (x := g)).mul conv
  refine ⟨K,fun n => charStage p n,top_unique ?_,?_,?_,?_⟩
  · intro x _; let A := k⟮x⟯; let n := finrank k A
    exact (le_iSup K n : K n ≤ iSup K) (cofinal p A n le_rfl (mem_adjoin_simple_self k x))
  · intro σ; choose r hr using fun n => (lift n σ).exists
    refine ⟨r,fun n i => ⟨fun h => (lift n σ).unique h (hr n),fun e => e ▸ hr n⟩,?_,?_⟩
    · intro n
      have eq := ((same n _ σ).mp (fun x h => hr (n+1) x (inc n h))).trans
        ((same n _ σ).mp (hr n)).symm
      rw [pow_eq_pow_iff_modEq,orderOf_frobeniusAlgEquivOfAlgebraic,stageDim] at eq
      exact eq
    · apply topology; intro A fin; let := fin
      filter_upwards [eventually_ge_atTop (finrank k A)] with n hn
      exact fun x hx => hr n x (cofinal p A n hn hx)
  · apply topology; intro A fin; let := fin
    filter_upwards [eventually_ge_atTop (finrank k A)] with n hn
    have eq := pow_orderOf_eq_one (frobeniusAlgEquivOfAlgebraic k (K n))
    rw [orderOf_frobeniusAlgEquivOfAlgebraic,stageDim] at eq
    exact fun x hx => (same n n.factorial 1).mpr (by simpa using eq) x (cofinal p A n hn hx)
  · intro n eq; let m := n+2
    have e := congrArg (AlgEquiv.restrictNormalHom (K m)) eq
    rw [map_pow,rest,map_one,←orderOf_dvd_iff_pow_eq_one,
      orderOf_frobeniusAlgEquivOfAlgebraic,stageDim] at e
    have lt : n.factorial < (n+2).factorial := by
      apply lt_of_le_of_lt (Nat.factorial_le (Nat.le_succ n))
      rw [Nat.factorial_succ]; exact lt_mul_of_one_lt_left (by positivity) (by omega)
    exact (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos n) lt) e

end FiniteField
