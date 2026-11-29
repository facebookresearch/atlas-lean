/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Charpoly.CompositionSeries
public import MathlibExt.RingTheory.SimpleModule.TraceLinearIndependent
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Brauer–Nesbitt over an algebraically closed field, semisimple multiplicity form

Let `K` be an algebraically closed field, `A` a `K`-algebra, `S 0, …, S (r - 1)` pairwise
non-isomorphic simple `A`-modules of finite dimension over `K`, and `X ⊆ A` a subset spanning `A`
over `K`. If every `a ∈ X` has the same characteristic polynomial on `⊕ᵢ S i ^ e i` and on
`⊕ᵢ S i ^ f i`, then `e = f` (`Module.End.multiplicity_eq_of_charpoly_eq`).
Hence two `A`-modules of finite dimension over `K` on which every `a ∈ X` has the same
characteristic polynomial have the same composition factors, with the same multiplicities
(`Module.End.exists_equiv_compositionSeries_of_charpoly_eq`), by the product formula
`Module.End.charpoly_eq_prod_compositionSeries` over a composition series.

The proof is Wiese's: cancel the common factors; the traces then give `e i = f i` in `K`, by the
linear independence of the characters (`Module.End.linearIndependent_trace_of_isSimpleModule`); in
characteristic `p` all the remaining multiplicities are divisible by `p`, and taking `p`-th roots of
the characteristic polynomials gives the same statement with smaller multiplicities.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.4.6 and its proof, p. 36, and Remark 2.4.7, pp. 36–37.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Module.End

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/- The characteristic polynomial of `a` on a product is the product of the characteristic
polynomials. -/
private theorem charpoly_prod {X Y : Type*} [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Module.Finite K X] [AddCommGroup Y] [Module A Y] [Module K Y]
    [IsScalarTower K A Y] [Module.Finite K Y] (a : A) :
    (DistribSMul.toLinearMap K (X × Y) a).charpoly =
      (DistribSMul.toLinearMap K X a).charpoly * (DistribSMul.toLinearMap K Y a).charpoly := by
  rw [← LinearMap.charpoly_prodMap]
  rfl

/- The characteristic polynomial of `a` on `∀ i : Fin n, V i` is the product of the characteristic
polynomials on the `V i`. -/
private theorem charpoly_pi_fin (a : A) : ∀ (n : ℕ) (V : Fin n → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, Module K (V i)]
    [∀ i, IsScalarTower K A (V i)] [∀ i, Module.Finite K (V i)],
    (DistribSMul.toLinearMap K (∀ i, V i) a).charpoly =
      ∏ i, (DistribSMul.toLinearMap K (V i) a).charpoly
  | 0, V, _, _, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    refine Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]
  | n + 1, V, _, _, _, _, _ => by
    rw [← charpoly_eq_of_linearEquiv (Fin.consLinearEquiv A V) a, charpoly_prod,
      charpoly_pi_fin a n (fun i => V i.succ), Fin.prod_univ_succ]

/- The trace of `a` on `X` is minus the next coefficient of its characteristic polynomial. -/
private theorem trace_eq_neg_nextCoeff {X : Type*} [AddCommGroup X] [Module K X]
    [Module.Finite K X] (g : X →ₗ[K] X) : LinearMap.trace K X g = -g.charpoly.nextCoeff := by
  classical
  let b := Module.finBasis K X
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix]

variable [IsAlgClosed K] {r : ℕ} (S : Fin r → Type*) [∀ i, AddCommGroup (S i)]
  [∀ i, Module A (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K A (S i)]
  [∀ i, FiniteDimensional K (S i)] [∀ i, IsSimpleModule A (S i)]

/- The multiplicities are determined by the products of powers of the characteristic polynomials
of the `S i`, for the elements of a spanning set. -/
private theorem eq_of_prod_pow_eq (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) {X : Set A}
    (hX : Submodule.span K X = ⊤) :
    ∀ (n : ℕ) (e f : Fin r → ℕ), ∑ i, (e i + f i) = n →
      (∀ a ∈ X, ∏ i, (DistribSMul.toLinearMap K (S i) a).charpoly ^ e i =
        ∏ i, (DistribSMul.toLinearMap K (S i) a).charpoly ^ f i) → e = f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e f hn h
  set χ : A → Fin r → K[X] := fun a i => (DistribSMul.toLinearMap K (S i) a).charpoly
  have hmon : ∀ a i, (χ a i).Monic := fun a i => LinearMap.charpoly_monic _
  -- cancel the common factors
  set m : Fin r → ℕ := fun i => min (e i) (f i)
  set e' : Fin r → ℕ := fun i => e i - m i
  set f' : Fin r → ℕ := fun i => f i - m i
  have he : ∀ i, e i = m i + e' i := fun i => by simp only [m, e']; omega
  have hf : ∀ i, f i = m i + f' i := fun i => by simp only [m, f']; omega
  have hmin : ∀ i, e' i = 0 ∨ f' i = 0 := fun i => by simp only [e', f', m]; omega
  have hsplit : ∀ a (g : Fin r → ℕ), ∏ i, χ a i ^ (m i + g i) =
      (∏ i, χ a i ^ m i) * ∏ i, χ a i ^ g i := fun a g => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
  have h' : ∀ a ∈ X, ∏ i, χ a i ^ e' i = ∏ i, χ a i ^ f' i := by
    intro a ha
    have := h a ha
    simp only [he, hf] at this
    rw [hsplit, hsplit] at this
    refine mul_left_cancel₀ ?_ this
    exact (monic_prod_of_monic _ _ fun i _ => (hmon a i).pow _).ne_zero
  suffices e' = f' by
    funext i
    rw [he, hf, congrFun this i]
  -- the traces give `e' i = f' i` in `K`
  have htr : ∀ a ∈ X, ∑ i, (e' i : K) * LinearMap.trace K (S i)
      (DistribSMul.toLinearMap K (S i) a) = ∑ i, (f' i : K) * LinearMap.trace K (S i)
        (DistribSMul.toLinearMap K (S i) a) := by
    intro a ha
    have := congrArg Polynomial.nextCoeff (h' a ha)
    rw [Monic.nextCoeff_prod _ _ fun i _ => (hmon a i).pow _,
      Monic.nextCoeff_prod _ _ fun i _ => (hmon a i).pow _] at this
    simp only [fun i => (hmon a i).nextCoeff_pow, nsmul_eq_mul] at this
    simp only [trace_eq_neg_nextCoeff, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this
  let tr : Fin r → A →ₗ[K] K := fun i =>
    LinearMap.trace K (S i) ∘ₗ (Algebra.lsmul K K (S i)).toLinearMap
  have htr_apply : ∀ i a, tr i a =
      LinearMap.trace K (S i) (DistribSMul.toLinearMap K (S i) a) := fun _ _ => rfl
  have hall : ∑ i, ((e' i : K) - f' i) • tr i = 0 := by
    refine LinearMap.ext_on hX fun a ha => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, htr_apply, sub_mul,
      Finset.sum_sub_distrib, LinearMap.zero_apply]
    rw [htr a ha, sub_self]
  have hcast : ∀ i, (e' i : K) = f' i := by
    have hli := linearIndependent_trace_of_isSimpleModule K S hS
    rw [Fintype.linearIndependent_iff] at hli
    intro i
    refine sub_eq_zero.1 (hli (fun i => (e' i : K) - f' i) ?_ i)
    funext a
    have := congrArg (fun φ : A →ₗ[K] K => φ a) hall
    simpa [htr_apply] using this
  -- in characteristic `q`, both multiplicities are divisible by `q`
  set q := ringChar K
  have hdvd : ∀ i, q ∣ e' i ∧ q ∣ f' i := by
    intro i
    rcases hmin i with h0 | h0
    · have := hcast i
      rw [h0, Nat.cast_zero, eq_comm, CharP.cast_eq_zero_iff K q] at this
      exact ⟨h0 ▸ dvd_zero q, this⟩
    · have := hcast i
      rw [h0, Nat.cast_zero, CharP.cast_eq_zero_iff K q] at this
      exact ⟨this, h0 ▸ dvd_zero q⟩
  by_cases hzero : ∀ i, e' i = 0 ∧ f' i = 0
  · funext i
    rw [(hzero i).1, (hzero i).2]
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hzero
  rcases CharP.char_is_prime_or_zero K q with hq | hq
  · -- take `q`-th roots
    have : ExpChar K[X] q := ExpChar.prime hq
    set e'' : Fin r → ℕ := fun i => e' i / q
    set f'' : Fin r → ℕ := fun i => f' i / q
    have he'' : ∀ i, e' i = q * e'' i := fun i => (Nat.mul_div_cancel' (hdvd i).1).symm
    have hf'' : ∀ i, f' i = q * f'' i := fun i => (Nat.mul_div_cancel' (hdvd i).2).symm
    have hpow : ∀ a (g : Fin r → ℕ), ∏ i, χ a i ^ (q * g i) = frobenius K[X] q (∏ i, χ a i ^ g i) :=
      fun a g => by
        rw [frobenius_def, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
    have h'' : ∀ a ∈ X, ∏ i, χ a i ^ e'' i = ∏ i, χ a i ^ f'' i := by
      intro a ha
      have := h' a ha
      simp only [he'', hf''] at this
      rw [hpow, hpow] at this
      exact frobenius_inj K[X] q this
    have hlt : ∑ i, (e'' i + f'' i) < n := by
      have hle : ∑ i, (e' i + f' i) ≤ n := by
        rw [← hn]
        exact Finset.sum_le_sum fun i _ => by rw [he i, hf i]; omega
      have hpos : 0 < ∑ i, (e'' i + f'' i) := by
        refine Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨i₀, Finset.mem_univ _, ?_⟩
        by_contra h0
        have h1 : e'' i₀ = 0 ∧ f'' i₀ = 0 := by omega
        exact hi₀ ⟨by rw [he'' i₀, h1.1, mul_zero], by rw [hf'' i₀, h1.2, mul_zero]⟩
      have hq2 := hq.two_le
      calc ∑ i, (e'' i + f'' i) < q * ∑ i, (e'' i + f'' i) := by nlinarith
        _ = ∑ i, (e' i + f' i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [he'' i, hf'' i]; ring
        _ ≤ n := hle
    have := ih _ hlt e'' f'' rfl h''
    funext i
    rw [he'', hf'', congrFun this i]
  · -- characteristic `0`
    funext i
    have h1 := (hdvd i).1
    have h2 := (hdvd i).2
    rw [hq, zero_dvd_iff] at h1 h2
    rw [h1, h2]

/-- **The Brauer–Nesbitt theorem over an algebraically closed field, semisimple multiplicity
form.** Let `K` be an algebraically closed field, `A` a `K`-algebra, `S 0, …, S (r - 1)` pairwise
non-isomorphic simple `A`-modules of finite dimension over `K`, and `X ⊆ A` a subset spanning `A`
over `K`. Let `e, f` be multiplicities. If every `a ∈ X` has the same characteristic polynomial
on `M = ⊕ᵢ S i ^ e i` and on `N = ⊕ᵢ S i ^ f i`, then `e = f`: the two semisimple modules have
the same composition factors, with the same multiplicities.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.6 and its proof, p. 36, over a splitting field, with the
hypothesis on a spanning set as in Remark 2.4.7 (iii), p. 37. -/
theorem multiplicity_eq_of_charpoly_eq (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    {X : Set A} (hX : Submodule.span K X = ⊤) (e f : Fin r → ℕ)
    (h : ∀ a ∈ X, (DistribSMul.toLinearMap K (∀ i, Fin (e i) → S i) a).charpoly =
      (DistribSMul.toLinearMap K (∀ i, Fin (f i) → S i) a).charpoly) :
    e = f := by
  refine eq_of_prod_pow_eq S hS hX _ e f rfl fun a ha => ?_
  have hpow : ∀ (g : Fin r → ℕ), (DistribSMul.toLinearMap K (∀ i, Fin (g i) → S i) a).charpoly =
      ∏ i, (DistribSMul.toLinearMap K (S i) a).charpoly ^ g i := fun g => by
    rw [charpoly_pi_fin a r (fun i => Fin (g i) → S i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charpoly_pi_fin a (g i) (fun _ => S i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [← hpow, ← hpow]
  exact h a ha

/- A simple module is a quotient of `A` by a left ideal. -/
private theorem exists_quotient_linearEquiv_of_isSimpleModule {T : Type*} [AddCommGroup T]
    [Module A T] (hT : IsSimpleModule A T) :
    ∃ I : Submodule A A, Nonempty ((A ⧸ I) ≃ₗ[A] T) := by
  have : Nontrivial T := IsSimpleModule.nontrivial A T
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton A T v) := by
    rw [← LinearMap.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h => hv ?_
    have : v ∈ LinearMap.range (LinearMap.toSpanSingleton A T v) := ⟨1, by simp⟩
    rwa [h, Submodule.mem_bot] at this
  exact ⟨_, ⟨(LinearMap.toSpanSingleton A T v).quotKerEquivOfSurjective hsurj⟩⟩

/-- **The Brauer–Nesbitt theorem over an algebraically closed field: equal composition factors.**
Let `K` be an algebraically closed field, `A` a `K`-algebra, `M` and `N` two `A`-modules of finite
dimension over `K`, and `X ⊆ A` a subset spanning `A` over `K`. If every `a ∈ X` has the same
characteristic polynomial on `M` and on `N`, then `M` and `N` have the same composition factors,
with the same multiplicities: for composition series `s` of `M` and `t` of `N`, there is a
bijection `σ` between their indices such that each factor `s (i + 1) / s i` is isomorphic to
`t (σ i + 1) / t (σ i)`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.6 and its proof, p. 36, over a splitting field, with the
hypothesis on a spanning set as in Remark 2.4.7 (iii), p. 37. -/
theorem exists_equiv_compositionSeries_of_charpoly_eq {M N : Type*} [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [FiniteDimensional K M] [AddCommGroup N] [Module A N]
    [Module K N] [IsScalarTower K A N] [FiniteDimensional K N] {X : Set A}
    (hX : Submodule.span K X = ⊤)
    (h : ∀ a ∈ X, (DistribSMul.toLinearMap K M a).charpoly =
      (DistribSMul.toLinearMap K N a).charpoly)
    (s : CompositionSeries (Submodule A M)) (hs₀ : s.head = ⊥) (hs : s.last = ⊤)
    (t : CompositionSeries (Submodule A N)) (ht₀ : t.head = ⊥) (ht : t.last = ⊤) :
    ∃ σ : Fin s.length ≃ Fin t.length, ∀ i, Nonempty
      ((↥(s i.succ) ⧸ Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc)) ≃ₗ[A]
        (↥(t (σ i).succ) ⧸
          Submodule.comap (Submodule.subtype (t (σ i).succ)) (t (σ i).castSucc))) := by
  classical
  -- the factors are simple, hence quotients of `A`
  have hsim : ∀ i : Fin s.length, IsSimpleModule A
      (↥(s i.succ) ⧸ Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc)) :=
    fun i => (covBy_iff_quot_is_simple (s.step i).le).1 (s.step i)
  have hsimt : ∀ j : Fin t.length, IsSimpleModule A
      (↥(t j.succ) ⧸ Submodule.comap (Submodule.subtype (t j.succ)) (t j.castSucc)) :=
    fun j => (covBy_iff_quot_is_simple (t.step j).le).1 (t.step j)
  choose Js es using fun i => exists_quotient_linearEquiv_of_isSimpleModule (hsim i)
  choose Jt et using fun j => exists_quotient_linearEquiv_of_isSimpleModule (hsimt j)
  let ι := Fin s.length ⊕ Fin t.length
  let J : ι → Submodule A A := Sum.elim Js Jt
  -- isomorphism classes of the quotients `A / J i`
  let rel : Setoid ι :=
    { r := fun i j => Nonempty ((A ⧸ J i) ≃ₗ[A] (A ⧸ J j))
      iseqv := ⟨fun _ => ⟨LinearEquiv.refl A _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let Q := Quotient rel
  let eQ := Fintype.equivFin Q
  let r := Fintype.card Q
  let S : Fin r → Type _ := fun c => A ⧸ J (eQ.symm c).out
  let cls : ι → Fin r := fun i => eQ ⟦i⟧
  have hcls : ∀ i, Nonempty ((A ⧸ J i) ≃ₗ[A] S (cls i)) := fun i => by
    obtain ⟨e⟩ := Quotient.mk_out (s := rel) i
    have hi : eQ.symm (eQ ⟦i⟧) = ⟦i⟧ := eQ.symm_apply_apply _
    simp only [S, cls]
    rw [hi]
    exact ⟨e.symm⟩
  have hJs : ∀ i, Nonempty ((A ⧸ J (Sum.inl i)) ≃ₗ[A]
      (↥(s i.succ) ⧸ Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc))) := es
  have hJt : ∀ j, Nonempty ((A ⧸ J (Sum.inr j)) ≃ₗ[A]
      (↥(t j.succ) ⧸ Submodule.comap (Submodule.subtype (t j.succ)) (t j.castSucc))) := et
  -- the family `S` of representatives
  have hfin : ∀ i, FiniteDimensional K (A ⧸ J i) := by
    rintro (i | j)
    · obtain ⟨e⟩ := hJs i
      exact Module.Finite.equiv (e.symm.restrictScalars K)
    · obtain ⟨e⟩ := hJt j
      exact Module.Finite.equiv (e.symm.restrictScalars K)
  have hsimJ : ∀ i, IsSimpleModule A (A ⧸ J i) := by
    rintro (i | j)
    · obtain ⟨e⟩ := hJs i
      exact IsSimpleModule.congr e
    · obtain ⟨e⟩ := hJt j
      exact IsSimpleModule.congr e
  have : ∀ c, FiniteDimensional K (S c) := fun c => hfin _
  have : ∀ c, IsSimpleModule A (S c) := fun c => hsimJ _
  have hS : ∀ c c', Nonempty (S c ≃ₗ[A] S c') → c = c' := fun c c' he =>
    eQ.symm.injective (Quotient.out_equiv_out.1 he)
  -- the characteristic polynomials as products over the classes
  set χ : A → Fin r → K[X] := fun a c => (DistribSMul.toLinearMap K (S c) a).charpoly
  have hfac : ∀ a i, (DistribSMul.toLinearMap K (A ⧸ J i) a).charpoly = χ a (cls i) :=
    fun a i => charpoly_eq_of_linearEquiv (hcls i).some a
  let e : Fin r → ℕ := fun c => (Finset.univ.filter fun i => cls (Sum.inl i) = c).card
  let f : Fin r → ℕ := fun c => (Finset.univ.filter fun j => cls (Sum.inr j) = c).card
  have hM : ∀ a, (DistribSMul.toLinearMap K M a).charpoly = ∏ c, χ a c ^ e c := fun a => by
    rw [charpoly_eq_prod_compositionSeries s hs₀ hs a, ← Finset.prod_fiberwise Finset.univ
      (fun i => cls (Sum.inl i))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← charpoly_eq_of_linearEquiv (hJs i).some a, hfac, (Finset.mem_filter.1 hi).2]
  have hN : ∀ a, (DistribSMul.toLinearMap K N a).charpoly = ∏ c, χ a c ^ f c := fun a => by
    rw [charpoly_eq_prod_compositionSeries t ht₀ ht a, ← Finset.prod_fiberwise Finset.univ
      (fun j => cls (Sum.inr j))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← charpoly_eq_of_linearEquiv (hJt j).some a, hfac, (Finset.mem_filter.1 hj).2]
  have hef : e = f := eq_of_prod_pow_eq S hS hX _ e f rfl fun a ha => by
    rw [← hM, ← hN]
    exact h a ha
  -- match the indices class by class
  have hcard : ∀ c, Fintype.card {i // cls (Sum.inl i) = c} =
      Fintype.card {j // cls (Sum.inr j) = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun hef c
  let σ : Fin s.length ≃ Fin t.length :=
    (Equiv.sigmaFiberEquiv fun i => cls (Sum.inl i)).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (hcard c)).trans
        (Equiv.sigmaFiberEquiv fun j => cls (Sum.inr j)))
  have hσ : ∀ i, cls (Sum.inr (σ i)) = cls (Sum.inl i) := fun i => by
    exact (Fintype.equivOfCardEq (hcard _) _).2
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨e₁⟩ := hJs i
  obtain ⟨e₂⟩ := hcls (Sum.inl i)
  obtain ⟨e₃⟩ := hcls (Sum.inr (σ i))
  obtain ⟨e₄⟩ := hJt (σ i)
  rw [hσ i] at e₃
  exact ⟨e₁.symm.trans (e₂.trans (e₃.symm.trans e₄))⟩

end Module.End
