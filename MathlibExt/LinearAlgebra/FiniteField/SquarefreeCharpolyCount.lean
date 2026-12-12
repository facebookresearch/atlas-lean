/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Radical.Basic
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Finiteness

/-!
# Counting matrices with a prescribed squarefree characteristic polynomial

When the characteristic polynomial is squarefree, its invariant factors leave only one cyclic
module: the polynomial ring modulo that characteristic polynomial. The commuting automorphisms
are multiplications by the units of this quotient. The Chinese remainder theorem splits the
quotient into finite fields, giving the centralizer order and hence the size of the entire
similarity class. The zero-dimensional space corresponds to the empty product of fields.
-/

open Polynomial Module
open scoped Polynomial
namespace SquarefreeCount
private noncomputable abbrev rootOp {K : Type*} [Field K] (p : K[X]) :
    Module.End K (AdjoinRoot p) :=
  Algebra.lmul K (AdjoinRoot p) (AdjoinRoot.root p)
private abbrev Represents {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : K[X])
    (T : Module.End K V) := ∃ e : AdjoinRoot p ≃ₗ[K] V, ∀ x, e (rootOp p x) = T (e x)
end SquarefreeCount

namespace SquarefreeCount

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev PolyQuot (p : K[X]) := K[X] ⧸ Ideal.span ({p} : Set K[X])

/-- Multiplication by the adjoined root is the action of the polynomial `X`. -/
private theorem rootOp_eq_X_smul (p : K[X]) (x : PolyQuot p) :
    (show PolyQuot p from rootOp p x) = (X : K[X]) • x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- A torsion module cannot have a nonempty free coordinate block. -/
private theorem freeIndexEmpty {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {r : ℕ}
    (h : Module.IsTorsion R M) (e : M ≃ₗ[R] (Fin r → R) × N) : IsEmpty (Fin r) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨p, hp⟩ := h (x := e.symm (fun _ => 1, 0))
  change (p : R) • e.symm (fun _ => 1, 0) = 0 at hp
  have he := congrArg e hp
  rw [map_smul, e.apply_symm_apply, map_zero] at he
  have hi := congrArg (fun z : (Fin r → R) × N => z.1 i) he
  change (p : R) * 1 = 0 at hi
  rw [mul_one] at hi
  exact (mem_nonZeroDivisors_iff_ne_zero.mp p.property) hi

/-- The invariant factors of an operator, with the corresponding action on cyclic blocks. -/
private theorem exists_monic_invariantFactors [FiniteDimensional K V] (T : Module.End K V) :
    ∃ (k : ℕ) (a : Fin k → K[X]), (∀ i, (a i).Monic) ∧ (∀ i, ¬ IsUnit (a i)) ∧
      (∀ i j, i ≤ j → a i ∣ a j) ∧ ∃ e : (∀ i, AdjoinRoot (a i)) ≃ₗ[K] V,
        ∀ x, e (fun i => rootOp (a i) (x i)) = T (e x) := by
  classical
  obtain ⟨r, k, a, ha, hu, hd, ⟨d⟩⟩ :=
    MathlibExt.LinearAlgebra.InvariantFactors.exists_invariantFactorDecomposition
      (R := K[X]) (Module.AEval' T)
  let _ : IsEmpty (Fin r) := freeIndexEmpty (AEval.isTorsion_of_finiteDimensional K V T) d
  let b (i : Fin k) := normalize (a i)
  have hassoc (i) : Associated (b i) (a i) := normalize_associated _
  refine ⟨k, b, fun i => monic_normalize (ha i), fun i hi => hu i ((hassoc i).isUnit hi),
    fun i j hij => normalize_dvd_iff.mpr (dvd_normalize_iff.mpr (hd i j hij)), ?_⟩
  let pieces (i) : PolyQuot (b i) ≃ₗ[K[X]] PolyQuot (a i) :=
    Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_eq_span_singleton.mpr (hassoc i))
  let e : (∀ i, PolyQuot (b i)) ≃ₗ[K[X]] Module.AEval' T :=
    (LinearEquiv.piCongrRight pieces).trans (d.trans LinearEquiv.uniqueProd).symm
  refine ⟨(e.restrictScalars K).trans (AEval'.of T).symm, fun x => ?_⟩
  let y : ∀ i, PolyQuot (b i) := x
  have hX : (show ∀ i, PolyQuot (b i) from fun i => rootOp (b i) (x i)) = (X : K[X]) • y :=
    funext fun i => rootOp_eq_X_smul (b i) (y i)
  exact (congrArg (fun z => (AEval'.of T).symm (e z)) hX).trans
    ((congrArg (AEval'.of T).symm (map_smul e (X : K[X]) y)).trans
      (AEval'.of_symm_X_smul T (e y)))

end SquarefreeCount

namespace SquarefreeCount

variable {K : Type*} [Field K]

/-- Multiplication by the adjoined root has the given monic characteristic polynomial. -/
private theorem charpoly_rootOp (p : K[X]) (hm : p.Monic) :
    letI := hm.finite_adjoinRoot
    (rootOp p).charpoly = p := by
  let := hm.finite_adjoinRoot
  let b := AdjoinRoot.powerBasis hm.ne_zero
  rw [← LinearMap.charpoly_toMatrix (rootOp p) b.basis]
  exact (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm)

private theorem charpoly_intertwine {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) (f : Module.End K M) (g : Module.End K N)
    (h : ∀ x, e (f x) = g (e x)) : f.charpoly = g.charpoly := by
  have he : e.conj f = g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [LinearEquiv.conj_apply] using h x
  rw [← he, e.charpoly_conj]

private theorem charpoly_piMap_fin (k : ℕ) {M : Fin k → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, Module.End K (M i)) : (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly := by
  induction k with
  | zero =>
    rw [Subsingleton.elim (LinearMap.piMap f) 0, LinearMap.charpoly_zero]
    simp [Module.finrank_zero_of_subsingleton]
  | succ k ih =>
    let s := (Fin.consLinearEquiv K M).symm
    let tail := LinearMap.piMap fun i : Fin k => f i.succ
    rw [Fin.prod_univ_succ (fun i => (f i).charpoly)]
    calc
      (LinearMap.piMap f).charpoly = ((f 0).prodMap tail).charpoly :=
        charpoly_intertwine s _ _ fun _ => rfl
      _ = (f 0).charpoly * tail.charpoly := LinearMap.charpoly_prodMap _ _
      _ = _ := congrArg ((f 0).charpoly * ·) (ih (M := fun i => M i.succ) (fun i => f i.succ))

/-- In a product of monic root blocks, the characteristic polynomials multiply. -/
private theorem charpoly_of_root_blocks {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (k : ℕ) (a : Fin k → K[X]) (hm : ∀ i, (a i).Monic) (T : Module.End K V)
    (e : (∀ i, AdjoinRoot (a i)) ≃ₗ[K] V)
    (h : ∀ x, e (fun i => rootOp (a i) (x i)) = T (e x)) : T.charpoly = ∏ i, a i := by
  let (i : Fin k) : FiniteDimensional K (AdjoinRoot (a i)) := (hm i).finite_adjoinRoot
  calc
    T.charpoly = (LinearMap.piMap fun i => rootOp (a i)).charpoly :=
      (charpoly_intertwine e _ T h).symm
    _ = ∏ i, (rootOp (a i)).charpoly := charpoly_piMap_fin k _
    _ = ∏ i, a i := Finset.prod_congr rfl fun i _ => charpoly_rootOp (a i) (hm i)

end SquarefreeCount

namespace SquarefreeCount

/-- An invariant-factor chain with squarefree product represents a single root operator,
including the empty chain, whose product is `1`. -/
private theorem represents_of_squarefree_chain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : K[X]) (hs : Squarefree f) (k : ℕ) (a : Fin k → K[X])
    (hnu : ∀ i, ¬ IsUnit (a i))
    (hchain : ∀ i j, i ≤ j → a i ∣ a j) (hprod : (∏ i, a i) = f)
    (T : Module.End K V) (e : ((i : Fin k) → AdjoinRoot (a i)) ≃ₗ[K] V)
    (h : ∀ x, e (fun i ↦ rootOp (a i) (x i)) = T (e x)) : Represents f T := by
  cases k with
  | zero =>
    have hf : (1 : K[X]) = f := by simpa using hprod
    rw [← hf]
    let _ : Subsingleton (AdjoinRoot (1 : K[X])) := subsingleton_of_zero_eq_one (by
      simpa only [map_one] using (AdjoinRoot.mk_self (f := (1 : K[X]))).symm)
    let _ : Subsingleton V := e.surjective.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n =>
    cases n with
    | zero =>
      rw [Fin.prod_univ_one] at hprod
      subst f
      let u := LinearEquiv.piUnique K (fun i : Fin 1 ↦ AdjoinRoot (a i))
      refine ⟨u.symm.trans e, fun x ↦ Eq.trans (congrArg e ?_) (h (u.symm x))⟩
      apply u.injective
      change u (u.symm (rootOp (a 0) x)) = rootOp (a 0) (u (u.symm x))
      simp
    | succ n =>
      exfalso
      apply hnu 0 (hs (a 0) ?_)
      rw [← hprod, Fin.prod_univ_succ]
      apply mul_dvd_mul_left
      exact (hchain 0 (0 : Fin (n + 1)).succ (Fin.zero_le _)).trans
        (Finset.dvd_prod_of_mem (fun i : Fin (n + 1) ↦ a i.succ)
          (Finset.mem_univ (0 : Fin (n + 1))))

end SquarefreeCount

namespace SquarefreeCount

variable {K : Type*} [Field K] {f : K[X]}

/-- A root-commuting equivalence multiplies by its value at one. -/
private theorem rootComm_apply_eq_mul_one (e : AdjoinRoot f ≃ₗ[K] AdjoinRoot f)
    (he : ∀ x, e (rootOp f x) = rootOp f (e x)) (x : AdjoinRoot f) :
    e x = x * e 1 := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      simpa only [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_one] using
        e.map_smul a (1 : AdjoinRoot f)
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_mul]
    | monomial n a ih =>
      rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by rw [pow_succ]; ac_rfl, map_mul]
      change e (rootOp f _) = _
      rw [he, ih]
      exact (mul_assoc _ _ _).symm

/-- Commutation with the root passes to the inverse equivalence. -/
private theorem rootComm_symm (e : AdjoinRoot f ≃ₗ[K] AdjoinRoot f)
    (he : ∀ x, e (rootOp f x) = rootOp f (e x)) (x : AdjoinRoot f) :
    e.symm (rootOp f x) = rootOp f (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

/-- Evaluation at one identifies linear automorphisms commuting with the root with units of
`K[X]/(f)`. This does not require monicity or nontriviality of the quotient. -/
private noncomputable def rootCommEquivUnits (f : K[X]) :
    {e : AdjoinRoot f ≃ₗ[K] AdjoinRoot f // ∀ x, e (rootOp f x) = rootOp f (e x)} ≃
      (AdjoinRoot f)ˣ where
  toFun e :=
    { val := e.val 1
      inv := e.val.symm 1
      val_inv := (rootComm_apply_eq_mul_one e.val.symm (rootComm_symm e.val e.prop)
        (e.val 1)).symm.trans (e.val.symm_apply_apply 1)
      inv_val := (rootComm_apply_eq_mul_one e.val e.prop (e.val.symm 1)).symm.trans
        (e.val.apply_symm_apply 1) }
  invFun u := ⟨u.mulRightLinearEquiv K, fun x => mul_assoc (AdjoinRoot.root f) x (u : AdjoinRoot f)⟩
  left_inv e := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact (rootComm_apply_eq_mul_one e.val e.prop x).symm
  right_inv u := Units.ext (one_mul (u : AdjoinRoot f))


end SquarefreeCount

open Module Polynomial

namespace SquarefreeCount

variable {K U V : Type*} [CommRing K]
  [AddCommGroup U] [Module K U] [Module.Finite K U] [Module.Free K U]
  [AddCommGroup V] [Module K V] [Module.Finite K V] [Module.Free K V]
  (T0 : End K U) {f : K[X]} (h0 : T0.charpoly = f)
  (hrep : ∀ T : End K V, T.charpoly = f → ∃ e : U ≃ₗ[K] V, ∀ x, e (T0 x) = T (e x))

/-- Conjugating `T0` gives the first coordinate. Choosing an intertwiner for each target
identifies the fiber over that target with the automorphisms commuting with `T0`. -/
private noncomputable def charpolyFiberEquiv :
    (U ≃ₗ[K] V) ≃ {T : End K V // T.charpoly = f} ×
      {g : U ≃ₗ[K] U // ∀ x, g (T0 x) = T0 (g x)} := by
  classical
  let π (e : U ≃ₗ[K] V) : {T : End K V // T.charpoly = f} :=
    ⟨e.conj T0, (e.charpoly_conj T0).trans h0⟩
  have fiber_iff (e : U ≃ₗ[K] V) (t : {T : End K V // T.charpoly = f}) :
      π e = t ↔ ∀ x, e (T0 x) = t.val (e x) := by
    constructor
    · intro h x
      simpa [π, LinearEquiv.conj_apply_apply] using
        DFunLike.congr_fun (congrArg Subtype.val h) (e x)
    · intro h
      apply Subtype.ext
      ext y
      simpa [π, LinearEquiv.conj_apply_apply] using h (e.symm y)
  refine (Equiv.sigmaFiberEquiv π).symm.trans
    ((Equiv.sigmaCongrRight fun t => ?_).trans (Equiv.sigmaEquivProd _ _))
  let r := (hrep t.val t.property).choose
  have hr : ∀ x, r (T0 x) = t.val (r x) := (hrep t.val t.property).choose_spec
  refine
    { toFun := fun e => ⟨e.val.trans r.symm, ?_⟩
      invFun := fun g => ⟨g.val.trans r, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    apply r.injective
    simpa [hr] using (fiber_iff e.val t).mp e.property x
  · apply (fiber_iff _ t).mpr
    intro x
    simp [g.property, hr]
  · intro e
    apply Subtype.ext
    ext x
    simp
  · intro g
    apply Subtype.ext
    ext x
    simp

include h0 hrep in
/-- Count automorphisms of `V` by their conjugate of `T0` after identifying `U` with `V`. -/
private theorem card_linearEquiv_eq_card_charpoly_mul_card_centralizer (e0 : U ≃ₗ[K] V) :
    Nat.card (V ≃ₗ[K] V) = Nat.card {T : End K V // T.charpoly = f} *
      Nat.card {g : U ≃ₗ[K] U // ∀ x, g (T0 x) = T0 (g x)} := by
  let precomp : (V ≃ₗ[K] V) ≃ (U ≃ₗ[K] V) :=
    { toFun := fun a => e0.trans a
      invFun := fun e => e0.symm.trans e
      left_inv := by intro a; ext x; simp
      right_inv := by intro e; ext x; simp }
  exact (Nat.card_congr (precomp.trans (charpolyFiberEquiv T0 h0 hrep))).trans
    (Nat.card_prod _ _)

end SquarefreeCount

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace SquarefreeCount

variable {K : Type*} [Field K] {f : K[X]}

open scoped Classical in
/-- Each normalized factor of a monic polynomial is monic and irreducible. -/
private theorem normalizedFactor_monic_irreducible (hf : f.Monic)
    (p : (primeFactors f)) : p.val.Monic ∧ Irreducible p.val := by
  obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
    (mem_primeFactors.mp p.property)
  exact ⟨hm, hi⟩

open scoped Classical in
/-- Reduction modulo each distinct normalized factor is the Chinese remainder equivalence.
For `f = 1` its target is the empty product. -/
private noncomputable def adjoinRootEquivPi (hf : f.Monic) (hs : Squarefree f) :
    AdjoinRoot f ≃+* (∀ p : (primeFactors f), AdjoinRoot p.val) := by
  classical
  let s := primeFactors f
  let J (p : s) : Ideal K[X] := Ideal.span {p.val}
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    intro p q hpq
    apply (Ideal.isCoprime_span_singleton_iff p.val q.val).mpr
    have hp := (normalizedFactor_monic_irreducible hf p).2
    have hq := (normalizedFactor_monic_irreducible hf q).2
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hpq (Subtype.ext (mem_normalizedFactors_eq_of_associated
      (mem_primeFactors.mp p.property) (mem_primeFactors.mp q.property)
      (hp.associated_of_dvd hq hd)))
  have hprod : (∏ p : s, p.val) = f := by
    calc
      _ = s.prod id := Finset.prod_coe_sort s id
      _ = (normalizedFactors f).prod := by
        rw [← Finset.prod_val]
        exact congrArg Multiset.prod (primeFactors_val_eq_normalizedFactors
          ((isRadical_iff_squarefree_of_ne_zero hf.ne_zero).mpr hs))
      _ = f := (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
  have hspan : Ideal.span {f} = ⨅ p, J p := calc
    _ = Ideal.span {∏ p : s, p.val} := congrArg (fun g : K[X] => Ideal.span {g}) hprod.symm
    _ = ∏ p, J p := (Ideal.prod_span_singleton Finset.univ (fun p : s => p.val)).symm
    _ = ⨅ p, J p := by
      have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset s))
        (J := J) (fun _ _ _ _ hpq => hcop hpq)
      simpa using h
  exact (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient J hcop)

end SquarefreeCount

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace SquarefreeCount

open scoped Classical in
/-- Count the units of a polynomial quotient using a supplied CRT equivalence. -/
private theorem natCard_units_of_crt {K : Type*} [Field K] [Fintype K] {f : K[X]}
    (e : AdjoinRoot f ≃+* (∀ i : (primeFactors f), AdjoinRoot i.val))
    (hi : ∀ i : (primeFactors f), i.val.Monic ∧ Irreducible i.val) :
    Nat.card (AdjoinRoot f)ˣ =
      ∏ p ∈ (primeFactors f), (Fintype.card K ^ p.natDegree - 1) := by
  have hcard (i : (primeFactors f)) :
      Nat.card (AdjoinRoot i.val)ˣ = Fintype.card K ^ i.val.natDegree - 1 := by
    let : Fact (Irreducible i.val) := ⟨(hi i).2⟩
    let : Module.Finite K (AdjoinRoot i.val) := (hi i).1.finite_adjoinRoot
    have hdim : Module.finrank K (AdjoinRoot i.val) = i.val.natDegree :=
      finrank_quotient_span_eq_natDegree
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := K), hdim, Nat.card_eq_fintype_card]
  calc
    Nat.card (AdjoinRoot f)ˣ = Nat.card (∀ i : (primeFactors f),
        (AdjoinRoot i.val)ˣ) :=
      Nat.card_congr ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv
    _ = ∏ i : (primeFactors f), Nat.card (AdjoinRoot i.val)ˣ := Nat.card_pi
    _ = ∏ i : (primeFactors f), (Fintype.card K ^ i.val.natDegree - 1) := by
      simp_rw [hcard]
    _ = _ := Finset.prod_coe_sort (primeFactors f)
      (fun p : K[X] ↦ Fintype.card K ^ p.natDegree - 1)

end SquarefreeCount

namespace SquarefreeCount
open UniqueFactorizationMonoid
variable {K : Type*} [Field K] {n : ℕ}

-- Transport the endomorphism fiber to matrices in standard coordinates.
private theorem matrix_fiber_transport (f : K[X]) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.charpoly = f} =
      Nat.card {T : Module.End K (Fin n → K) // T.charpoly = f} := by
  apply Nat.card_congr
  exact Matrix.toLin'.toEquiv.subtypeEquiv fun A =>
    (congrArg (· = f) A.charpoly_toLin'.symm).to_iff

private theorem matrix_group_transport : Nat.card (Matrix.GeneralLinearGroup (Fin n) K) =
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  Nat.card_congr (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))).toEquiv

private theorem root_model_equiv (f : K[X]) (hm : f.Monic) (hn : f.natDegree = n) :
    Nonempty (AdjoinRoot f ≃ₗ[K] (Fin n → K)) := by
  exact ⟨((AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hn)).equivFun⟩

open scoped Classical in
private theorem count_from_orbit [Fintype K] (f : K[X]) (hm : f.Monic) (hn : f.natDegree = n)
    (count : Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) =
      Nat.card {T : Module.End K (Fin n → K) // T.charpoly = f} * Nat.card (AdjoinRoot f)ˣ)
    (units : Nat.card (AdjoinRoot f)ˣ =
      ∏ p ∈ (primeFactors f), (Fintype.card K ^ p.natDegree - 1)) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.charpoly = f} =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) K) /
        ∏ p ∈ (primeFactors f), (Fintype.card K ^ p.natDegree - 1) := by
  have eqv := (root_model_equiv f hm hn).some
  have : Finite (AdjoinRoot f) := Finite.of_equiv _ eqv.toEquiv.symm
  rw [matrix_fiber_transport, matrix_group_transport, ← units, count,
    Nat.mul_div_cancel _ (Nat.card_pos (α := (AdjoinRoot f)ˣ))]

end SquarefreeCount

namespace Matrix

open Polynomial UniqueFactorizationMonoid SquarefreeCount
open scoped Polynomial

open scoped Classical in
/-- **Matrices with a prescribed squarefree characteristic polynomial.** Let $f$ be monic of
degree $n$ over a field of $q$ elements. If $f$ is squarefree, the number of $n$ by $n$ matrices
with characteristic polynomial $f$ is the order of $\mathrm{GL}_n(q)$ divided by the product of
$q^{\deg p}-1$ over the distinct monic irreducible factors $p$ of $f$. This counts all matrices:
when $X$ divides $f$, every matrix counted is singular. For $f=1$, the count is one in size zero.

Source: O. Gorodetsky and B. Rodgers, *Traces of powers of matrices over finite fields*, Trans.
Amer. Math. Soc. 374 (2021), 4579–4638, [DOI](https://doi.org/10.1090/tran/8337), read in
[arXiv:1909.03666v2, §3.2, Theorem 3.3, p. 9](https://arxiv.org/pdf/1909.03666v2#page=9).
They attribute the characteristic-polynomial distribution in the general linear group to Reiner
and Gerstenhaber (neither read). For squarefree $f$ with nonzero constant term this is their
formula in counting form. The count for singular matrices is proved here. -/
public theorem natCard_charpoly_eq_of_squarefree {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (f : K[X]) (hm : f.Monic) (hs : Squarefree f) (hn : f.natDegree = n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.charpoly = f} =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) K) /
        ∏ p ∈ (primeFactors f), (Fintype.card K ^ p.natDegree - 1) := by
  let _ := hm.finite_adjoinRoot
  have rep (T : Module.End K (Fin n → K)) (hT : T.charpoly = f) :
      SquarefreeCount.Represents f T := by
    obtain ⟨k, a, hmonic, hnu, hdvd, e, he⟩ := exists_monic_invariantFactors T
    exact represents_of_squarefree_chain f hs k a hnu hdvd
      ((charpoly_of_root_blocks k a hmonic T e he).symm.trans hT) T e he
  have h := card_linearEquiv_eq_card_charpoly_mul_card_centralizer (rootOp f)
    (charpoly_rootOp f hm) rep (root_model_equiv f hm hn).some
  rw [Nat.card_congr (rootCommEquivUnits f)] at h
  exact count_from_orbit f hm hn h
    (natCard_units_of_crt (adjoinRootEquivPi hm hs) (normalizedFactor_monic_irreducible hm))

end Matrix
