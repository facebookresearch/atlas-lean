/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Rational group algebras of split metacyclic `p`-groups

This module gives the three Wedderburn decompositions for the rational group
algebra of a split metacyclic group with the specified cyclic factors and generator action.

The proof is adapted from this repository's formalization of R. K. Choudhary and
S. K. Prajapati's paper *A combinatorial formula for the Wedderburn decomposition
of rational group algebras of split metacyclic p-groups* (arXiv:2401.13994v1,
Theorem 1), `FormalizedPapers/GroupTheory/ChoudharyPrajapati2024/SplitMetacyclicWedderburn/Main.lean`.
-/

noncomputable section

namespace MonoidAlgebra

universe u

/-- The decomposition of case (1), `n - s ≥ m`. -/
private abbrev DecompositionA (p n m s : ℕ) :=
  ℚ × ((i : Set.Icc 1 m) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (m + 1) (n - s)) → Fin (p ^ m) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 s) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))

/-- The decomposition of case (2a), `m = (n - s) + k` with `k ≤ s`. -/
private abbrev DecompositionB (p n m s k : ℕ) :=
  ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 (k - 1)) → Fin (p ^ (n - s)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
        ((t : Set.Icc 1 (k - 1)) → (i : Set.Icc ((n - s) + 1) (m - t.1)) →
        Fin (p ^ (n - s) - p ^ ((n - s) - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)) ×
          ((t : Set.Icc k s) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))

/-- The decomposition of case (2b), `m = (n - s) + k` with `k > s`. -/
private abbrev DecompositionC (p n m s : ℕ) :=
  ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 s) → Fin (p ^ (n - s)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
        ((t : Set.Icc 1 s) → (i : Set.Icc ((n - s) + 1) (m - t.1)) →
        Fin (p ^ (n - s) - p ^ ((n - s) - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ))


namespace MetacyclicProof

private def imageIdeal {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (I : TwoSidedIdeal R) :
    TwoSidedIdeal S :=
  TwoSidedIdeal.mk' (f '' I)
    ⟨0, I.zero_mem, map_zero f⟩
    (by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, I.add_mem hx hy, map_add f x y⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, I.neg_mem hx, map_neg f x⟩)
    (by
      intro s _ hx
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := hf s
      exact ⟨a * x, I.mul_mem_left _ _ hx, map_mul f a x⟩)
    (by
      intro _ s hx
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := hf s
      exact ⟨x * a, I.mul_mem_right _ _ hx, map_mul f x a⟩)

private lemma exists_one_zero {R S T : Type*} [Ring R] [Ring S] [Ring T]
    [IsSimpleRing S] (f : R →+* S) (g : R →+* T)
    (hf : Function.Surjective f)
    (h : ∃ x : R, g x = 0 ∧ f x ≠ 0) :
    ∃ x : R, f x = 1 ∧ g x = 0 := by
  obtain ⟨x, hg, hfx⟩ := h
  have hx : f x ∈ imageIdeal f hf (TwoSidedIdeal.ker g) := by
    change ∃ y ∈ TwoSidedIdeal.ker g, f y = f x - 0
    rw [sub_zero]
    exact ⟨x, (TwoSidedIdeal.mem_ker g).mpr hg, rfl⟩
  have hh := IsSimpleRing.one_mem_of_ne_zero_mem _ hfx hx
  change ∃ y ∈ TwoSidedIdeal.ker g, f y = 1 - 0 at hh
  rw [sub_zero] at hh
  obtain ⟨a, ha, hfa⟩ := hh
  exact ⟨a, hfa, (TwoSidedIdeal.mem_ker g).mp ha⟩

private lemma exists_separator {R : Type*} [Ring R] {ι : Type*}
    {S : ι → Type*} [∀ i, Ring (S i)]
    (f : ∀ i, R →+* S i) (i : ι) (s : Finset ι)
    (h : ∀ j ∈ s, j ≠ i → ∃ x : R, f i x = 1 ∧ f j x = 0) :
    ∃ x : R, f i x = 1 ∧ ∀ j ∈ s, j ≠ i → f j x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hix, hx⟩ := ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha))
    by_cases hji : j = i
    · refine ⟨x, hix, ?_⟩
      intro a ha hai
      rcases Finset.mem_insert.mp ha with haj | has
      · exact (hai (haj.trans hji)).elim
      · exact hx a has hai
    · obtain ⟨y, hiy, hjy⟩ := h j (Finset.mem_insert_self _ _) hji
      refine ⟨x * y, by rw [map_mul, hix, hiy, one_mul], ?_⟩
      intro a ha hai
      rcases Finset.mem_insert.mp ha with rfl | has
      · rw [map_mul, hjy, mul_zero]
      · rw [map_mul, hx a has hai, zero_mul]

private lemma pi_surjective_of_simple {R : Type*} [Ring R] {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, Ring (S i)] [∀ i, IsSimpleRing (S i)]
    (f : ∀ i, R →+* S i) (hf : ∀ i, Function.Surjective (f i))
    (hd : ∀ i j, i ≠ j → ∃ x : R, f j x = 0 ∧ f i x ≠ 0) :
    Function.Surjective (fun x i ↦ f i x) := by
  have := Fintype.ofFinite ι
  classical
  intro a
  choose b hb using fun i ↦ hf i (a i)
  have hs (i : ι) : ∃ x : R, f i x = 1 ∧ ∀ j, j ≠ i → f j x = 0 := by
    obtain ⟨x, hx, hh⟩ := exists_separator f i Finset.univ
      (fun j _ hji ↦ exists_one_zero (f i) (f j) (hf i) (hd i j hji.symm))
    exact ⟨x, hx, fun j hji ↦ hh j (Finset.mem_univ _) hji⟩
  choose e he using hs
  refine ⟨∑ i, b i * e i, funext fun j ↦ ?_⟩
  change f j (∑ i, b i * e i) = a j
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, (he j).1, mul_one, hb]
  · intro i _ hij
    rw [map_mul, (he i).2 j hij.symm, mul_zero]
  · simp

private lemma algEquiv_of_surjective_of_finrank_eq
    {F R S : Type*} [Field F] [Ring R] [Ring S]
    [Algebra F R] [Algebra F S] [FiniteDimensional F R] [FiniteDimensional F S]
    (f : R →ₐ[F] S) (hf : Function.Surjective f)
    (hd : Module.finrank F R = Module.finrank F S) : Nonempty (R ≃ₐ[F] S) := by
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := f.toLinearMap)).mpr hf, hf⟩⟩

private def twistedOperator {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (σ : K ≃ₐ[F] K) : Module.End F K :=
  c • σ.toLinearEquiv.toLinearMap

private lemma twistedOperator_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c d : K) (σ τ : K ≃ₐ[F] K) :
    twistedOperator c σ * twistedOperator d τ = twistedOperator (c * σ d) (σ * τ) := by
  ext x
  simp [mul_apply_eq_comp, map_mul, mul_assoc,
    twistedOperator, AlgEquiv.mul_apply]

private lemma twistedOperator_one {F K : Type*} [Field F] [Field K] [Algebra F K] :
    twistedOperator (1 : K) (1 : K ≃ₐ[F] K) = 1 := by
  ext x
  simp [twistedOperator]

private lemma sum_automorphisms_surjective {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] :
    Function.Surjective (fun c : (K ≃ₐ[F] K) → K ↦
      ∑ σ, twistedOperator (c σ) σ) := by
  let L : ((K ≃ₐ[F] K) → K) →ₗ[F] Module.End F K :=
    { toFun := fun c ↦ ∑ σ, twistedOperator (c σ) σ
      map_add' := by
        intro c d
        simp [twistedOperator, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp [twistedOperator, Finset.smul_sum] }
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hh : ∑ σ : K ≃ₐ[F] K, c σ • σ.toAlgHom.toLinearMap = 0 := hc
    exact funext ((Fintype.linearIndependent_iff.mp
      ((linearIndependent_algHom_toLinearMap F K K).comp
        (fun σ : K ≃ₐ[F] K ↦ σ.toAlgHom) AlgEquiv.coe_toAlgHom_injective)) c hh)
  have hd : Module.finrank F ((K ≃ₐ[F] K) → K) =
      Module.finrank F (Module.End F K) := by
    rw [Module.finrank_pi_fintype, Module.finrank_linearMap]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := L)).mp hL

private def periodicPower {M : Type*} [Monoid M] (d : ℕ) [NeZero d]
    (x : M) (hx : x ^ d = 1) : Multiplicative (ZMod d) →* M where
  toFun j := x ^ j.toAdd.val
  map_one' := by simp
  map_mul' := by
    intro i j
    change x ^ (i.toAdd + j.toAdd).val = x ^ i.toAdd.val * x ^ j.toAdd.val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

private lemma periodicPower_nat {M : Type*} [Monoid M] (d : ℕ) [NeZero d]
    (x : M) (hx : x ^ d = 1) (j : ℕ) :
    periodicPower d x hx (Multiplicative.ofAdd (j : ZMod d)) = x ^ j := by
  change x ^ (j : ZMod d).val = x ^ j
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

private lemma semidirect_compatible {N H M : Type*} [Group N] [Group H] [Group M]
    (φ : H →* MulAut N) (a : N) (b : H)
    (ha : ∀ n : N, ∃ j : ℕ, a ^ j = n)
    (hb : ∀ h : H, ∃ j : ℕ, b ^ j = h)
    (f : N →* M) (g : H →* M)
    (h : f (φ b a) = g b * f a * (g b)⁻¹) :
    ∀ x : H, f.comp (φ x).toMonoidHom = (MulAut.conj (g x)).toMonoidHom.comp f := by
  have h1 : ∀ n : N, f (φ b n) = g b * f n * (g b)⁻¹ := by
    intro n
    obtain ⟨j, rfl⟩ := ha n
    rw [map_pow, map_pow, h, _root_.conj_pow, map_pow]
  intro x
  obtain ⟨j, rfl⟩ := hb x
  apply MonoidHom.ext
  intro n
  change f (φ (b ^ j) n) = g (b ^ j) * f n * (g (b ^ j))⁻¹
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, h1, ih, map_mul]
    simp [mul_assoc]

private def semidirectRepresentation {N H A F : Type*} [Group N] [Group H]
    [Field F] [Ring A] [Algebra F A] (φ : H →* MulAut N)
    (f : N →* A) (g : H →* A)
    (h : ∀ x : H, f.toHomUnits.comp (φ x).toMonoidHom =
      (MulAut.conj (g.toHomUnits x)).toMonoidHom.comp f.toHomUnits) :
    MonoidAlgebra F (N ⋊[φ] H) →ₐ[F] A :=
  MonoidAlgebra.lift F A _ ((Units.coeHom A).comp
    (SemidirectProduct.lift f.toHomUnits g.toHomUnits h))

private def metacyclicLift {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N)
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd r)
    (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1)
    (hcomm : B * A = A ^ r.val * B) :
    MonoidAlgebra F (Multiplicative (ZMod N) ⋊[φ] Multiplicative (ZMod M)) →ₐ[F] R := by
  let f := periodicPower N A hA
  let g := periodicPower M B hB
  apply semidirectRepresentation φ f g
  apply semidirect_compatible φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  · intro n
    exact ⟨n.toAdd.val, by apply Multiplicative.toAdd.injective; simp⟩
  · intro n
    exact ⟨n.toAdd.val, by apply Multiplicative.toAdd.injective; simp⟩
  · apply Units.ext
    change f (φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) =
      g (Multiplicative.ofAdd 1) * f (Multiplicative.ofAdd 1) *
        (↑(g.toHomUnits (Multiplicative.ofAdd 1))⁻¹ : R)
    have hf : f (Multiplicative.ofAdd 1) = A := by
      simpa [f] using periodicPower_nat N A hA 1
    have hg : g (Multiplicative.ofAdd 1) = B := by
      simpa [g] using periodicPower_nat M B hB 1
    rw [hφ, hf, hg, hcomm, mul_assoc]
    have hi : B * (↑(g.toHomUnits (Multiplicative.ofAdd 1))⁻¹ : R) = 1 := by
      rw [← hg]
      exact Units.mul_inv (g.toHomUnits (Multiplicative.ofAdd 1))
    rw [hi, mul_one]
    rfl

private lemma metacyclicLift_inl {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N) (hφ) (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1) (hcomm)
    (j : ℕ) :
    metacyclicLift (F := F) φ r hφ A B hA hB hcomm
      (MonoidAlgebra.single (SemidirectProduct.inl
        (Multiplicative.ofAdd (j : ZMod N))) 1) = A ^ j := by
  simp [metacyclicLift, semidirectRepresentation, periodicPower_nat]

private lemma metacyclicLift_inr {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N) (hφ) (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1) (hcomm)
    (j : ℕ) :
    metacyclicLift (F := F) φ r hφ A B hA hB hcomm
      (MonoidAlgebra.single (SemidirectProduct.inr
        (Multiplicative.ofAdd (j : ZMod M))) 1) = B ^ j := by
  simp [metacyclicLift, semidirectRepresentation, periodicPower_nat]

private def blockDiagonal {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} (c : ι → Module.End F V) : Module.End F (ι → V) where
  toFun v i := c i (v i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma blockDiagonal_mul {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} (c d : ι → Module.End F V) :
    blockDiagonal (c * d) = blockDiagonal c * blockDiagonal d := rfl

private lemma blockDiagonal_pow {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} (c : ι → Module.End F V) (j : ℕ) :
    blockDiagonal c ^ j = blockDiagonal (c ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, ih, ← blockDiagonal_mul, pow_succ]

private def shiftN {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    Module.End F (Fin d → V) where
  toFun v i := (T ^ ((i.val + j) / d)) (v ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma shiftN_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) : shiftN T d hd 0 = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  simp [shiftN, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]

private lemma shiftN_add {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j k : ℕ) :
    shiftN T d hd (j + k) = shiftN T d hd j * shiftN T d hd k := by
  apply LinearMap.ext
  intro v
  funext i
  have hdiv : (i.val + (j + k)) / d = (i.val + j) / d + ((i.val + j) % d + k) / d := by
    conv_lhs => rw [← add_assoc, ← Nat.mod_add_div (i.val + j) d]
    rw [add_right_comm, Nat.add_mul_div_left _ _ hd, add_comm]
  have hmod : (i.val + (j + k)) % d = ((i.val + j) % d + k) % d := by
    rw [Nat.mod_add_mod, add_assoc]
  simp only [mul_apply_eq_comp, shiftN, LinearMap.coe_mk, AddHom.coe_mk,
    hdiv, pow_add, hmod]

private lemma shiftN_pow {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    shiftN T d hd 1 ^ j = shiftN T d hd j := by
  induction j with
  | zero => exact (shiftN_zero T d hd).symm
  | succ j ih => rw [pow_succ, ih, ← shiftN_add]

private lemma shiftN_multiple {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    shiftN T d hd (d * j) = blockDiagonal (fun _ : Fin d ↦ T ^ j) := by
  apply LinearMap.ext
  intro v
  funext i
  simp [shiftN, blockDiagonal, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

private lemma shiftN_period {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) (hT : T ^ j = 1) :
    shiftN T d hd 1 ^ (d * j) = 1 := by
  rw [shiftN_pow, shiftN_multiple, hT]
  rfl

private def entryOperator {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} [DecidableEq ι] (i j : ι) (f : Module.End F V) :
    Module.End F (ι → V) where
  toFun v := Pi.single i (f (v j))
  map_add' _ _ := by simp [Pi.single_add]
  map_smul' _ _ := by simp [Pi.single_smul]

private lemma sum_entryOperator {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Module.End F (ι → V)) :
    ∑ i, ∑ j, entryOperator i j
      ((LinearMap.proj i).comp (f.comp (LinearMap.single F (fun _ : ι ↦ V) j))) = f := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.sum_apply, entryOperator, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
  rw [Finset.sum_comm]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ j, f (Pi.single j (v j)) i) = f v i
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

private lemma sum_single_pow_eq_aeval {F G A : Type*} [Field F] [Group G]
    [Ring A] [Algebra F A] (f : MonoidAlgebra F G →ₐ[F] A) (g : G)
    (q : Polynomial F) :
    f (Polynomial.aeval (MonoidAlgebra.single g (1 : F)) q) =
      Polynomial.aeval (f (MonoidAlgebra.single g 1)) q := by
  exact (Polynomial.aeval_algHom_apply f _ _).symm

private lemma block_full_of_entries {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (S : Subalgebra F (Module.End F (ι → V)))
    (hS : ∀ i j f, entryOperator i j f ∈ S) : S = ⊤ := by
  have := Fintype.ofFinite ι
  apply Algebra.eq_top_iff.mpr
  intro f
  rw [← sum_entryOperator f]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hS _ _ _

private lemma entry_from_diagonal_shift {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (Tinv : Module.End F V) (hT : Tinv * T = 1)
    (d : ℕ) (hd : 0 < d) (i j : Fin d) (f : Module.End F V) :
    blockDiagonal (Pi.single i (f * Tinv)) * shiftN T d hd (j.val + d - i.val) =
      entryOperator i j f := by
  apply LinearMap.ext
  intro v
  funext a
  by_cases hai : a = i
  · subst a
    have he : i.val + (j.val + d - i.val) = j.val + d := by omega
    have hediv : (j.val + d) / d = 1 := by
      rw [Nat.add_div_right _ hd, Nat.div_eq_of_lt j.isLt, zero_add]
    have hemod : (j.val + d) % d = j.val := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simp only [mul_apply_eq_comp, blockDiagonal, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_same, shiftN, he, hediv, hemod, pow_one, entryOperator]
    change f (Tinv (T (v j))) = f (v j)
    rw [← mul_apply_eq_comp Tinv T, hT]
    rfl
  · simp [blockDiagonal, entryOperator, Pi.single_eq_of_ne hai]

private lemma full_of_diagonal_and_shift {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (hT : IsUnit T) (d : ℕ) (hd : 0 < d)
    (S : Subalgebra F (Module.End F (Fin d → V)))
    (hdiag : ∀ c : Fin d → Module.End F V, blockDiagonal c ∈ S)
    (hshift : shiftN T d hd 1 ∈ S) : S = ⊤ := by
  apply block_full_of_entries
  intro i j f
  obtain ⟨u, rfl⟩ := hT
  rw [← entry_from_diagonal_shift (u : Module.End F V) (↑u⁻¹)
    (Units.inv_mul u) d hd i j f, ← shiftN_pow]
  exact S.mul_mem (hdiag _) (S.pow_mem hshift _)

private lemma twistedOperator_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (σ : K ≃ₐ[F] K) (j : ℕ) :
    twistedOperator c σ ^ j =
      twistedOperator (∏ i ∈ Finset.range j, (σ ^ i) c) (σ ^ j) := by
  induction j with
  | zero => simp [twistedOperator_one]
  | succ j ih =>
    rw [pow_succ, ih, twistedOperator_mul, Finset.prod_range_succ, pow_succ]

private lemma diagonal_twisted_span {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {ι : Type*} [Finite ι]
    (S : Subalgebra F (Module.End F (ι → K)))
    (σ : K ≃ₐ[F] K) (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (c : K) (hc : c ≠ 0)
    (hdiag : ∀ a : ι → K,
      blockDiagonal (fun i ↦ Algebra.lmul F K (a i)) ∈ S)
    (hT : blockDiagonal (fun _ : ι ↦ twistedOperator c σ) ∈ S) :
    ∀ a : ι → Module.End F K, blockDiagonal a ∈ S := by
  classical
  have := Fintype.ofFinite ι
  classical
  have hpow (j : ℕ) :
      blockDiagonal (fun _ : ι ↦ twistedOperator c σ ^ j) ∈ S := by
    have hh := S.pow_mem hT j
    rwa [blockDiagonal_pow] at hh
  have htw (a : ι → K) (τ : K ≃ₐ[F] K) :
      blockDiagonal (fun i ↦ twistedOperator (a i) τ) ∈ S := by
    obtain ⟨j, _, hj⟩ := (isOfFinOrder_of_finite σ).mem_zpowers_iff_mem_range_orderOf.mp
      (hσ τ) |> Finset.mem_image.mp
    let v : K := ∏ i ∈ Finset.range j, (σ ^ i) c
    have hv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (map_ne_zero (σ ^ i)).mpr hc
    have hh := S.mul_mem (hdiag (fun i ↦ a i / v)) (hpow j)
    rw [← blockDiagonal_mul] at hh
    convert hh using 1
    apply congrArg blockDiagonal
    funext i
    rw [Pi.mul_apply, twistedOperator_pow, hj]
    apply LinearMap.ext
    intro x
    change a i * τ x = (a i / v) * (v * τ x)
    rw [← mul_assoc, div_mul_cancel₀ _ hv]
  intro a
  choose b hb using fun i ↦ sum_automorphisms_surjective (a i)
  have he : blockDiagonal a =
      ∑ τ : K ≃ₐ[F] K, blockDiagonal (fun i ↦ twistedOperator (b i τ) τ) := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [LinearMap.sum_apply, blockDiagonal, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply]
    rw [← LinearMap.sum_apply]
    exact congrArg (fun g : Module.End F K ↦ g (x i)) (hb i).symm
  rw [he]
  exact S.sum_mem fun τ _ ↦ htw _ _

private lemma shift_semiconjugates {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d)
    (A C : Fin d → Module.End F V)
    (h : ∀ i : Fin d,
      T ^ ((i.val + 1) / d) * A ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩ =
        C i * T ^ ((i.val + 1) / d)) :
    shiftN T d hd 1 * blockDiagonal A = blockDiagonal C * shiftN T d hd 1 := by
  apply LinearMap.ext
  intro v
  funext i
  exact congrArg (fun f : Module.End F V ↦ f (v ⟨(i.val + 1) % d,
    Nat.mod_lt _ hd⟩)) (h i)

private lemma isUnit_twistedOperator {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (hc : c ≠ 0) (σ : K ≃ₐ[F] K) : IsUnit (twistedOperator c σ) := by
  refine ⟨⟨twistedOperator c σ, twistedOperator (σ.symm c⁻¹) σ⁻¹, ?_, ?_⟩, rfl⟩
  · rw [twistedOperator_mul, AlgEquiv.apply_symm_apply, mul_inv_cancel₀ hc,
      mul_inv_cancel, twistedOperator_one]
  · rw [twistedOperator_mul, inv_mul_cancel]
    have he : σ.symm c⁻¹ * σ.symm c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    change twistedOperator (σ.symm c⁻¹ * σ.symm c) 1 = 1
    rw [he, twistedOperator_one]

private lemma semilinear_diagonal_commutes {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c z z' : K) (σ : K ≃ₐ[F] K) (hz : σ z = z') :
    twistedOperator c σ * Algebra.lmul F K z =
      Algebra.lmul F K z' * twistedOperator c σ := by
  apply LinearMap.ext
  intro x
  change c * σ (z * x) = z' * (c * σ x)
  rw [map_mul, hz]
  ac_rfl

private def diagonalLmulHom {F K : Type*} [Field F] [Field K] [Algebra F K]
    (ι : Type*) : (ι → K) →ₐ[F] Module.End F (ι → K) where
  toFun a := blockDiagonal (fun i ↦ Algebra.lmul F K (a i))
  map_zero' := by apply LinearMap.ext; intro v; funext i; simp [blockDiagonal]
  map_one' := by apply LinearMap.ext; intro v; funext i; simp [blockDiagonal]
  map_add' := by intro a b; apply LinearMap.ext; intro v; funext i; simp [blockDiagonal]
  map_mul' := by intro a b; apply LinearMap.ext; intro v; funext i; simp [blockDiagonal, mul_assoc]
  commutes' := by intro r; apply LinearMap.ext; intro v; funext i; simp [blockDiagonal, Algebra.smul_def]

private lemma all_diagonals_of_distinct_minpolys {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι : Type*} [Finite ι] (a : ι → K)
    (ha : ∀ i, IsIntegral F (a i))
    (hgen : ∀ i, Algebra.adjoin F {a i} = ⊤)
    (hne : Function.Injective (fun i ↦ minpoly F (a i)))
    (S : Subalgebra F (Module.End F (ι → K)))
    (hA : diagonalLmulHom ι a ∈ S) :
    ∀ b : ι → K, diagonalLmulHom ι b ∈ S := by
  have := Fintype.ofFinite ι
  have hs (i : ι) : Function.Surjective (Polynomial.aeval (R := F) (a i)) := by
    intro x
    have hx : x ∈ Algebra.adjoin F {a i} := (hgen i) ▸ Algebra.mem_top
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hx
  have hd (i j : ι) (hij : i ≠ j) : ∃ q : Polynomial F,
      Polynomial.aeval (a j) q = 0 ∧ Polynomial.aeval (a i) q ≠ 0 := by
    refine ⟨minpoly F (a j), minpoly.aeval _ _, ?_⟩
    intro he
    exact hij (hne ((minpoly.eq_iff_aeval_minpoly_eq_zero (ha j)).mpr he).symm)
  intro b
  obtain ⟨q, hq⟩ := pi_surjective_of_simple
    (fun i ↦ (Polynomial.aeval (R := F) (a i)).toRingHom) hs hd b
  have hh : Polynomial.aeval a q = b := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    exact congrFun hq i
  rw [← hh, ← Polynomial.aeval_algHom_apply]
  have haeval : Polynomial.aeval (diagonalLmulHom (F := F) ι a) q ∈
      Algebra.adjoin F {diagonalLmulHom (F := F) ι a} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hA)) haeval

private def scalarExtensionSubalgebra {F A : Type*} [Field F] [Ring A]
    [Algebra ℚ A] [Algebra F A]
    (S : Subalgebra ℚ A) (h : ∀ x : F, algebraMap F A x ∈ S) : Subalgebra F A where
  carrier := S
  zero_mem' := S.zero_mem
  one_mem' := S.one_mem
  add_mem' := S.add_mem
  mul_mem' := S.mul_mem
  algebraMap_mem' := h

private lemma contains_scalars_of_generators {F A : Type*} [Field F] [Algebra ℚ F] [Ring A]
    [Algebra ℚ A] [Algebra F A] [IsScalarTower ℚ F A]
    (S : Subalgebra ℚ A) (z w : F) (hz : algebraMap F A z ∈ S)
    (hw : algebraMap F A w ∈ S) (hgen : Algebra.adjoin ℚ {z, w} = ⊤) :
    ∀ x : F, algebraMap F A x ∈ S := by
  intro x
  have hx : x ∈ Algebra.adjoin ℚ {z, w} := hgen ▸ Algebra.mem_top
  have hs : Algebra.adjoin ℚ {z, w} ≤ S.comap (IsScalarTower.toAlgHom ℚ F A) := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hz
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hw
  exact hs hx

private lemma shift_representation_surjective {F K : Type*} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    {G : Type*} [Group G] (d : ℕ)
    (ρ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End F (Fin d → K))
    (hd : 0 < d) (σ : K ≃ₐ[F] K) (c : K) (hc : c ≠ 0)
    (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (a : Fin d → K) (hint : ∀ i, IsIntegral F (a i))
    (hgen : ∀ i, Algebra.adjoin F {a i} = ⊤)
    (hne : Function.Injective (fun i ↦ minpoly F (a i)))
    (hA : diagonalLmulHom (F := F) (Fin d) a ∈ ρ.range)
    (hB : shiftN (twistedOperator c σ) d hd 1 ∈ ρ.range)
    (hscalars : ∀ x : F, algebraMap F (Module.End F (Fin d → K)) x ∈ ρ.range) :
    Function.Surjective ρ := by
  let S := scalarExtensionSubalgebra ρ.range hscalars
  have hdiag : ∀ b : Fin d → K, diagonalLmulHom (F := F) (Fin d) b ∈ S :=
    all_diagonals_of_distinct_minpolys a hint hgen hne S hA
  have hT : blockDiagonal (fun _ : Fin d ↦ twistedOperator c σ) ∈ S := by
    have h := S.pow_mem hB d
    rw [shiftN_pow] at h
    have he := shiftN_multiple (twistedOperator c σ) d hd 1
    simp only [Nat.mul_one, pow_one] at he
    exact he ▸ h
  have hfull : S = ⊤ := full_of_diagonal_and_shift (twistedOperator c σ)
    (isUnit_twistedOperator c hc σ) d hd S
    (diagonal_twisted_span S σ hσ c hc hdiag hT) hB
  intro y
  have hmem : y ∈ S := hfull ▸ Algebra.mem_top
  exact hmem

private lemma finrank_groupAlgebra {F G : Type*} [Field F] [Fintype G] :
    Module.finrank F (MonoidAlgebra F G) = Fintype.card G := by
  exact Module.finrank_eq_card_basis (MonoidAlgebra.basis G F)

private lemma cyclic_shift_relation {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d : ℕ) (hd : 0 < d) (c z : K) (σ : K ≃ₐ[F] K) (r : ℕ)
    (hσ : σ z = z ^ (r ^ d)) :
    shiftN (twistedOperator c σ) d hd 1 *
      diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) =
    diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) ^ r *
      shiftN (twistedOperator c σ) d hd 1 := by
  rw [← map_pow]
  apply shift_semiconjugates
  intro i
  by_cases hi : i.val + 1 < d
  · have he : i.val + 1 < d := hi
    simp only [Nat.div_eq_of_lt he, pow_zero, one_mul, mul_one,
      Nat.mod_eq_of_lt he, Pi.pow_apply]
    congr 1
    rw [← pow_mul, pow_succ]
  · have he : i.val + 1 = d := by omega
    simp only [he, Nat.div_self hd, pow_one, Nat.mod_self,
      pow_zero, Pi.pow_apply]
    have hz : (z ^ (r ^ i.val)) ^ r = z ^ (r ^ d) := by
      rw [← pow_mul, ← pow_succ, he]
    rw [hz]
    exact semilinear_diagonal_commutes c z _ σ hσ

private lemma cyclic_shift_period {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d D j : ℕ) (hd : 0 < d) (c : K) (σ : K ≃ₐ[F] K)
    (w : F) (hσ : σ ^ D = 1)
    (hc : ∏ i ∈ Finset.range D, (σ ^ i) c = algebraMap F K w)
    (hw : w ^ j = 1) :
    shiftN (twistedOperator c σ) d hd 1 ^ (d * D * j) = 1 := by
  have hT : twistedOperator c σ ^ D = algebraMap F (Module.End F K) w := by
    rw [twistedOperator_pow, hσ, hc]
    apply LinearMap.ext
    intro x
    simp [twistedOperator, Algebra.smul_def]
  have hT' : twistedOperator c σ ^ (D * j) = 1 := by
    rw [pow_mul, hT, ← map_pow, hw, map_one]
  rw [mul_assoc]
  exact shiftN_period _ d hd (D * j) hT'

private lemma cyclic_shift_power_scalar {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d D : ℕ) (hd : 0 < d) (c : K) (σ : K ≃ₐ[F] K)
    (w : F) (hσ : σ ^ D = 1)
    (hc : ∏ i ∈ Finset.range D, (σ ^ i) c = algebraMap F K w) :
    shiftN (twistedOperator c σ) d hd 1 ^ (d * D) =
      algebraMap F (Module.End F (Fin d → K)) w := by
  rw [shiftN_pow, shiftN_multiple, twistedOperator_pow, hσ, hc]
  apply LinearMap.ext
  intro x
  funext i
  simp [blockDiagonal, twistedOperator, Algebra.smul_def]

private lemma primitive_diagonal_period {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d N r : ℕ) (z : K) (hz : z ^ N = 1) :
    diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) ^ N = 1 := by
  rw [← map_pow, ← map_one (diagonalLmulHom (F := F) (Fin d))]
  congr 1
  funext i
  simp [pow_right_comm, hz]

end MetacyclicProof


namespace MetacyclicArithmetic

private lemma same_power_subgroup {M : Type*} [Monoid M] [Finite Mˣ] [IsCyclic Mˣ]
    {x y : M} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : orderOf x = orderOf y) :
    Subgroup.zpowers hx.unit = Subgroup.zpowers hy.unit := by
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  simp only [Nat.card_zpowers]
  change orderOf hx.unit = orderOf hy.unit
  rw [← orderOf_units, ← orderOf_units]
  exact h

private lemma orderOf_cast_of_orderOf_eq {p n s v : ℕ} (r : ℤ)
    (hp : p.Prime) (hodd : Odd p) (hs : s < n) (hv : v ≤ n)
    (hr : orderOf (r : ZMod (p ^ n)) = p ^ s) :
    orderOf (r : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
  have hnz : n - s ≠ 0 := by omega
  have hp2 : p ≠ 2 := hodd.ne_two_of_dvd_nat (dvd_refl p)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hm : n - s + 2 ≤ p * (n - s) := by
    have hpos : 1 ≤ n - s := Nat.one_le_iff_ne_zero.mpr hnz
    calc
      n - s + 2 ≤ 3 * (n - s) := by omega
      _ ≤ p * (n - s) := Nat.mul_le_mul_right (n - s) hp3
  let q : ℤ := 1 + (p : ℤ) ^ (n - s)
  have hq (v : ℕ) (h : n - s ≤ v) :
      orderOf (q : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
    have he : v - (n - s) + (n - s) = v := Nat.sub_add_cancel h
    have hh := ZMod.orderOf_one_add_mul_prime_pow hp (n - s) hm
      1 (by exact_mod_cast hp.not_dvd_one) (v - (n - s))
    rw [he] at hh
    simpa only [q, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_natCast,
      mul_one] using hh
  have hqn : orderOf (q : ZMod (p ^ n)) = p ^ s := by
    simpa only [Nat.sub_sub_self (Nat.le_of_lt hs)] using hq n (Nat.sub_le _ _)
  have hx : IsOfFinOrder (r : ZMod (p ^ n)) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨p ^ s, pow_pos hp.pos s, hr ▸ pow_orderOf_eq_one _⟩
  have hy : IsOfFinOrder (q : ZMod (p ^ n)) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨p ^ s, pow_pos hp.pos s, hqn ▸ pow_orderOf_eq_one _⟩
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  have heq := same_power_subgroup hx hy (hr.trans hqn.symm)
  let f := ZMod.unitsMap (pow_dvd_pow p hv)
  have heq' := congrArg (fun H : Subgroup (ZMod (p ^ n))ˣ ↦ H.map f) heq
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at heq'
  have hcard := congrArg (fun H : Subgroup (ZMod (p ^ v))ˣ ↦ Nat.card H) heq'
  rw [Nat.card_zpowers, Nat.card_zpowers, ← orderOf_units, ← orderOf_units] at hcard
  have hcastx : (f hx.unit : ZMod (p ^ v)) = r := by
    change ((r : ZMod (p ^ n)).cast : ZMod (p ^ v)) = r
    exact ZMod.cast_intCast (pow_dvd_pow p hv) r
  have hcasty : (f hy.unit : ZMod (p ^ v)) = q := by
    change ((q : ZMod (p ^ n)).cast : ZMod (p ^ v)) = q
    exact ZMod.cast_intCast (pow_dvd_pow p hv) q
  rw [hcastx, hcasty] at hcard
  rw [hcard]
  by_cases h : n - s ≤ v
  · exact hq v h
  · have hv' : v ≤ n - s := by omega
    have hzero : (p : ZMod (p ^ v)) ^ (n - s) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hv'
    simp [q, hzero, Nat.sub_eq_zero_of_le hv']

private lemma residueOrder (p n s : ℕ) (r : ℤ) (hp : p.Prime) (hodd : Odd p)
    (hs : s < n) (hr : orderOf (r : ZMod (p ^ n)) = p ^ s) :
    let r₀ := (r : ZMod (p ^ n)).val
    ∀ v ≤ n, orderOf (r₀ : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
  dsimp only
  intro v hv
  have hcast : ((r : ZMod (p ^ n)).val : ZMod (p ^ v)) = (r : ZMod (p ^ v)) := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    calc
      _ = ZMod.castHom (pow_dvd_pow p hv) (ZMod (p ^ v))
        ((r : ZMod (p ^ n)).val : ZMod (p ^ n)) := (map_natCast _ _).symm
      _ = ZMod.castHom (pow_dvd_pow p hv) (ZMod (p ^ v)) (r : ZMod (p ^ n)) :=
        congrArg _ (ZMod.natCast_zmod_val _)
      _ = _ := map_intCast _ _
  rw [hcast]
  exact orderOf_cast_of_orderOf_eq r hp hodd hs hv hr

private lemma natural_coprime_of_order {p n h : ℕ} (r : ℕ) (hp : p.Prime)
    (hn : 1 ≤ n) (hh : 1 ≤ h)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    Nat.Coprime r p := by
  have he := hr 1 hn
  rw [pow_one, Nat.sub_eq_zero_of_le hh, pow_zero, orderOf_eq_one_iff] at he
  apply Nat.Coprime.symm
  apply (hp.coprime_iff_not_dvd).mpr
  intro hd
  have hz : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one (hz.symm.trans he)

private lemma action_power_order {p h v L r : ℕ} (hp : p.Prime) (hhL : h ≤ L) (hLv : L ≤ v)
    (hr : orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    orderOf ((r : ZMod (p ^ v)) ^ (p ^ (L - h))) = p ^ (v - L) := by
  have hd : p ^ (L - h) ∣ orderOf (r : ZMod (p ^ v)) := by
    rw [hr]
    exact pow_dvd_pow p (Nat.sub_le_sub_right hLv h)
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) hd, hr]
  have he : p ^ (v - h) = p ^ (L - h) * p ^ (v - L) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, Nat.mul_div_right _ (pow_pos hp.pos _)]

private lemma power_fix_lower {p h L r : ℕ} (_hp : p.Prime) (_hhL : h ≤ L)
    (hr : orderOf (r : ZMod (p ^ L)) = p ^ (L - h)) :
    r ^ (p ^ (L - h)) ≡ 1 [MOD p ^ L] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_one, hr] using
    pow_orderOf_eq_one (r : ZMod (p ^ L))

private lemma pow_one_of_order {p n h r : ℕ} (hhn : h ≤ n)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    (r : ZMod (p ^ h)) = 1 := by
  have he := hr h hhn
  simpa only [Nat.sub_self, pow_zero, orderOf_eq_one_iff] using he

end MetacyclicArithmetic

section

set_option backward.isDefEq.respectTransparency false


namespace MetacyclicCyclotomic

private lemma finrank_primePower (p e : ℕ) (hp : p.Prime) :
    Module.finrank ℚ (CyclotomicField (p ^ e) ℚ) = (p ^ e).totient := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  exact IsCyclotomicExtension.finrank (K := ℚ) (n := p ^ e)
    (CyclotomicField (p ^ e) ℚ) (Polynomial.cyclotomic.irreducible_rat
    (pow_pos hp.pos e))

private lemma adjoin_over_larger_field {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    {z : L} (hz : Algebra.adjoin K {z} = ⊤) : Algebra.adjoin F {z} = ⊤ := by
  apply Algebra.eq_top_iff.mpr
  intro x
  have hx : x ∈ Algebra.adjoin K {z} := hz ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply K F L]
    exact Subalgebra.algebraMap_mem _ _
  | add x y hx hy hix hiy => exact Subalgebra.add_mem _ hix hiy
  | mul x y hx hy hix hiy => exact Subalgebra.mul_mem _ hix hiy

private lemma relative_finrank {p v l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F] :
    Module.finrank F K = p ^ (v - l) := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  have hmul := Module.finrank_mul_finrank ℚ F K
  have hK : Module.finrank ℚ K = (p ^ v).totient :=
    IsCyclotomicExtension.finrank (K := ℚ) (n := p ^ v) K
      (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.pos v))
  have hF : Module.finrank ℚ F = (p ^ l).totient :=
    by
      convert IsCyclotomicExtension.finrank (K := ℚ) (n := p ^ l) F
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.pos l)) using 1
      congr 1
      exact Subsingleton.elim _ _
  rw [hK, hF] at hmul
  have hv : 1 ≤ v := le_trans hl hlv
  rw [Nat.totient_prime_pow hp hl,
    Nat.totient_prime_pow hp hv] at hmul
  have hpow : p ^ (v - 1) = p ^ (l - 1) * p ^ (v - l) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  have hpos : 0 < p ^ (l - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  apply Nat.mul_left_cancel hpos
  convert hmul using 1
  ac_rfl

private lemma relative_minpoly {p v l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (w : F) (hw : z ^ (p ^ (v - l)) = algebraMap F K w) :
    minpoly F z = Polynomial.X ^ (p ^ (v - l)) - Polynomial.C w := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let pb : PowerBasis F K := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F z)
    (adjoin_over_larger_field (K := ℚ)
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz))
  have hdeg : (minpoly F z).natDegree = p ^ (v - l) := by
    rw [← show pb.gen = z from rfl, pb.natDegree_minpoly, ← pb.finrank]
    exact relative_finrank hp hl hlv F
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly F z
    (Polynomial.monic_X_pow_sub_C w (pow_ne_zero _ hp.ne_zero))
  · simp [hw]
  · rw [Polynomial.degree_X_pow_sub_C (pow_pos hp.pos _),
      Polynomial.degree_eq_natDegree (minpoly.ne_zero (IsIntegral.of_finite F z)), hdeg]

private lemma relative_norm {p v l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (w : F) (hw : z ^ (p ^ (v - l)) = algebraMap F K w) :
    Algebra.norm F z = w := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let pb : PowerBasis F K := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F z)
    (adjoin_over_larger_field (K := ℚ)
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz))
  have hmin := relative_minpoly hp hl hlv F z hz w hw
  have hd : pb.dim = p ^ (v - l) := by
    rw [← pb.finrank]
    exact relative_finrank hp hl hlv F
  rw [← show pb.gen = z from rfl, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    show pb.gen = z from rfl, hmin, hd]
  simp [Polynomial.coeff_X_pow,
    (pow_ne_zero (v - l) hp.ne_zero).symm, hodd.pow.neg_one_pow]

private lemma automorphism_powers_product {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (σ : K ≃ₐ[F] K) (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (z : K) :
    ∏ i ∈ Finset.range (Module.finrank F K), (σ ^ i) z =
      algebraMap K K (algebraMap F K (Algebra.norm F z)) := by
  classical
  rw [Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.norm_eq_prod_automorphisms]
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  rw [IsGalois.card_aut_eq_finrank] at ho
  let e : Fin (Module.finrank F K) ≃ (K ≃ₐ[F] K) :=
    (finCongr ho.symm).trans
      ((finEquivZPowers (isOfFinOrder_of_finite σ)).trans
        ((MulEquiv.subgroupCongr ((Subgroup.zpowers σ).eq_top_iff'.mpr hσ)).toEquiv.trans
          (Subgroup.topEquiv : (⊤ : Subgroup (K ≃ₐ[F] K)) ≃* _).toEquiv))
  rw [Finset.prod_range]
  exact Fintype.prod_equiv e _ _ (fun i ↦ by simp [e, finEquivZPowers_apply])

private lemma primePower_pow_root {K : Type*} [Field K] {p v l : ℕ}
    (hp : p.Prime) (hlv : l ≤ v) {z : K} (hz : IsPrimitiveRoot z (p ^ v)) :
    IsPrimitiveRoot (z ^ (p ^ (v - l))) (p ^ l) := by
  have hh := hz.pow_of_dvd (pow_ne_zero (v - l) hp.ne_zero)
    (pow_dvd_pow p (Nat.sub_le v l))
  have hq : p ^ v / p ^ (v - l) = p ^ l := by
    have he : p ^ v = p ^ (v - l) * p ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hlv]
    rw [he, Nat.mul_div_right _ (pow_pos hp.pos _)]
  rwa [hq] at hh

private lemma exists_zeta_power_automorphism {d : ℕ} [NeZero d]
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {d} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z d) (u : (ZMod d)ˣ) :
    ∃ σ : K ≃ₐ[ℚ] K, σ z = z ^ (u : ZMod d).val := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let pb := hz.powerBasis ℚ
  let z' := z ^ (u : ZMod d).val
  have hz' : IsPrimitiveRoot z' d := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  let pb' := hz'.powerBasis ℚ
  have hmin : minpoly ℚ pb.gen = minpoly ℚ pb'.gen := by
    simp only [pb, pb', IsPrimitiveRoot.powerBasis_gen]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d))).symm.trans
      (hz'.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)))
  refine ⟨pb.equivOfMinpoly pb' hmin, ?_⟩
  exact pb.equivOfMinpoly_gen pb' hmin

private lemma aut_eq_of_zeta_eq {d : ℕ} [NeZero d] {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {d} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z d) {σ τ : K ≃ₐ[ℚ] K}
    (h : σ z = τ z) : σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hz.powerBasis ℚ).algHom_ext
  exact h

private lemma adjoin_pow_cyclotomic {p v l : ℕ} (hp : p.Prime) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v)) :
    IsCyclotomicExtension {p ^ l} ℚ
      (IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}) := by
  let : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let : Algebra.IsIntegral ℚ K := IsCyclotomicExtension.integral {p ^ v} ℚ K
  convert (primePower_pow_root hp hlv hz).intermediateField_adjoin_isCyclotomicExtension ℚ using 1
  exact Subsingleton.elim _ _

private lemma automorphism_order_from_generator {d : ℕ} [NeZero d]
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {d} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z d) (r : ℕ) (σ : K ≃ₐ[ℚ] K)
    (hσ : σ z = z ^ r) : orderOf σ = orderOf (r : ZMod d) := by
  have hpow (j : ℕ) : (σ ^ j) z = z ^ (r ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hσ, ← pow_mul, pow_succ']
  apply orderOf_eq_orderOf_iff.mpr
  intro j
  constructor
  · intro h
    have hh := hpow j
    rw [h, AlgEquiv.one_apply] at hh
    have hmod : r ^ j ≡ 1 [MOD d] := by
      have hp : z ^ (r ^ j) = z ^ 1 := by simpa using hh.symm
      simpa only [← hz.eq_orderOf] using
        (hz.isOfFinOrder (NeZero.ne d)).pow_eq_pow_iff_modEq.mp hp
    rw [← Nat.cast_pow, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  · intro h
    apply aut_eq_of_zeta_eq z hz
    rw [hpow, AlgEquiv.one_apply]
    have hh : ((r ^ j : ℕ) : ZMod d) = (1 : ℕ) := by simpa using h
    exact (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)
      hz.pow_eq_one).trans (pow_one z)

private lemma automorphism_restrict_fixed {K : Type*} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) (σ : K ≃ₐ[ℚ] K)
    (h : ∀ x : F, σ x = x) :
    ∃ τ : K ≃ₐ[F] K, ∀ x, τ x = σ x := by
  refine ⟨{ σ.toRingEquiv with commutes' := ?_ }, fun _ ↦ rfl⟩
  exact h

private lemma fixed_adjoin_of_fixed {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) (z : K) (hz : σ z = z) :
    ∀ x : IntermediateField.adjoin ℚ {z}, σ x = x := by
  rintro ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => simpa only [Set.mem_singleton_iff.mp hy] using hz
  | algebraMap a => exact σ.commutes a
  | add x y hx hy hix hiy => rw [map_add, hix, hiy]
  | mul x y hx hy hix hiy => rw [map_mul, hix, hiy]
  | inv x hx hix => rw [map_inv₀, hix]

private lemma exists_relative_automorphism {p v l : ℕ} (hp : p.Prime)
    (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (r : (ZMod (p ^ v))ˣ)
    (hfix : (r : ZMod (p ^ v)).val ≡ 1 [MOD p ^ l])
    (hr : orderOf (r : ZMod (p ^ v)) = p ^ (v - l)) :
    let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}
    ∃ σ : K ≃ₐ[F] K,
      σ z = z ^ (r : ZMod (p ^ v)).val ∧
      (∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ v} ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}
  let : IsCyclotomicExtension {p ^ l} ℚ F := adjoin_pow_cyclotomic hp hlv z hz
  obtain ⟨σ, hσ⟩ := exists_zeta_power_automorphism z hz r
  have hfixed : σ (z ^ (p ^ (v - l))) = z ^ (p ^ (v - l)) := by
    rw [map_pow, hσ, pow_right_comm]
    exact (pow_eq_pow_of_modEq hfix (primePower_pow_root hp hlv hz).pow_eq_one).trans
      (pow_one _)
  obtain ⟨τ, hτ⟩ := automorphism_restrict_fixed F σ (fixed_adjoin_of_fixed σ _ hfixed)
  refine ⟨τ, (hτ z).trans hσ, ?_⟩
  have hsigma : τ.restrictScalars ℚ = σ := AlgEquiv.ext hτ
  have ho : orderOf τ = p ^ (v - l) := by
    rw [← orderOf_injective (AlgEquiv.restrictScalarsHom ℚ)
      (AlgEquiv.restrictScalarsHom_injective ℚ) τ,
      AlgEquiv.restrictScalarsHom_apply, hsigma,
      automorphism_order_from_generator z hz _ σ hσ]
    simpa only [ZMod.natCast_zmod_val] using hr
  have htop : Subgroup.zpowers τ = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers τ)).mp
    rw [Nat.card_zpowers, IsGalois.card_aut_eq_finrank, relative_finrank hp hl hlv F, ho]
  intro τ'
  rw [htop]
  trivial

end MetacyclicCyclotomic

namespace MetacyclicConstruction

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic

private structure BlockData (p L d v qA qB : ℕ) (G : Type*) [Group G] (a b : G) where
  root : CyclotomicField (p ^ L) ℚ
  primitive : IsPrimitiveRoot root (p ^ L)
  hom : MonoidAlgebra ℚ G →ₐ[ℚ]
    Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L) ℚ)
  surjective : Function.Surjective hom
  a_power : hom (MonoidAlgebra.single a 1) ^ d =
    algebraMap (CyclotomicField (p ^ L) ℚ) _ (root ^ qA)
  b_power : hom (MonoidAlgebra.single b 1) ^ d =
    algebraMap (CyclotomicField (p ^ L) ℚ) _ (root ^ qB)
  a_cyclotomic : Polynomial.aeval (hom (MonoidAlgebra.single a 1))
    (Polynomial.cyclotomic (p ^ v) ℚ) = 0

private lemma primitive_aeval_cyclotomic {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℕ} (hd : 0 < d) {z : K} (hz : IsPrimitiveRoot z d) :
    Polynomial.aeval z (Polynomial.cyclotomic d ℚ) = 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (d : K) := hz.neZero'
  rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
  exact hz.isRoot_cyclotomic hd

private lemma diagonal_cyclotomic {F K : Type*} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra F K]
    {ι : Type*} (z : ι → K) {v : ℕ} (hv : 0 < v)
    (hz : ∀ i, IsPrimitiveRoot (z i) v) :
    Polynomial.aeval (diagonalLmulHom (F := F) ι z)
      (Polynomial.cyclotomic v ℚ) = 0 := by
  let f := (diagonalLmulHom (F := F) (K := K) ι).restrictScalars ℚ
  have hh : Polynomial.aeval z (Polynomial.cyclotomic v ℚ) = 0 := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    exact primitive_aeval_cyclotomic hv (hz i)
  change Polynomial.aeval (f z) (Polynomial.cyclotomic v ℚ) = 0
  rw [Polynomial.aeval_algHom_apply, hh, map_zero]

private def endoMatrixEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (d : ℕ) (hd : Module.finrank F V = d) :
    Module.End F V ≃ₐ[F] Matrix (Fin d) (Fin d) F :=
  LinearMap.toMatrixAlgEquiv ((Module.finBasis F V).reindex (finCongr hd))

private lemma transport_block {G : Type*} [Group G] (a b : G)
    {p L d v qA qB : ℕ} (hp : p.Prime)
    {F V : Type*} [Field F] [Algebra ℚ F]
    [IsCyclotomicExtension {p ^ L} ℚ F]
    [AddCommGroup V] [Module F V] [Module ℚ V] [IsScalarTower ℚ F V]
    [FiniteDimensional F V]
    (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ L))
    (ρ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End F V) (hρ : Function.Surjective ρ)
    (hd : Module.finrank F V = d)
    (ha : ρ (MonoidAlgebra.single a 1) ^ d = algebraMap F _ (ζ ^ qA))
    (hb : ρ (MonoidAlgebra.single b 1) ^ d = algebraMap F _ (ζ ^ qB))
    (hc : Polynomial.aeval (ρ (MonoidAlgebra.single a 1))
      (Polynomial.cyclotomic (p ^ v) ℚ) = 0) :
    Nonempty (BlockData p L d v qA qB G a b) := by
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let eF : F ≃ₐ[ℚ] CyclotomicField (p ^ L) ℚ :=
    IsCyclotomicExtension.algEquiv {p ^ L} ℚ F _
  let eV := endoMatrixEquiv (V := V) d hd
  let e : Module.End F V ≃ₐ[ℚ]
      Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L) ℚ) :=
    (eV.restrictScalars ℚ).trans (eF.mapMatrix (m := Fin d))
  have hscalar (x : F) : e (algebraMap F (Module.End F V) x) =
      algebraMap (CyclotomicField (p ^ L) ℚ) _ (eF x) := by
    change eF.mapMatrix (eV (algebraMap F (Module.End F V) x)) = _
    rw [eV.commutes]
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  refine ⟨⟨eF ζ, hζ.map_of_injective eF.injective,
    e.toAlgHom.comp ρ, e.surjective.comp hρ, ?_, ?_, ?_⟩⟩
  · change e (ρ (MonoidAlgebra.single a 1)) ^ d = _
    rw [← map_pow, ha, hscalar, map_pow]
  · change e (ρ (MonoidAlgebra.single b 1)) ^ d = _
    rw [← map_pow, hb, hscalar, map_pow]
  · change Polynomial.aeval (e (ρ (MonoidAlgebra.single a 1))) _ = 0
    exact (Polynomial.aeval_algHom_apply e.toAlgHom _ _).trans
      ((congrArg e hc).trans e.map_zero)

private lemma pow_congr_mod {K : Type*} [Field K] {N : ℕ} {z : K}
    (hz : z ^ N = 1) {i j : ℕ} (h : (i : ZMod N) = (j : ZMod N)) :
    z ^ i = z ^ j :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp h) hz

private lemma full_cyclotomic_diagonals {p h v L r : ℕ} (hp : p.Prime)
    (hh : 1 ≤ h) (hhL : h ≤ L) (hLv : L ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v)) (hrp : Nat.Coprime r p)
    (hrL : orderOf (r : ZMod (p ^ L)) = p ^ (L - h)) :
    let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - L))}
    (∀ i : Fin (p ^ (L - h)),
      Algebra.adjoin F {z ^ (r ^ i.val)} = ⊤) ∧
    Function.Injective (fun i : Fin (p ^ (L - h)) ↦ minpoly F (z ^ (r ^ i.val))) := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - L))}
  let : IsCyclotomicExtension {p ^ L} ℚ F := adjoin_pow_cyclotomic hp hLv z hz
  have hprim (i : ℕ) : IsPrimitiveRoot (z ^ (r ^ i)) (p ^ v) :=
    hz.pow_of_coprime _ ((hrp.pow_left i).pow_right v)
  refine ⟨fun i ↦ adjoin_over_larger_field (K := ℚ)
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (hprim i.val)), ?_⟩
  intro i j hij
  change minpoly F (z ^ (r ^ i.val)) = minpoly F (z ^ (r ^ j.val)) at hij
  let w : F := ⟨z ^ (p ^ (v - L)), IntermediateField.mem_adjoin_simple_self _ _⟩
  have hmin (i : ℕ) : minpoly F (z ^ (r ^ i)) =
      Polynomial.X ^ (p ^ (v - L)) - Polynomial.C (w ^ (r ^ i)) := by
    apply relative_minpoly hp (le_trans hh hhL) hLv F _ (hprim i)
    change (z ^ (r ^ i)) ^ (p ^ (v - L)) =
      (z ^ (p ^ (v - L))) ^ (r ^ i)
    exact pow_right_comm z _ _
  rw [hmin i.val, hmin j.val] at hij
  have hw : w ^ (r ^ i.val) = w ^ (r ^ j.val) := by
    have hc := congrArg (fun f : Polynomial F ↦ f.coeff 0) hij
    simpa only [Polynomial.coeff_sub, Polynomial.coeff_C, sub_right_inj, ite_true] using hc
  have hprimw : IsPrimitiveRoot w (p ^ L) := by
    apply (IsPrimitiveRoot.coe_submonoidClass_iff).mp
    exact primePower_pow_root hp hLv hz
  have he : r ^ i.val ≡ r ^ j.val [MOD p ^ L] := by
    simpa only [← hprimw.eq_orderOf] using
      (hprimw.isOfFinOrder (pow_ne_zero _ hp.ne_zero)).pow_eq_pow_iff_modEq.mp hw
  have he' : (r : ZMod (p ^ L)) ^ i.val = (r : ZMod (p ^ L)) ^ j.val := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  exact Fin.ext (pow_injOn_Iio_orderOf (by simp [hrL]) (by simp [hrL]) he')

private lemma orbit_scalar_power {p h t L r : ℕ} (_hp : p.Prime) (_hhL : h ≤ L)
    {K : Type*} [Field K] (z : K) (hz : z ^ (p ^ (h + t)) = 1)
    (hfix : (r : ZMod (p ^ h)) = 1) :
    ∀ i : Fin (p ^ (L - h)), (z ^ (r ^ i.val)) ^ (p ^ t) = z ^ (p ^ t) := by
  intro i
  rw [pow_right_comm]
  have hz' : (z ^ (p ^ t)) ^ (p ^ h) = 1 := by
    rw [← pow_mul, ← pow_add, add_comm, hz]
  have hmod : ((r ^ i.val : ℕ) : ZMod (p ^ h)) = (1 : ℕ) := by
    rw [Nat.cast_pow, hfix, one_pow, Nat.cast_one]
  exact (pow_congr_mod hz' hmod).trans (pow_one _)

private lemma build_shift_block {p n m h t L r qA qB : ℕ}
    (hp : p.Prime) (hh : 1 ≤ h) (hhL : h ≤ L) (hLv : L ≤ h + t)
    (hvn : h + t ≤ n) (htm : t ≤ m)
    (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {p ^ (h + t)} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ (h + t)))
    (ζ : IntermediateField.adjoin ℚ {z ^ (p ^ (h + t - L))})
    (hζ : IsPrimitiveRoot ζ (p ^ L))
    (hζA : z ^ (p ^ t) = algebraMap _ K (ζ ^ qA))
    (hζB : (ζ ^ qB) ^ (p ^ (m - t)) = 1)
    (hgens : Algebra.adjoin ℚ {ζ ^ qA, ζ ^ qB} = ⊤)
    (c : K) (hc : c ≠ 0)
    (hnorm : Algebra.norm (IntermediateField.adjoin ℚ
      {z ^ (p ^ (h + t - L))}) c = ζ ^ qB) :
    Nonempty (BlockData p L (p ^ t) (h + t) qA qB
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let : NeZero (p ^ (h + t)) := ⟨pow_ne_zero (h + t) hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ (h + t)} ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (h + t)} ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (h + t - L))}
  let : IsCyclotomicExtension {p ^ L} ℚ F := adjoin_pow_cyclotomic hp hLv z hz
  let d := p ^ (L - h)
  let D := p ^ (h + t - L)
  have hd : 0 < d := pow_pos hp.pos _
  have hdim : Module.finrank F K = D := relative_finrank hp (le_trans hh hhL) hLv F
  have hdD : d * D = p ^ t := by
    dsimp [d, D]
    rw [← pow_add]
    congr 1
    omega
  let u : (ZMod (p ^ (h + t)))ˣ := ZMod.unitOfCoprime (r ^ d)
    ((hrp.pow_left d).pow_right (h + t))
  have hfixu : (u : ZMod (p ^ (h + t))).val ≡ 1 [MOD p ^ L] := by
    have hfix := power_fix_lower hp hhL (hr L (le_trans hLv hvn))
    have he : ((u : ZMod (p ^ (h + t))).val : ZMod (p ^ L)) = (r ^ d : ℕ) := by
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hLv) (ZMod (p ^ L)))
        (ZMod.natCast_zmod_val (u : ZMod (p ^ (h + t))))
      simpa only [u, map_natCast, ZMod.coe_unitOfCoprime, map_pow, map_natCast] using hcast
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [he]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hfix
  have huorder : orderOf (u : ZMod (p ^ (h + t))) = p ^ (h + t - L) := by
    simp only [u, ZMod.coe_unitOfCoprime, Nat.cast_pow]
    exact action_power_order hp hhL hLv (hr (h + t) hvn)
  obtain ⟨σ, hσz, hσgen⟩ := exists_relative_automorphism hp
    (le_trans hh hhL) hLv z hz u hfixu huorder
  have hσ : σ z = z ^ (r ^ d) := by
    rw [hσz]
    apply pow_congr_mod hz.pow_eq_one
    simp [u]
  have hσD : σ ^ D = 1 := by
    have ho := orderOf_eq_card_of_forall_mem_zpowers hσgen
    rw [IsGalois.card_aut_eq_finrank, hdim] at ho
    exact ho ▸ pow_orderOf_eq_one σ
  have hprod : ∏ i ∈ Finset.range D, (σ ^ i) c = algebraMap F K (ζ ^ qB) := by
    rw [← hdim, automorphism_powers_product σ hσgen, hnorm]
    rfl
  let T := twistedOperator c σ
  let A := diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val))
  let B := shiftN T d hd 1
  have hA : A ^ (p ^ n) = 1 := by
    apply primitive_diagonal_period
    exact (hz.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvn)
  have hB : B ^ (p ^ m) = 1 := by
    have he : d * D * p ^ (m - t) = p ^ m := by
      rw [hdD, ← pow_add, Nat.add_sub_of_le htm]
    rw [← he]
    exact cyclic_shift_period d D (p ^ (m - t)) hd c σ (ζ ^ qB) hσD hprod hζB
  have hcomm : B * A = A ^ (r : ZMod (p ^ n)).val * B := by
    have hcomm0 := cyclic_shift_relation d hd c z σ r hσ
    have hpow : A ^ r = A ^ (r : ZMod (p ^ n)).val := by
      rw [ZMod.val_natCast]
      exact pow_eq_pow_mod _ hA
    exact hcomm0.trans (congrArg (fun x ↦ x * B) hpow)
  let ρ := metacyclicLift (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm
  have hρA : ρ (MonoidAlgebra.single (SemidirectProduct.inl (Multiplicative.ofAdd 1)) 1) = A := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inl (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm 1
  have hρB : ρ (MonoidAlgebra.single (SemidirectProduct.inr (Multiplicative.ofAdd 1)) 1) = B := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inr (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm 1
  have hApow : A ^ (p ^ t) = algebraMap F _ (ζ ^ qA) := by
    rw [show A = diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) from rfl,
      ← map_pow]
    apply LinearMap.ext
    intro x
    funext i
    change (z ^ (r ^ i.val)) ^ (p ^ t) * x i = (algebraMap F K (ζ ^ qA)) * x i
    rw [orbit_scalar_power hp hhL z hz.pow_eq_one
      (pow_one_of_order (le_trans (Nat.le_add_right h t) hvn) hr), hζA]
  have hBpow : B ^ (p ^ t) = algebraMap F _ (ζ ^ qB) := by
    rw [← hdD]
    exact cyclic_shift_power_scalar d D hd c σ _ hσD hprod
  have hsurj : Function.Surjective ρ := by
    obtain ⟨hg, hne⟩ := full_cyclotomic_diagonals hp hh hhL hLv z hz hrp
      (hr L (le_trans hLv hvn))
    apply shift_representation_surjective d ρ hd σ c hc hσgen
      (fun i ↦ z ^ (r ^ i.val)) (fun i ↦ IsIntegral.of_finite F _) hg hne
    · exact ⟨_, hρA⟩
    · exact ⟨_, hρB⟩
    · apply contains_scalars_of_generators ρ.range (ζ ^ qA) (ζ ^ qB)
      · rw [← hApow]
        exact ρ.range.pow_mem ⟨_, hρA⟩ _
      · rw [← hBpow]
        exact ρ.range.pow_mem ⟨_, hρB⟩ _
      · exact hgens
  have hvdim : Module.finrank F (Fin d → K) = p ^ t := by
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
    exact hdD
  apply transport_block _ _ hp ζ hζ ρ hsurj hvdim
  · rw [hρA]
    exact hApow
  · rw [hρB]
    exact hBpow
  · rw [hρA]
    exact diagonal_cyclotomic _ (pow_pos hp.pos _) fun i ↦
      hz.pow_of_coprime _ ((hrp.pow_left i.val).pow_right _)

private lemma adjoin_pair_top_left {F : Type*} [Field F] [Algebra ℚ F] (z w : F)
    (hz : Algebra.adjoin ℚ {z} = ⊤) : Algebra.adjoin ℚ {z, w} = ⊤ := by
  apply top_unique
  rw [← hz]
  exact Algebra.adjoin_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx])

private lemma adjoin_pair_top_right {F : Type*} [Field F] [Algebra ℚ F] (z w : F)
    (hw : Algebra.adjoin ℚ {w} = ⊤) : Algebra.adjoin ℚ {z, w} = ⊤ := by
  rw [Set.pair_comm]
  exact adjoin_pair_top_left w z hw

private lemma base_block {p n m h t r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (j : Fin (p ^ min h (m - t))) :
    Nonempty (BlockData p h (p ^ t) (h + t) 1
      (p ^ (h - min h (m - t)) * j.val)
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ (h + t)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let K := CyclotomicField (p ^ (h + t)) ℚ
  let z := IsCyclotomicExtension.zeta (p ^ (h + t)) ℚ K
  have hz := IsCyclotomicExtension.zeta_spec (p ^ (h + t)) ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (h + t - h))}
  let ζ : F := ⟨z ^ (p ^ (h + t - h)), IntermediateField.mem_adjoin_simple_self _ _⟩
  let : IsCyclotomicExtension {p ^ h} ℚ F := adjoin_pow_cyclotomic hp (Nat.le_add_right _ _) z hz
  have hζ : IsPrimitiveRoot ζ (p ^ h) := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact primePower_pow_root hp (Nat.le_add_right _ _) hz
  let q := p ^ (h - min h (m - t)) * j.val
  have hn : Algebra.norm F z = ζ :=
    relative_norm hp hodd hh (Nat.le_add_right _ _) F z hz ζ rfl
  refine build_shift_block hp hh (le_refl h) (Nat.le_add_right _ _) hvn htm hrp hr φ hφ
    z hz ζ hζ ?_ ?_ ?_ (z ^ q) ?_ ?_
  · simp [ζ]
  · have hd : p ^ h ∣ q * p ^ (m - t) := by
      rw [show q * p ^ (m - t) =
        (p ^ (h - min h (m - t)) * p ^ (m - t)) * j.val by dsimp [q]; ac_rfl]
      exact dvd_mul_of_dvd_left (by
        rw [← pow_add]
        exact pow_dvd_pow p (by omega)) _
    rw [← pow_mul]
    exact (hζ.pow_eq_one_iff_dvd _).mpr hd
  · apply adjoin_pair_top_left
    simpa only [pow_one] using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  · exact pow_ne_zero q (hz.ne_zero (NeZero.ne _))
  · rw [map_pow, hn]

private lemma units_lift_inverse {p h L : ℕ} (hp : p.Prime) (hhL : h ≤ L)
    (a : (ZMod (p ^ h))ˣ) :
    ∃ l : ℕ, Nat.Coprime l (p ^ L) ∧ (l * (a : ZMod (p ^ h)).val : ZMod (p ^ h)) = 1 := by
  let : NeZero (p ^ L) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hhL) a⁻¹
  refine ⟨(u : ZMod (p ^ L)).val, ZMod.val_coe_unit_coprime u, ?_⟩
  have he : ((u : ZMod (p ^ L)).val : ZMod (p ^ h)) = (a⁻¹ : (ZMod (p ^ h))ˣ) := by
    have hc := congrArg (fun x : (ZMod (p ^ h))ˣ ↦ (x : ZMod (p ^ h))) hu
    simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using hc
  rw [he, ZMod.natCast_zmod_val]
  exact Units.inv_mul a

private lemma tail_block_small {p n m h t L r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h)
    (hhL : h < L) (hLv : L ≤ h + t) (hLm : L ≤ m - t)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (a : (ZMod (p ^ h))ˣ) :
    Nonempty (BlockData p L (p ^ t) (h + t)
      (p ^ (L - h) * (a : ZMod (p ^ h)).val) 1
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ (h + t)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ L) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let K := CyclotomicField (p ^ (h + t)) ℚ
  let z := IsCyclotomicExtension.zeta (p ^ (h + t)) ℚ K
  have hz := IsCyclotomicExtension.zeta_spec (p ^ (h + t)) ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (h + t - L))}
  let w : F := ⟨z ^ (p ^ (h + t - L)), IntermediateField.mem_adjoin_simple_self _ _⟩
  let : IsCyclotomicExtension {p ^ L} ℚ F := adjoin_pow_cyclotomic hp hLv z hz
  have hw : IsPrimitiveRoot w (p ^ L) := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact primePower_pow_root hp hLv hz
  obtain ⟨l, hl, hla⟩ := units_lift_inverse hp hhL.le a
  let ζ := w ^ l
  have hζ : IsPrimitiveRoot ζ (p ^ L) := hw.pow_of_coprime l hl
  refine build_shift_block hp hh hhL.le hLv hvn htm hrp hr φ hφ z hz ζ hζ
    ?_ ?_ ?_ (z ^ l) ?_ ?_
  · have he : p ^ (h + t - L) * p ^ (L - h) = p ^ t := by
      rw [← pow_add]; congr 1; omega
    change z ^ (p ^ t) = ((z ^ (p ^ (h + t - L))) ^ l) ^
      (p ^ (L - h) * (a : ZMod (p ^ h)).val)
    rw [← pow_mul, ← pow_mul]
    have hexp : p ^ (h + t - L) * (l * (p ^ (L - h) * (a : ZMod (p ^ h)).val)) =
        p ^ t * (l * (a : ZMod (p ^ h)).val) := by rw [← he]; ac_rfl
    rw [hexp, pow_mul]
    have hz' := primePower_pow_root hp (Nat.le_add_right h t) hz
    simp only [Nat.add_sub_cancel_left] at hz'
    symm
    exact (pow_congr_mod hz'.pow_eq_one
      (by simpa only [Nat.cast_mul, Nat.cast_one] using hla)).trans (pow_one _)
  · simp only [pow_one]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hLm)
  · apply adjoin_pair_top_right
    simpa only [pow_one] using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  · exact pow_ne_zero l (hz.ne_zero (NeZero.ne _))
  · rw [map_pow, relative_norm hp hodd (le_trans hh hhL.le) hLv F z hz w rfl, pow_one]

private lemma tail_block_large {p n m h t L r : ℕ}
    (hp : p.Prime) (hh : 1 ≤ h)
    (hvL : h + t ≤ L) (hLm : L ≤ m - t)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (a : (ZMod (p ^ h))ˣ) :
    Nonempty (BlockData p L (p ^ t) (h + t)
      (p ^ (L - h) * (a : ZMod (p ^ h)).val) 1
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let : NeZero (p ^ (h + t)) := ⟨pow_ne_zero (h + t) hp.ne_zero⟩
  let : NeZero (p ^ h) := ⟨pow_ne_zero h hp.ne_zero⟩
  let K := CyclotomicField (p ^ L) ℚ
  let ζ := IsCyclotomicExtension.zeta (p ^ L) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ L) ℚ K
  have hu : ¬p ∣ (a : ZMod (p ^ h)).val := by
    have hc := (ZMod.val_coe_unit_coprime a).of_dvd_right (dvd_pow_self p (by omega : h ≠ 0))
    intro hd
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl p))
  have ha : Nat.Coprime (a : ZMod (p ^ h)).val p := (hp.coprime_iff_not_dvd.mpr hu).symm
  let z := (ζ ^ (p ^ (L - (h + t)))) ^ (a : ZMod (p ^ h)).val
  have hz : IsPrimitiveRoot z (p ^ (h + t)) :=
    (primePower_pow_root hp hvL hζ).pow_of_coprime _ (ha.pow_right _)
  let d := p ^ t
  have hd : 0 < d := pow_pos hp.pos _
  let A := diagonalLmulHom (F := K) (Fin d) (fun i ↦ z ^ (r ^ i.val))
  let T : Module.End K K := Algebra.lmul K K ζ
  let B := shiftN T d hd 1
  have hA : A ^ (p ^ n) = 1 :=
    primitive_diagonal_period d _ r z ((hz.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvn))
  have hBpow : B ^ d = algebraMap K (Module.End K (Fin d → K)) ζ := by
    rw [shiftN_pow]
    have he := shiftN_multiple T d hd 1
    simp only [mul_one, pow_one] at he
    rw [he]
    rfl
  have hB : B ^ (p ^ m) = 1 := by
    have he : p ^ m = d * p ^ (m - t) := by
      dsimp [d]; rw [← pow_add, Nat.add_sub_of_le htm]
    rw [he, pow_mul, hBpow, ← map_pow]
    have he := (hζ.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hLm)
    rw [he, map_one]
  have hfix : z ^ (r ^ d) = z := by
    have he : ((r ^ d : ℕ) : ZMod (p ^ (h + t))) = (1 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_one]
      have ho := hr (h + t) hvn
      simpa only [Nat.add_sub_cancel_left, ho] using
        pow_orderOf_eq_one (r : ZMod (p ^ (h + t)))
    exact (pow_congr_mod hz.pow_eq_one he).trans (pow_one _)
  have hcomm0 : B * A = A ^ r * B := by
    have he := cyclic_shift_relation d hd ζ z (1 : K ≃ₐ[K] K) r hfix.symm
    have heT : twistedOperator ζ (1 : K ≃ₐ[K] K) = T := by
      apply LinearMap.ext
      intro x
      simp [T, twistedOperator]
    simpa only [heT] using he
  have hcomm : B * A = A ^ (r : ZMod (p ^ n)).val * B := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hA]
    exact hcomm0
  let ρ := metacyclicLift (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm
  have hρA : ρ (MonoidAlgebra.single (SemidirectProduct.inl (Multiplicative.ofAdd 1)) 1) = A := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inl (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm 1
  have hρB : ρ (MonoidAlgebra.single (SemidirectProduct.inr (Multiplicative.ofAdd 1)) 1) = B := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inr (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm 1
  have hApow : A ^ d = algebraMap K _
      (ζ ^ (p ^ (L - h) * (a : ZMod (p ^ h)).val)) := by
    dsimp only [A]
    rw [← map_pow]
    apply LinearMap.ext
    intro x
    funext i
    change (z ^ (r ^ i.val)) ^ d * x i = _
    have he := orbit_scalar_power (h := h) (t := t) (L := h + t) hp
      (Nat.le_add_right h t) z hz.pow_eq_one
      (pow_one_of_order (le_trans (Nat.le_add_right h t) hvn) hr)
      (show Fin (p ^ ((h + t) - h)) from ⟨i.val, by simp [d]⟩)
    change (z ^ (r ^ i.val)) ^ (p ^ t) = z ^ (p ^ t) at he
    rw [he]
    change z ^ d * x i = (ζ ^ (p ^ (L - h) * (a : ZMod (p ^ h)).val)) * x i
    congr 1
    dsimp [z, d]
    rw [← pow_mul, ← pow_mul]
    congr 1
    have he : p ^ (L - (h + t)) * p ^ t = p ^ (L - h) := by
      rw [← pow_add]; congr 1; omega
    rw [← he]
    ac_rfl
  have hscalars : ∀ x : K, algebraMap K (Module.End K (Fin d → K)) x ∈ ρ.range := by
    apply contains_scalars_of_generators ρ.range ζ ζ
    · rw [← hBpow]
      exact ρ.range.pow_mem ⟨_, hρB⟩ _
    · rw [← hBpow]
      exact ρ.range.pow_mem ⟨_, hρB⟩ _
    · simpa using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hsurj : Function.Surjective ρ := by
    apply shift_representation_surjective d ρ hd (1 : K ≃ₐ[K] K) ζ
      (hζ.ne_zero (NeZero.ne _)) (fun τ ↦ by
        have : τ = 1 := Subsingleton.elim _ _
        rw [this]
        exact Subgroup.one_mem _)
      (fun i ↦ z ^ (r ^ i.val)) (fun i ↦ IsIntegral.of_finite K _) (fun i ↦ by
        apply Algebra.eq_top_iff.mpr
        intro x
        exact Subalgebra.algebraMap_mem _ x)
    · intro i j hij
      have he : z ^ (r ^ i.val) = z ^ (r ^ j.val) := by
        simpa only [minpoly.eq_X_sub_C', sub_right_inj, Polynomial.C_inj] using hij
      have he' := (hz.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.mp he
      rw [← hz.eq_orderOf] at he'
      have heq : (r : ZMod (p ^ (h + t))) ^ i.val =
          (r : ZMod (p ^ (h + t))) ^ j.val := by
        simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he'
      apply Fin.ext
      exact pow_injOn_Iio_orderOf (by simp [hr (h + t) hvn, d])
        (by simp [hr (h + t) hvn, d]) heq
    · exact ⟨_, hρA⟩
    · exact ⟨_, hρB⟩
    · exact hscalars
  apply transport_block _ _ hp ζ hζ ρ hsurj (by simp [d])
  · rw [hρA]
    exact hApow
  · rw [hρB, pow_one]
    exact hBpow
  · rw [hρA]
    exact diagonal_cyclotomic _ (pow_pos hp.pos _) fun i ↦
      hz.pow_of_coprime _ ((hrp.pow_left i.val).pow_right _)

private lemma scalar_block {p n m h L r qA qB : ℕ}
    (hp : p.Prime) (hhn : h ≤ n)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ L} ℚ K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ L))
    (hA : (ζ ^ qA) ^ (p ^ h) = 1) (hB : (ζ ^ qB) ^ (p ^ m) = 1)
    (hg : Algebra.adjoin ℚ {ζ ^ qA, ζ ^ qB} = ⊤)
    (v : ℕ) (hv : IsPrimitiveRoot (ζ ^ qA) (p ^ v)) :
    Nonempty (BlockData p L 1 v qA qB
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hA' : (ζ ^ qA) ^ (p ^ n) = 1 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow p hhn
    rw [hd, pow_mul, hA, one_pow]
  have hpow : (ζ ^ qA) ^ r = ζ ^ qA := by
    have hf := pow_one_of_order hhn hr
    exact (pow_congr_mod hA (by simpa only [Nat.cast_one] using hf)).trans (pow_one _)
  have hcomm : ζ ^ qB * ζ ^ qA = (ζ ^ qA) ^ (r : ZMod (p ^ n)).val * ζ ^ qB := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hA', hpow, mul_comm]
  let f := metacyclicLift (F := ℚ) φ (r : ZMod (p ^ n)) hφ (ζ ^ qA) (ζ ^ qB) hA' hB hcomm
  have hfa : f (MonoidAlgebra.single (SemidirectProduct.inl (Multiplicative.ofAdd 1)) 1) = ζ ^ qA := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inl (F := ℚ) φ (r : ZMod (p ^ n)) hφ _ _ hA' hB hcomm 1
  have hfb : f (MonoidAlgebra.single (SemidirectProduct.inr (Multiplicative.ofAdd 1)) 1) = ζ ^ qB := by
    simpa only [Nat.cast_one, pow_one] using
      metacyclicLift_inr (F := ℚ) φ (r : ZMod (p ^ n)) hφ _ _ hA' hB hcomm 1
  have hsurj : Function.Surjective f := by
    apply f.range_eq_top.mp
    apply top_unique
    rw [← hg]
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨_, hfa⟩
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨_, hfb⟩
  let e : K ≃ₐ[K] Module.End K K :=
    (AlgEquiv.toOpposite K K).trans (AlgEquiv.moduleEndSelf K)
  let ρ := (e.restrictScalars ℚ).toAlgHom.comp f
  apply transport_block _ _ hp ζ hζ ρ (e.surjective.comp hsurj) (Module.finrank_self K)
  · change e (f _) ^ 1 = _
    rw [pow_one, hfa]
    exact e.commutes _
  · change e (f _) ^ 1 = _
    rw [pow_one, hfb]
    exact e.commutes _
  · change Polynomial.aeval (e (f _)) _ = 0
    rw [hfa]
    exact (Polynomial.aeval_algHom_apply (e.restrictScalars ℚ).toAlgHom _ _).trans
      ((congrArg e (primitive_aeval_cyclotomic (pow_pos hp.pos _) hv)).trans e.map_zero)

private lemma linear_base {p n m h v r : ℕ} (hp : p.Prime) (hhn : h ≤ n) (hvh : v ≤ h)
    (hr : ∀ w ≤ n, orderOf (r : ZMod (p ^ w)) = p ^ (w - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) (j : Fin (p ^ min v m)) :
    Nonempty (BlockData p v 1 v 1 (p ^ (v - min v m) * j.val)
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let K := CyclotomicField (p ^ v) ℚ
  let ζ := IsCyclotomicExtension.zeta (p ^ v) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ v) ℚ K
  apply scalar_block hp hhn hr φ hφ ζ hζ
  · rw [pow_one]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvh)
  · rw [← pow_mul]
    apply (hζ.pow_eq_one_iff_dvd _).mpr
    rw [show (p ^ (v - min v m) * j.val) * p ^ m =
      (p ^ (v - min v m) * p ^ m) * j.val by ac_rfl, ← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  · apply adjoin_pair_top_left
    simpa only [pow_one] using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  · simpa only [pow_one] using hζ

private lemma linear_tail {p n m h v L r : ℕ} (hp : p.Prime) (hhn : h ≤ n) (hvh : v ≤ h)
    (hvL : v < L) (hLm : L ≤ m)
    (hr : ∀ w ≤ n, orderOf (r : ZMod (p ^ w)) = p ^ (w - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) (a : (ZMod (p ^ v))ˣ) :
    Nonempty (BlockData p L 1 v (p ^ (L - v) * (a : ZMod (p ^ v)).val) 1
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let K := CyclotomicField (p ^ L) ℚ
  let ζ := IsCyclotomicExtension.zeta (p ^ L) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ L) ℚ K
  have ha : IsPrimitiveRoot (ζ ^ (p ^ (L - v) * (a : ZMod (p ^ v)).val)) (p ^ v) := by
    rw [pow_mul]
    exact (primePower_pow_root hp hvL.le hζ).pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  apply scalar_block hp hhn hr φ hφ ζ hζ
  · exact (ha.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvh)
  · rw [pow_one]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hLm)
  · apply adjoin_pair_top_right
    simpa only [pow_one] using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  · exact ha

end MetacyclicConstruction

namespace MetacyclicSeparation

open MetacyclicProof MetacyclicConstruction

private lemma separate_cyclotomic {G : Type*} [Group G] (a : G)
    {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Algebra ℚ A] [Algebra ℚ B]
    (f : MonoidAlgebra ℚ G →ₐ[ℚ] A) (g : MonoidAlgebra ℚ G →ₐ[ℚ] B)
    (n m : ℕ) (hnm : n ≠ m)
    (hf : Polynomial.aeval (f (MonoidAlgebra.single a 1)) (Polynomial.cyclotomic n ℚ) = 0)
    (hg : Polynomial.aeval (g (MonoidAlgebra.single a 1)) (Polynomial.cyclotomic m ℚ) = 0) :
    ∃ x : MonoidAlgebra ℚ G, g x = 0 ∧ f x ≠ 0 := by
  let q := Polynomial.cyclotomic m ℚ
  refine ⟨Polynomial.aeval (MonoidAlgebra.single a 1) q, ?_, ?_⟩
  · rw [sum_single_pow_eq_aeval]
    exact hg
  · rw [sum_single_pow_eq_aeval]
    exact (Polynomial.aeval_ne_zero_of_isCoprime
      (Polynomial.cyclotomic.isCoprime_rat hnm) _).resolve_left (not_not.mpr hf)

private lemma scalar_map_injective {F : Type*} [Field F] {d : ℕ} (hd : 0 < d) :
    Function.Injective (algebraMap F (Matrix (Fin d) (Fin d) F)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (algebraMap F _).injective

private lemma separate_scalar_power {G : Type*} [Group G] (a b : G)
    {F K A B : Type*} [Field F] [Field K] [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B]
    [Algebra F A] [Algebra K B]
    (hA : Function.Injective (algebraMap F A))
    (f : MonoidAlgebra ℚ G →ₐ[ℚ] A) (g : MonoidAlgebra ℚ G →ₐ[ℚ] B)
    (d q : ℕ) (u v : F) (u' v' : K)
    (hfa : f (MonoidAlgebra.single a 1) ^ d = algebraMap F A u)
    (hfb : f (MonoidAlgebra.single b 1) ^ d = algebraMap F A v)
    (hga : g (MonoidAlgebra.single a 1) ^ d = algebraMap K B u')
    (hgb : g (MonoidAlgebra.single b 1) ^ d = algebraMap K B v')
    (he : v' = u' ^ q) (hne : v ≠ u ^ q) :
    ∃ x : MonoidAlgebra ℚ G, g x = 0 ∧ f x ≠ 0 := by
  refine ⟨MonoidAlgebra.single b 1 ^ d - (MonoidAlgebra.single a 1 ^ d) ^ q, ?_, ?_⟩
  · rw [map_sub, map_pow, map_pow, map_pow, hga, hgb, he, map_pow, sub_self]
  · simp only [map_sub, map_pow, hfa, hfb]
    rw [← map_pow, ← map_sub]
    exact fun he ↦ hne (sub_eq_zero.mp (hA (he.trans (map_zero _).symm)))

private lemma distinct_root_powers {F : Type*} [Field F] {N : ℕ} (_hN : 0 < N)
    {z : F} (hz : IsPrimitiveRoot z N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : i ≠ j) : z ^ i ≠ z ^ j := fun h ↦ hij (hz.pow_inj hi hj h)

private lemma scaled_index_injective {p h e : ℕ} (hp : p.Prime) (_he : e ≤ h) :
    Function.Injective (fun i : Fin (p ^ e) ↦ p ^ (h - e) * i.val) := by
  intro i j hij
  exact Fin.ext (Nat.mul_left_cancel (pow_pos hp.pos _) hij)

private lemma scaled_index_lt {p h e : ℕ} (hp : p.Prime) (he : e ≤ h) (i : Fin (p ^ e)) :
    p ^ (h - e) * i.val < p ^ h := by
  have hmul := Nat.mul_lt_mul_of_pos_left i.isLt (pow_pos hp.pos (h - e))
  rwa [← pow_add, Nat.sub_add_cancel he] at hmul

private lemma separation_reverse {R A B : Type*} [Ring R] [Ring A] [Ring B]
    [IsSimpleRing A] [Nontrivial B] (f : R →+* A) (g : R →+* B)
    (hf : Function.Surjective f) (h : ∃ x, g x = 0 ∧ f x ≠ 0) :
    ∃ x, f x = 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hfx, hgx⟩ := exists_one_zero f g hf h
  exact ⟨1 - x, by rw [map_sub, map_one, hfx, sub_self], by
    rw [map_sub, map_one, hgx, sub_zero]; exact one_ne_zero⟩

private lemma separate_cyclotomic_power {G : Type*} [Group G] (a : G) (d : ℕ)
    {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Algebra ℚ A] [Algebra ℚ B]
    (f : MonoidAlgebra ℚ G →ₐ[ℚ] A) (g : MonoidAlgebra ℚ G →ₐ[ℚ] B)
    (n m : ℕ) (hnm : n ≠ m)
    (hf : Polynomial.aeval (f (MonoidAlgebra.single a 1) ^ d) (Polynomial.cyclotomic n ℚ) = 0)
    (hg : Polynomial.aeval (g (MonoidAlgebra.single a 1) ^ d) (Polynomial.cyclotomic m ℚ) = 0) :
    ∃ x : MonoidAlgebra ℚ G, g x = 0 ∧ f x ≠ 0 := by
  let q := Polynomial.cyclotomic m ℚ
  refine ⟨Polynomial.aeval (MonoidAlgebra.single a 1 ^ d) q, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, map_pow]
    exact hg
  · rw [← Polynomial.aeval_algHom_apply, map_pow]
    exact (Polynomial.aeval_ne_zero_of_isCoprime
      (Polynomial.cyclotomic.isCoprime_rat hnm) _).resolve_left (not_not.mpr hf)

private lemma scalar_cyclotomic {F A : Type*} [Field F] [Ring A] [Algebra ℚ F] [Algebra ℚ A]
    [Algebra F A] [IsScalarTower ℚ F A] {n : ℕ} (hn : 0 < n) {z : F}
    (hz : IsPrimitiveRoot z n) :
    Polynomial.aeval (algebraMap F A z) (Polynomial.cyclotomic n ℚ) = 0 := by
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ F A) _ _).trans
    ((congrArg (algebraMap F A) (primitive_aeval_cyclotomic hn hz)).trans (map_zero _))

private lemma tail_not_power {F : Type*} [Field F] {p H L : ℕ} (hp : p.Prime) (hHL : H < L)
    (z : F) (hz : IsPrimitiveRoot z (p ^ L)) (a q : ℕ) :
    z ≠ (z ^ (p ^ (L - H) * a)) ^ q := by
  intro he
  have hpow : z ^ (p ^ H) = 1 := by
    nth_rw 1 [he]
    rw [← pow_mul, ← pow_mul]
    have hh : p ^ L ∣ (p ^ (L - H) * a) * q * p ^ H := by
      have hpw : p ^ L = p ^ (L - H) * p ^ H := by
        rw [← pow_add, Nat.sub_add_cancel hHL.le]
      rw [show (p ^ (L - H) * a) * q * p ^ H =
        (p ^ (L - H) * p ^ H) * (a * q) by ac_rfl, ← hpw]
      exact dvd_mul_right _ _
    exact (hz.pow_eq_one_iff_dvd _).mpr (by simpa only [mul_assoc] using hh)
  exact (Nat.not_le_of_gt hHL) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((hz.pow_eq_one_iff_dvd _).mp hpow))

end MetacyclicSeparation

namespace MetacyclicAssembly

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation

private abbrev Range (l u : ℕ) := {i : ℕ // l ≤ i ∧ i ≤ u}

private abbrev Index (p H M : ℕ) :=
  Fin (p ^ min H M) ⊕ (Σ _L : Range (H + 1) M, (ZMod (p ^ H))ˣ)

private def level {p H M : ℕ} : Index p H M → ℕ
  | .inl _ => H
  | .inr i => i.1.val

private def firstPower {p H M : ℕ} : Index p H M → ℕ
  | .inl _ => 1
  | .inr i => p ^ (i.1.val - H) * (i.2 : ZMod (p ^ H)).val

private def secondPower {p H M : ℕ} : Index p H M → ℕ
  | .inl j => p ^ (H - min H M) * j.val
  | .inr _ => 1

private abbrev Component (p H M d : ℕ) (i : Index p H M) :=
  Matrix (Fin d) (Fin d) (CyclotomicField (p ^ level i) ℚ)

private abbrev ShellAlgebra (p H M d : ℕ) := (i : Index p H M) → Component p H M d i

private lemma make_nonlinear {p n m h t r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (i : Index p h (m - t)) :
    Nonempty (BlockData p (level i) (p ^ t) (h + t) (firstPower i) (secondPower i)
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  rcases i with j | ⟨L, a⟩
  · exact base_block hp hodd hh hvn htm hrp hr φ hφ j
  · by_cases hLv : L.val ≤ h + t
    · exact tail_block_small hp hodd hh (by omega) hLv L.prop.2 hvn htm hrp hr φ hφ a
    · exact tail_block_large hp hh (by omega) L.prop.2 hvn htm hrp hr φ hφ a

private lemma make_linear {p n m h v r : ℕ} (hp : p.Prime) (hhn : h ≤ n) (hvh : v ≤ h)
    (hr : ∀ w ≤ n, orderOf (r : ZMod (p ^ w)) = p ^ (w - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) (i : Index p v m) :
    Nonempty (BlockData p (level i) 1 v (firstPower i) (secondPower i)
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m)))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))) := by
  rcases i with j | ⟨L, a⟩
  · exact linear_base hp hhn hvh hr φ hφ j
  · exact linear_tail hp hhn hvh (by omega) L.prop.2 hr φ hφ a

private lemma separates_base {G : Type*} [Group G] (a b : G) {p H M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (i j : Fin (p ^ min H M)) (hij : i ≠ j)
    (f : BlockData p H d v 1 (p ^ (H - min H M) * i.val) G a b)
    (g : BlockData p H d v 1 (p ^ (H - min H M) * j.val) G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  apply separate_scalar_power a b (scalar_map_injective hd) f.hom g.hom
    d (p ^ (H - min H M) * j.val) (f.root ^ 1) _ (g.root ^ 1) _
    f.a_power f.b_power g.a_power g.b_power
  · rw [pow_one]
  · rw [pow_one]
    exact distinct_root_powers (pow_pos hp.pos _) f.primitive
      (scaled_index_lt hp (min_le_left H M) i) (scaled_index_lt hp (min_le_left H M) j)
      (fun h ↦ hij (scaled_index_injective hp (min_le_left H M) h))

private lemma separates_tail_same_level {G : Type*} [Group G] (a b : G) {p H L d v : ℕ}
    (hp : p.Prime) (hHL : H ≤ L) (hd : 0 < d)
    (i j : (ZMod (p ^ H))ˣ) (hij : i ≠ j)
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p L d v (p ^ (L - H) * (j : ZMod (p ^ H)).val) 1 G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  let : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  apply separate_scalar_power b a (scalar_map_injective hd) f.hom g.hom
    d (p ^ (L - H) * (j : ZMod (p ^ H)).val) (f.root ^ 1) _ (g.root ^ 1) _
    f.b_power f.a_power g.b_power g.a_power
  · rw [pow_one]
  · rw [pow_one]
    apply distinct_root_powers (pow_pos hp.pos _) f.primitive
    · exact scaled_index_lt hp hHL ⟨(i : ZMod (p ^ H)).val, ZMod.val_lt _⟩
    · exact scaled_index_lt hp hHL ⟨(j : ZMod (p ^ H)).val, ZMod.val_lt _⟩
    · intro he
      apply hij
      apply Units.ext
      apply ZMod.val_injective
      exact Nat.mul_left_cancel (pow_pos hp.pos _) he

private lemma separates_tail_levels {G : Type*} [Group G] (a b : G) {p H L L' d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hLL : L ≠ L')
    (i j : (ZMod (p ^ H))ˣ)
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p L' d v (p ^ (L' - H) * (j : ZMod (p ^ H)).val) 1 G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply separate_cyclotomic_power b d f.hom g.hom (p ^ L) (p ^ L')
    (fun he ↦ hLL ((Nat.pow_right_injective hp.two_le) he))
  · rw [f.b_power, pow_one]
    exact scalar_cyclotomic (pow_pos hp.pos _) f.primitive
  · rw [g.b_power, pow_one]
    exact scalar_cyclotomic (pow_pos hp.pos _) g.primitive

private lemma separates_tail_base {G : Type*} [Group G] (a b : G) {p H L M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hHL : H < L)
    (i : (ZMod (p ^ H))ˣ) (j : Fin (p ^ min H M))
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p H d v 1 (p ^ (H - min H M) * j.val) G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  apply separate_scalar_power a b (scalar_map_injective hd) f.hom g.hom
    d (p ^ (H - min H M) * j.val) _ (f.root ^ 1) (g.root ^ 1) _
    f.a_power f.b_power g.a_power g.b_power
  · rw [pow_one]
  · rw [pow_one]
    exact tail_not_power hp hHL f.root f.primitive _ _

private lemma shell_separates {G : Type*} [Group G] (a b : G) {p H M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d)
    (f : (i : Index p H M) → BlockData p (level i) d v (firstPower i) (secondPower i) G a b)
    (i j : Index p H M) (hij : i ≠ j) :
    ∃ x, (f j).hom x = 0 ∧ (f i).hom x ≠ 0 := by
  classical
  rcases i with i | ⟨L, i⟩ <;> rcases j with j | ⟨L', j⟩
  · exact separates_base a b hp hd i j (fun h ↦ hij (congrArg Sum.inl h)) _ _
  · let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact separation_reverse ((f (.inr ⟨L', j⟩)).hom.toRingHom)
      ((f (.inl i)).hom.toRingHom) (f _).surjective
      (separates_tail_base (H := H) (L := L'.val) a b hp hd (by omega) j i _ _)
  · exact separates_tail_base (H := H) (L := L.val) a b hp hd (by omega) i j _ _
  · by_cases hL : L = L'
    · subst L'
      exact separates_tail_same_level (H := H) (L := L.val) a b hp (by omega) hd i j
        (fun h ↦ hij (by subst j; rfl)) _ _
    · exact separates_tail_levels a b hp hd (fun he ↦ hL (Subtype.ext he)) i j _ _

end MetacyclicAssembly

section

open MetacyclicAssembly

local instance finiteRange (l u : ℕ) : Fintype (Range l u) :=
  Set.instFintypeIcc l u

namespace MetacyclicCounting

open MetacyclicAssembly MetacyclicProof MetacyclicCyclotomic

private def rangeEquivFin (l u : ℕ) : Range l u ≃ Fin (u + 1 - l) where
  toFun i := ⟨i.val - l, by have := i.prop; omega⟩
  invFun i := ⟨l + i.val, by have := i.isLt; omega⟩
  left_inv i := by apply Subtype.ext; have := i.prop; simp [Nat.add_sub_of_le this.1]
  right_inv i := by apply Fin.ext; simp

private lemma sum_rangeIndex {A : Type*} [AddCommMonoid A] (f : ℕ → A) (l u : ℕ) :
    (∑ i : Range l u, f i.val) = ∑ j ∈ Finset.range (u + 1 - l), f (l + j) := by
  rw [Finset.sum_range]
  exact Fintype.sum_equiv (rangeEquivFin l u) _ _ fun i ↦ by
    change f i.val = f (l + (i.val - l))
    rw [Nat.add_sub_of_le i.prop.1]

private lemma sum_totient_prime_pow (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (p ^ i).totient = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow_succ hp, pow_succ]
    have he : p ^ m * (p - 1) + p ^ m = p ^ m * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
    simpa only [mul_comm, add_comm] using he

private lemma sum_totient_interval (p l u : ℕ) (hp : p.Prime) (hlu : l ≤ u) :
    (∑ i : Range (l + 1) u, (p ^ i.val).totient) + p ^ l = p ^ u := by
  rw [sum_rangeIndex (fun i ↦ (p ^ i).totient) (l + 1) u]
  have he : u + 1 = (l + 1) + (u - l) := by omega
  have hsum := sum_totient_prime_pow p hp u
  rw [he, Finset.sum_range_add, sum_totient_prime_pow p hp l] at hsum
  simpa [show u + 1 - (l + 1) = u - l by omega, add_comm] using hsum

private lemma shell_weight (p H M : ℕ) (hp : p.Prime) :
    (p ^ min H M) * (p ^ H).totient +
      (p ^ H).totient * (∑ i : Range (H + 1) M, (p ^ i.val).totient) =
    (p ^ H).totient * p ^ M := by
  by_cases hHM : H ≤ M
  · have hs := sum_totient_interval p H M hp hHM
    rw [min_eq_left hHM, mul_comm (p ^ H)]
    rw [← mul_add, add_comm (p ^ H), hs]
  · have hempty : IsEmpty (Range (H + 1) M) := ⟨fun i ↦ by have := i.prop; omega⟩
    simp [min_eq_right (Nat.le_of_not_ge hHM), mul_comm]

private lemma finrank_shell (p H M d : ℕ) (hp : p.Prime) :
    Module.finrank ℚ (ShellAlgebra p H M d) = d * d * (p ^ H).totient * p ^ M := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hf (i : Index p H M) : Module.finrank ℚ (Component p H M d i) =
      d * d * (p ^ level i).totient := by
    rw [Module.finrank_matrix, Fintype.card_fin,
      finrank_primePower p (level i) hp]
  rw [Module.finrank_pi_fintype]
  simp_rw [hf]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [level, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu : Fintype.card (ZMod (p ^ H))ˣ = (p ^ H).totient := ZMod.card_units_eq_totient _
  rw [hu]
  rw [Finset.sum_congr rfl (fun i _ ↦ show
    (p ^ H).totient * (d * d * (p ^ i.val).totient) =
      d * d * (p ^ H).totient * (p ^ i.val).totient by ac_rfl)]
  rw [← Finset.mul_sum]
  calc
    _ = d * d * ((p ^ min H M) * (p ^ H).totient +
        (p ^ H).totient * (∑ i : Range (H + 1) M, (p ^ i.val).totient)) := by
          change (p ^ min H M) * (d * d * (p ^ H).totient) +
            (d * d * (p ^ H).totient) * (∑ i : Range (H + 1) M, (p ^ i.val).totient) = _
          ring
    _ = _ := by rw [shell_weight p H M hp]; ac_rfl

private lemma nonlinear_dimensions (p h m s : ℕ) (hp : p.Prime) (hh : 1 ≤ h) (hsm : s ≤ m) :
    p ^ (h + m) +
      ∑ t : Range 1 s, p ^ t.val * p ^ t.val * (p ^ h).totient * p ^ (m - t.val) =
    p ^ (h + s + m) := by
  induction s with
  | zero =>
    have : IsEmpty (Range 1 0) := ⟨fun t ↦ by have := t.prop; omega⟩
    simp
  | succ s ih =>
    have hsm' : s ≤ m := by omega
    have hs := ih hsm'
    rw [sum_rangeIndex (fun t ↦ p ^ t * p ^ t * (p ^ h).totient * p ^ (m - t)) 1 s] at hs
    rw [sum_rangeIndex (fun t ↦ p ^ t * p ^ t * (p ^ h).totient * p ^ (m - t)) 1 (s + 1)]
    simp only [Nat.add_sub_cancel] at hs ⊢
    rw [Finset.sum_range_succ, ← add_assoc, hs]
    have hpow : p ^ (s + 1) * p ^ (s + 1) * p ^ (m - (s + 1)) = p ^ (s + 1 + m) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have he : p ^ (1 + s) * p ^ (1 + s) * (p ^ h).totient * p ^ (m - (1 + s)) =
        p ^ (h + s + m) * (p - 1) := by
      rw [Nat.totient_prime_pow hp hh]
      calc
        _ = (p ^ (s + 1) * p ^ (s + 1) * p ^ (m - (s + 1))) * p ^ (h - 1) * (p - 1) := by
          rw [Nat.add_comm 1 s]
          ring
        _ = _ := by rw [hpow, ← pow_add]; congr 2; omega
    rw [he, add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
    rw [← pow_succ]
    congr 1
    omega

end MetacyclicCounting

namespace MetacyclicDecomposition

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation MetacyclicAssembly MetacyclicCounting

private abbrev TotalIndex (p h m s : ℕ) :=
  (Σ v : Range 0 h, Index p v.val m) ⊕ (Σ t : Range 1 s, Index p h (m - t.val))

private def totalLevel {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => level i.2
  | .inr i => level i.2

private def totalDimension {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl _ => 1
  | .inr i => p ^ i.1.val

private def totalExponent {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => i.1.val
  | .inr i => h + i.1.val

private def totalFirst {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => firstPower i.2
  | .inr i => firstPower i.2

private def totalSecond {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => secondPower i.2
  | .inr i => secondPower i.2

private abbrev TotalComponent (p h m s : ℕ) (i : TotalIndex p h m s) :=
  Matrix (Fin (totalDimension i)) (Fin (totalDimension i))
    (CyclotomicField (p ^ totalLevel i) ℚ)

private abbrev TotalAlgebra (p h m s : ℕ) := (i : TotalIndex p h m s) → TotalComponent p h m s i

private lemma total_dimension_pos {p h m s : ℕ} (hp : p.Prime) (i : TotalIndex p h m s) :
    0 < totalDimension i := by
  rcases i with i | i
  · exact Nat.zero_lt_one
  · exact pow_pos hp.pos _

private lemma total_separates {p h m s : ℕ} (hp : p.Prime) {G : Type*} [Group G] (a b : G)
    (f : (i : TotalIndex p h m s) → BlockData p (totalLevel i) (totalDimension i)
      (totalExponent i) (totalFirst i) (totalSecond i) G a b)
    (i j : TotalIndex p h m s) (hij : i ≠ j) :
    ∃ x, (f j).hom x = 0 ∧ (f i).hom x ≠ 0 := by
  classical
  let : Nonempty (Fin (totalDimension i)) := ⟨⟨0, total_dimension_pos hp i⟩⟩
  by_cases he : totalExponent i = totalExponent j
  · rcases i with ⟨v, i⟩ | ⟨t, i⟩ <;> rcases j with ⟨v', j⟩ | ⟨t', j⟩
    · have hv : v = v' := Subtype.ext he
      subst v'
      exact shell_separates (H := v.val) (M := m) (v := v.val) (d := 1) a b hp Nat.zero_lt_one
        (fun x ↦ f (.inl ⟨v, x⟩)) i j (fun hx ↦ hij (by subst j; rfl))
    · have hv := v.prop; have ht := t'.prop
      simp only [totalExponent] at he
      omega
    · have hv := v'.prop; have ht := t.prop
      simp only [totalExponent] at he
      omega
    · have ht : t = t' := Subtype.ext (Nat.add_left_cancel he)
      subst t'
      exact shell_separates (H := h) (M := m - t.val) (v := h + t.val) (d := p ^ t.val)
        a b hp (pow_pos hp.pos _)
        (fun x ↦ f (.inr ⟨t, x⟩)) i j (fun hx ↦ hij (by subst j; rfl))
  · exact separate_cyclotomic a (f i).hom (f j).hom _ _
      (fun hx ↦ he ((Nat.pow_right_injective hp.two_le) hx))
      (f i).a_cyclotomic (f j).a_cyclotomic

private lemma total_finrank (p h m s : ℕ) (hp : p.Prime) (hh : 1 ≤ h) (hsm : s ≤ m) :
    Module.finrank ℚ (TotalAlgebra p h m s) = p ^ (h + s + m) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [Module.finrank_pi_fintype, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have hlin (v : Range 0 h) :
      (∑ i : Index p v.val m, Module.finrank ℚ (TotalComponent p h m s (.inl ⟨v, i⟩))) =
      (p ^ v.val).totient * p ^ m := by
    rw [← Module.finrank_pi_fintype]
    exact (finrank_shell p v.val m 1 hp).trans (by simp)
  have hnon (t : Range 1 s) :
      (∑ i : Index p h (m - t.val), Module.finrank ℚ (TotalComponent p h m s (.inr ⟨t, i⟩))) =
      p ^ t.val * p ^ t.val * (p ^ h).totient * p ^ (m - t.val) := by
    rw [← Module.finrank_pi_fintype]
    exact finrank_shell p h (m - t.val) (p ^ t.val) hp
  simp_rw [hlin, hnon]
  rw [← Finset.sum_mul, sum_rangeIndex (fun v ↦ (p ^ v).totient) 0 h]
  simp only [Nat.sub_zero, zero_add]
  rw [sum_totient_prime_pow p hp h, ← pow_add]
  exact nonlinear_dimensions p h m s hp hh hsm

private lemma total_decomposition {p n m h s r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h) (hn : n = h + s) (hsm : s ≤ m)
    (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) :
    Nonempty (MonoidAlgebra ℚ
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m))) ≃ₐ[ℚ]
      TotalAlgebra p h m s) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m))
  let a : G := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : G := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hf (i : TotalIndex p h m s) : Nonempty (BlockData p (totalLevel i) (totalDimension i)
      (totalExponent i) (totalFirst i) (totalSecond i) G a b) := by
    rcases i with ⟨v, i⟩ | ⟨t, i⟩
    · exact make_linear hp (by omega) v.prop.2 hr φ hφ i
    · exact make_nonlinear hp hodd hh (by have := t.prop; omega)
        (le_trans t.prop.2 hsm) hrp hr φ hφ i
  let f (i : TotalIndex p h m s) := (hf i).some
  let ρ : MonoidAlgebra ℚ G →ₐ[ℚ] TotalAlgebra p h m s := AlgHom.pi (fun i ↦ (f i).hom)
  have : ∀ i : TotalIndex p h m s, Nonempty (Fin (totalDimension i)) :=
    fun i ↦ ⟨⟨0, total_dimension_pos hp i⟩⟩
  have hsurj : Function.Surjective ρ := pi_surjective_of_simple
    (fun i ↦ (f i).hom.toRingHom) (fun i ↦ (f i).surjective)
    (total_separates hp a b f)
  let : Fintype G := Fintype.ofEquiv
    (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ m)))
    SemidirectProduct.equivProd.symm
  apply algEquiv_of_surjective_of_finrank_eq ρ hsurj
  rw [finrank_groupAlgebra, total_finrank p h m s hp hh hsm]
  rw [Fintype.card_eq_nat_card, SemidirectProduct.card]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod, ← pow_add, hn]

end MetacyclicDecomposition

namespace MetacyclicReindex

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation MetacyclicAssembly MetacyclicCounting MetacyclicDecomposition

private def piSigma {F : Type*} [CommSemiring F] {ι : Type*} {J : ι → Type*}
    (A : (i : ι) → J i → Type*) [∀ i j, Semiring (A i j)] [∀ i j, Algebra F (A i j)] :
    ((ij : Sigma J) → A ij.1 ij.2) ≃ₐ[F] ((i : ι) → (j : J i) → A i j) where
  toFun f i j := f ⟨i, j⟩
  invFun f ij := f ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def functionCongr {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {ι κ : Type*} (e : ι ≃ κ) : (ι → A) ≃ₐ[F] (κ → A) where
  toFun f k := f (e.symm k)
  invFun f i := f (e i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def piReindex {F : Type*} [CommSemiring F] {ι κ : Type*}
    {A : ι → Type*} {B : κ → Type*}
    [∀ i, Semiring (A i)] [∀ j, Semiring (B j)]
    [∀ i, Algebra F (A i)] [∀ j, Algebra F (B j)]
    (e : ι ≃ κ) (f : ∀ i, A i ≃ₐ[F] B (e i)) :
    ((i : ι) → A i) ≃ₐ[F] ((j : κ) → B j) :=
  (AlgEquiv.piCongrRight f).trans (AlgEquiv.piCongrLeft F B e)

private def piRangeSplit {F : Type*} [CommSemiring F] (A : ℕ → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)]
    (l k u : ℕ) (hlk : l ≤ k + 1) (hku : k ≤ u) :
    ((i : Range l u) → A i.val) ≃ₐ[F]
      ((i : Range l k) → A i.val) × ((i : Range (k + 1) u) → A i.val) where
  toFun f := (fun i ↦ f ⟨i.val, i.prop.1, le_trans i.prop.2 hku⟩,
    fun i ↦ f ⟨i.val, le_trans hlk i.prop.1, i.prop.2⟩)
  invFun f i := if hi : i.val ≤ k then f.1 ⟨i.val, i.prop.1, hi⟩
    else f.2 ⟨i.val, by omega, i.prop.2⟩
  left_inv f := by funext i; dsimp; split <;> rfl
  right_inv f := by
    apply Prod.ext
    · funext i; simp only [i.prop.2, dite_true]
    · funext i; simp only [show ¬i.val ≤ k by have := i.prop; omega, dite_false]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma pi_empty_equiv {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {ι : Type*} [IsEmpty ι] {B : ι → Type*} [∀ i, Semiring (B i)] [∀ i, Algebra F (B i)] :
    Nonempty ((A × ((i : ι) → B i)) ≃ₐ[F] A) := by
  refine ⟨{ toFun := Prod.fst
            invFun := fun a ↦ (a, fun i ↦ isEmptyElim i)
            left_inv := ?_
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }⟩
  intro a
  apply Prod.ext
  · rfl
  · funext i; exact isEmptyElim i

section

private abbrev Fib {ι κ : Type*} (f : ι → κ) (k : κ) := {i // f i = k}

local instance finiteFib {ι κ : Type*} [Fintype ι] (f : ι → κ) (k : κ) :
    Fintype (Fib f k) := by classical exact Fintype.ofFinite _

private lemma fiberCard_sum {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → τ) (g : κ → τ) (t : τ) :
    Fintype.card (Fib (Sum.elim f g) t) = Fintype.card (Fib f t) + Fintype.card (Fib g t) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun x ↦ Sum.elim f g x = t))]
  exact Fintype.card_sum

private lemma fiberCard_sigma {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
    {τ : Type*} (f : (i : ι) → J i → τ) (t : τ) :
    Fintype.card (Fib (fun ij : Sigma J ↦ f ij.1 ij.2) t) =
      ∑ i, Fintype.card (Fib (f i) t) := by
  classical
  let e : Fib (fun ij : Sigma J ↦ f ij.1 ij.2) t ≃ Σ i, Fib (f i) t :=
    { toFun := fun x ↦ ⟨x.val.1, x.val.2, x.prop⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.val⟩, x.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

private lemma fiberCard_const {ι τ : Type*} [Fintype ι] [DecidableEq τ] (a t : τ) :
    Fintype.card (Fib (fun _ : ι ↦ a) t) = if a = t then Fintype.card ι else 0 := by
  classical
  by_cases h : a = t
  · simp [Fib, h]
  · have : IsEmpty (Fib (fun _ : ι ↦ a) t) := ⟨fun i ↦ h i.prop⟩
    simp [h]

private lemma range_fiber_sum {A : Type*} [AddCommMonoid A] (l u k : ℕ) (f : ℕ → A) :
    (∑ i : Range l u, if i.val = k then f i.val else 0) =
      if l ≤ k ∧ k ≤ u then f k else 0 := by
  classical
  by_cases hk : l ≤ k ∧ k ≤ u
  · let i : Range l u := ⟨k, hk⟩
    rw [ite_eq_left hk, Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hji
      have hj : j.val ≠ k := fun h ↦ hji (Subtype.ext h)
      simp [hj]
    · simp
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ k := by intro he; exact hk (he ▸ i.prop)
    simp [hi]

private lemma fiberCard_level (p H M L : ℕ) [NeZero p] (_hp : p.Prime) :
    Fintype.card (Fib (level (p := p) (H := H) (M := M)) L) =
      (if H = L then p ^ min H M else 0) +
      (if H + 1 ≤ L ∧ L ≤ M then (p ^ H).totient else 0) := by
  classical
  have he : level (p := p) (H := H) (M := M) =
      Sum.elim (fun _ : Fin (p ^ min H M) ↦ H)
        (fun i : Σ L : Range (H + 1) M, (ZMod (p ^ H))ˣ ↦ i.1.val) := by
    funext i; cases i <;> rfl
  rw [he]
  rw [fiberCard_sum, fiberCard_const,
    fiberCard_sigma (fun (i : Range (H + 1) M) (_ : (ZMod (p ^ H))ˣ) ↦ i.val) L]
  simp_rw [fiberCard_const]
  rw [Fintype.card_fin, ZMod.card_units_eq_totient,
    range_fiber_sum (H + 1) M L (fun _ ↦ (p ^ H).totient)]

private abbrev LinearIndex (p h m : ℕ) := Σ v : Range 0 h, Index p v.val m

private def linearLevel {p h m : ℕ} (i : LinearIndex p h m) : ℕ := level i.2

private lemma linear_level_bound {p h m : ℕ} (i : LinearIndex p h m) :
    linearLevel i ≤ max h m := by
  rcases i with ⟨v, j | ⟨L, a⟩⟩
  · exact le_trans v.prop.2 (le_max_left h m)
  · exact le_trans L.prop.2 (le_max_right h m)

private lemma sum_totient_below (p h L : ℕ) (hp : p.Prime) :
    (∑ v : Range 0 h, if v.val + 1 ≤ L then (p ^ v.val).totient else 0) =
      if L = 0 then 0 else p ^ min h (L - 1) := by
  classical
  by_cases hL : L = 0
  · subst L
    simp
  · rw [ite_eq_right hL]
    let f (v : ℕ) := (p ^ v).totient
    have he : (∑ v : Range 0 h, if v.val + 1 ≤ L then f v.val else 0) =
        ∑ v : Range 0 (min h (L - 1)), f v.val := by
      apply Finset.sum_bij_ne_zero (fun v _ hv ↦
        ⟨v.val, Nat.zero_le _, le_min v.prop.2 (by
          by_contra he
          have : ¬v.val + 1 ≤ L := by omega
          exact hv (ite_eq_right this))⟩)
      · intro v _ hv; exact Finset.mem_univ _
      · intro v _ hv w _ hw he
        exact Subtype.ext (congrArg (fun x : Range 0 (min h (L - 1)) ↦ x.val) he)
      · intro v _ hv
        refine ⟨⟨v.val, Nat.zero_le _, le_trans v.prop.2 (min_le_left _ _)⟩,
          Finset.mem_univ _, ?_, rfl⟩
        simpa only [ite_eq_left (show v.val + 1 ≤ L by have := v.prop; omega)] using hv
      · intro v _ hv
        have : v.val + 1 ≤ L := by
          by_contra he
          exact hv (ite_eq_right he)
        rw [ite_eq_left this]
    rw [he, sum_rangeIndex f 0 (min h (L - 1))]
    simpa [f] using sum_totient_prime_pow p hp (min h (L - 1))

private def linearMultiplicity (p h m L : ℕ) : ℕ :=
  (if L ≤ h then p ^ min L m else 0) +
    (if L ≤ m then if L = 0 then 0 else p ^ min h (L - 1) else 0)

private lemma fiberCard_linearLevel (p h m L : ℕ) [NeZero p] (hp : p.Prime) :
    Fintype.card (Fib (linearLevel (p := p) (h := h) (m := m)) L) =
      linearMultiplicity p h m L := by
  classical
  unfold linearLevel
  rw [fiberCard_sigma (fun (v : Range 0 h) (i : Index p v.val m) ↦ level i) L]
  simp_rw [fiberCard_level p _ m L hp]
  rw [Finset.sum_add_distrib, range_fiber_sum 0 h L (fun v ↦ p ^ min v m)]
  simp only [Nat.zero_le, true_and]
  by_cases hLm : L ≤ m
  · simp only [hLm, and_true]
    rw [sum_totient_below p h L hp]
    simp [linearMultiplicity, hLm]
  · simp [linearMultiplicity, hLm]

private lemma linearMultiplicity_zero (p h m : ℕ) : linearMultiplicity p h m 0 = 1 := by
  simp [linearMultiplicity]

private lemma linearMultiplicity_low {p h m L : ℕ} (hL : 1 ≤ L) (hb : L ≤ min h m) :
    linearMultiplicity p h m L = p ^ L + p ^ (L - 1) := by
  have hLh := (le_min_iff.mp hb).1
  have hLm := (le_min_iff.mp hb).2
  simp [linearMultiplicity, hLh, hLm, show L ≠ 0 by omega,
    min_eq_right (show L - 1 ≤ h by omega)]

private lemma linearMultiplicity_high {p h m L : ℕ} (hlo : min h m < L) (hhi : L ≤ max h m) :
    linearMultiplicity p h m L = p ^ min h m := by
  rcases le_total h m with hhm | hmh
  · have hLh : ¬L ≤ h := by simpa [min_eq_left hhm] using not_le.mpr hlo
    have hLm : L ≤ m := by simpa [max_eq_right hhm] using hhi
    simp [linearMultiplicity, hLh, hLm, show L ≠ 0 by omega,
      min_eq_left (show h ≤ L - 1 by omega), min_eq_left hhm]
  · have hLm : ¬L ≤ m := by simpa [min_eq_right hmh] using not_le.mpr hlo
    have hLh : L ≤ h := by simpa [max_eq_left hmh] using hhi
    simp [linearMultiplicity, hLh, hLm, min_eq_right (by omega : m ≤ L), min_eq_right hmh]

private def fiberReindex {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (c : κ → ℕ) (hc : ∀ k, Fintype.card (Fib f k) = c k) :
    ι ≃ Σ k, Fin (c k) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun k ↦ Fintype.equivFinOfCardEq (hc k)))

private def piFibers {F : Type*} [CommSemiring F] {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (c : κ → ℕ) (hc : ∀ k, Fintype.card (Fib f k) = c k)
    (A : κ → Type*) [∀ k, Semiring (A k)] [∀ k, Algebra F (A k)] :
    ((i : ι) → A (f i)) ≃ₐ[F] ((k : κ) → Fin (c k) → A k) :=
  (piReindex (fiberReindex f c hc) (fun _ ↦ AlgEquiv.refl)).trans
    (piSigma (fun k (_ : Fin (c k)) ↦ A k))

private def matrixOne (F : Type*) [Field F] [Algebra ℚ F] :
    Matrix (Fin 1) (Fin 1) F ≃ₐ[ℚ] F where
  toFun x := x 0 0
  invFun x := fun _ _ ↦ x
  left_inv x := by
    funext i j
    exact congrArg₂ x (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by simp [Matrix.mul_apply]
  commutes' x := by simp [Matrix.algebraMap_eq_diagonal]

private def rationalCyclotomic : CyclotomicField 1 ℚ ≃ₐ[ℚ] ℚ := by
  letI : IsCyclotomicExtension {1} ℚ ℚ :=
    IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x ↦ ⟨x, rfl⟩)
  exact IsCyclotomicExtension.algEquiv {1} ℚ (CyclotomicField 1 ℚ) ℚ

private def singletonRangeAlgEquiv {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A] :
    (Range 0 0 → A) ≃ₐ[F] A where
  toFun f := f ⟨0, Nat.zero_le _, le_refl _⟩
  invFun x := fun _ ↦ x
  left_inv f := by
    funext i
    apply congrArg f
    apply Subtype.ext
    change 0 = i.val
    have := i.prop
    omega
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def finOneAlgEquiv {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A] :
    (Fin 1 → A) ≃ₐ[F] A where
  toFun f := f 0
  invFun x := fun _ ↦ x
  left_inv f := by funext i; exact congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private abbrev LinearAlgebra (p h m : ℕ) :=
  (i : LinearIndex p h m) → Matrix (Fin 1) (Fin 1) (CyclotomicField (p ^ linearLevel i) ℚ)

private abbrev LinearFormula (p h m : ℕ) :=
  ℚ × ((i : Set.Icc 1 (min h m)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (min h m + 1) (max h m)) → Fin (p ^ min h m) → CyclotomicField (p ^ i.1) ℚ)

private lemma linear_formula (p h m : ℕ) (hp : p.Prime) :
    Nonempty (LinearAlgebra p h m ≃ₐ[ℚ] LinearFormula p h m) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let f : LinearIndex p h m → Range 0 (max h m) :=
    fun i ↦ ⟨linearLevel i, Nat.zero_le _, linear_level_bound i⟩
  have hf (L : Range 0 (max h m)) :
      Fintype.card (Fib f L) = linearMultiplicity p h m L.val := by
    let e : Fib f L ≃ Fib (linearLevel (p := p) (h := h) (m := m)) L.val :=
      { toFun := fun i ↦ ⟨i.val, congrArg Subtype.val i.prop⟩
        invFun := fun i ↦ ⟨i.val, Subtype.ext i.prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, fiberCard_linearLevel p h m L.val hp]
  let e0 : LinearAlgebra p h m ≃ₐ[ℚ]
      ((L : Range 0 (max h m)) → Fin (linearMultiplicity p h m L.val) →
        CyclotomicField (p ^ L.val) ℚ) :=
    (AlgEquiv.piCongrRight (fun i ↦ matrixOne _)).trans
      (piFibers f (fun L ↦ linearMultiplicity p h m L.val) hf
        (fun L ↦ CyclotomicField (p ^ L.val) ℚ))
  let A (L : ℕ) := Fin (linearMultiplicity p h m L) → CyclotomicField (p ^ L) ℚ
  let e1 := piRangeSplit (F := ℚ) A 0 0 (max h m) (by omega) (Nat.zero_le _)
  let e2 := piRangeSplit (F := ℚ) A 1 (min h m) (max h m) (by omega) (min_le_max)
  have eunit : Nonempty (((L : Range 0 0) → A L.val) ≃ₐ[ℚ] ℚ) := by
    have e : ((L : Range 0 0) → A L.val) ≃ₐ[ℚ] (Range 0 0 → A 0) :=
      AlgEquiv.piCongrRight (fun L ↦ AlgEquiv.cast (A := A) (by have := L.prop; omega))
    refine ⟨e.trans (singletonRangeAlgEquiv.trans ?_)⟩
    change (Fin (linearMultiplicity p h m 0) → CyclotomicField (p ^ 0) ℚ) ≃ₐ[ℚ] ℚ
    rw [linearMultiplicity_zero, pow_zero]
    exact finOneAlgEquiv.trans rationalCyclotomic
  have elo : Nonempty (((L : Range 1 (min h m)) → A L.val) ≃ₐ[ℚ]
      ((i : Set.Icc 1 (min h m)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ)) := by
    refine ⟨AlgEquiv.piCongrRight fun L ↦ ?_⟩
    exact functionCongr (finCongr (linearMultiplicity_low L.prop.1 L.prop.2))
  have ehi : Nonempty (((L : Range (min h m + 1) (max h m)) → A L.val) ≃ₐ[ℚ]
      ((i : Set.Icc (min h m + 1) (max h m)) → Fin (p ^ min h m) → CyclotomicField (p ^ i.1) ℚ)) := by
    refine ⟨AlgEquiv.piCongrRight fun L ↦ ?_⟩
    exact functionCongr (finCongr (linearMultiplicity_high (by have := L.prop; omega) L.prop.2))
  exact ⟨e0.trans (e1.trans
    (AlgEquiv.prodCongr eunit.some (e2.trans (AlgEquiv.prodCongr elo.some ehi.some))))⟩

end

private def shell_split (p H M d : ℕ) : ShellAlgebra p H M d ≃ₐ[ℚ]
    (Fin (p ^ min H M) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ)) ×
    ((L : Range (H + 1) M) → (ZMod (p ^ H))ˣ →
      Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L.val) ℚ)) where
  toFun f := (fun i ↦ f (.inl i), fun L i ↦ f (.inr ⟨L, i⟩))
  invFun f := fun x ↦ match x with
    | .inl i => f.1 i
    | .inr i => f.2 i.1 i.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private lemma shell_short (p H M d : ℕ) (hMH : M ≤ H) :
    Nonempty (ShellAlgebra p H M d ≃ₐ[ℚ]
      (Fin (p ^ M) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ))) := by
  classical
  have : IsEmpty (Range (H + 1) M) := ⟨fun L ↦ by have := L.prop; omega⟩
  have e := pi_empty_equiv (F := ℚ)
    (A := Fin (p ^ min H M) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ))
    (B := fun L : Range (H + 1) M ↦ (ZMod (p ^ H))ˣ →
      Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L.val) ℚ))
  refine ⟨(shell_split p H M d).trans (e.some.trans ?_)⟩
  exact functionCongr (finCongr (congrArg (p ^ ·) (min_eq_right hMH)))

private lemma shell_long (p H M d : ℕ) (hp : p.Prime) (hH : 1 ≤ H) (hHM : H ≤ M) :
    Nonempty (ShellAlgebra p H M d ≃ₐ[ℚ]
      (Fin (p ^ H) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ)) ×
      ((L : Range (H + 1) M) → Fin (p ^ H - p ^ (H - 1)) →
        Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L.val) ℚ))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod (p ^ H))ˣ = p ^ H - p ^ (H - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hH]
    have he : p ^ H = p ^ (H - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hH]
    rw [he, Nat.mul_sub_left_distrib, mul_one]
  refine ⟨(shell_split p H M d).trans (AlgEquiv.prodCongr ?_ ?_)⟩
  · exact functionCongr (finCongr (congrArg (p ^ ·) (min_eq_left hHM)))
  · exact AlgEquiv.piCongrRight fun L ↦ functionCongr (Fintype.equivFinOfCardEq hcard)

private def piProd {F : Type*} [CommSemiring F] {ι : Type*} (A B : ι → Type u)
    [∀ i, Semiring (A i)] [∀ i, Semiring (B i)]
    [∀ i, Algebra F (A i)] [∀ i, Algebra F (B i)] :
    ((i : ι) → A i × B i) ≃ₐ[F] ((i : ι) → A i) × ((i : ι) → B i) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun f i := (f.1 i, f.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def prodAssoc {F A B C : Type*} [CommSemiring F] [Semiring A] [Semiring B] [Semiring C]
    [Algebra F A] [Algebra F B] [Algebra F C] : ((A × B) × C) ≃ₐ[F] A × (B × C) where
  toFun x := (x.1.1, x.1.2, x.2)
  invFun x := ((x.1, x.2.1), x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def total_split (p h m s : ℕ) : TotalAlgebra p h m s ≃ₐ[ℚ]
    LinearAlgebra p h m × ((t : Range 1 s) → ShellAlgebra p h (m - t.val) (p ^ t.val)) where
  toFun f := (fun i ↦ f (.inl i), fun t i ↦ f (.inr ⟨t, i⟩))
  invFun f := fun x ↦ match x with
    | .inl i => f.1 i
    | .inr i => f.2 i.1 i.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private lemma nonlinear_short (p h m l u : ℕ) (hb : ∀ t : Range l u, m - t.val ≤ h) :
    Nonempty (((t : Range l u) → ShellAlgebra p h (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      ((t : Set.Icc l u) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ h) ℚ))) := by
  exact ⟨AlgEquiv.piCongrRight fun t ↦ (shell_short p h (m - t.val) (p ^ t.val) (hb t)).some⟩

private lemma nonlinear_long (p h m l u : ℕ) (hp : p.Prime) (hh : 1 ≤ h)
    (hb : ∀ t : Range l u, h ≤ m - t.val) :
    Nonempty (((t : Range l u) → ShellAlgebra p h (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      ((t : Set.Icc l u) → Fin (p ^ h) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ h) ℚ)) ×
      ((t : Set.Icc l u) → (i : Set.Icc (h + 1) (m - t.1)) →
        Fin (p ^ h - p ^ (h - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ))) := by
  refine ⟨(AlgEquiv.piCongrRight (fun t ↦
    (shell_long p h (m - t.val) (p ^ t.val) hp hh (hb t)).some)).trans ?_⟩
  exact piProd _ _

private def appendTriple {F A B C D : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Semiring C] [Semiring D] [Algebra F A] [Algebra F B] [Algebra F C] [Algebra F D] :
    ((A × B × C) × D) ≃ₐ[F] A × B × C × D :=
  prodAssoc.trans (AlgEquiv.prodCongr AlgEquiv.refl prodAssoc)

private def linearOrderEquiv (p h m l u : ℕ) (hl : min h m = l) (hu : max h m = u) :
    LinearFormula p h m ≃ₐ[ℚ]
      (ℚ × ((i : Set.Icc 1 l) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
        ((i : Set.Icc (l + 1) u) → Fin (p ^ l) → CyclotomicField (p ^ i.1) ℚ)) :=
  AlgEquiv.cast (R := ℚ) (i := (min h m, max h m)) (j := (l, u)) (A := fun q : ℕ × ℕ ↦
    ℚ × ((i : Set.Icc 1 q.1) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
      ((i : Set.Icc (q.1 + 1) q.2) → Fin (p ^ q.1) → CyclotomicField (p ^ i.1) ℚ)) (Prod.ext hl hu)

private lemma formulaA_equiv (p n m s : ℕ) (hp : p.Prime) (hcase : m ≤ n - s) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionA p n m s) := by
  classical
  have hl : Nonempty (LinearAlgebra p (n - s) m ≃ₐ[ℚ]
      (ℚ × ((i : Set.Icc 1 m) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
        ((i : Set.Icc (m + 1) (n - s)) → Fin (p ^ m) → CyclotomicField (p ^ i.1) ℚ))) := by
    exact ⟨(linear_formula p (n - s) m hp).some.trans
      (linearOrderEquiv p (n - s) m m (n - s) (min_eq_right hcase) (max_eq_left hcase))⟩
  have hn := nonlinear_short p (n - s) m 1 s
    (fun t ↦ le_trans (Nat.sub_le m t.val) hcase)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn.some).trans appendTriple)⟩

private lemma formulaB_equiv (p n m s k : ℕ) (hp : p.Prime) (hh : 1 ≤ n - s)
    (hk : 1 ≤ k) (hm : m = n - s + k) (hks : k ≤ s) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionB p n m s k) := by
  classical
  have hcase : n - s ≤ m := by omega
  have hl : Nonempty (LinearAlgebra p (n - s) m ≃ₐ[ℚ]
      (ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
        ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ))) := by
    exact ⟨(linear_formula p (n - s) m hp).some.trans
      (linearOrderEquiv p (n - s) m (n - s) m (min_eq_left hcase) (max_eq_right hcase))⟩
  have hlow := nonlinear_long p (n - s) m 1 (k - 1) hp hh (by
    intro t
    have := t.prop
    omega)
  have hhigh := nonlinear_short p (n - s) m k s (by
    intro t
    have := t.prop
    omega)
  have hs : Nonempty (((t : Range 1 s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      (((t : Range 1 (k - 1)) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)) ×
        ((t : Range k s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)))) := by
    have e := piRangeSplit (F := ℚ) (fun t ↦ ShellAlgebra p (n - s) (m - t) (p ^ t))
      1 (k - 1) s (by omega) (by omega)
    refine ⟨e.trans (AlgEquiv.prodCongr AlgEquiv.refl ?_)⟩
    exact AlgEquiv.cast (A := fun l : ℕ ↦
      ((t : Range l s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)))
      (Nat.sub_add_cancel hk)
  have hn := hs.some.trans ((AlgEquiv.prodCongr hlow.some hhigh.some).trans prodAssoc)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn).trans appendTriple)⟩

private lemma formulaC_equiv (p n m s k : ℕ) (hp : p.Prime) (hh : 1 ≤ n - s)
    (_hk : 1 ≤ k) (hm : m = n - s + k) (hks : s < k) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionC p n m s) := by
  classical
  have hcase : n - s ≤ m := by omega
  have hl : Nonempty (LinearAlgebra p (n - s) m ≃ₐ[ℚ]
      (ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
        ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ))) := by
    exact ⟨(linear_formula p (n - s) m hp).some.trans
      (linearOrderEquiv p (n - s) m (n - s) m (min_eq_left hcase) (max_eq_right hcase))⟩
  have hn := nonlinear_long p (n - s) m 1 s hp hh (by
    intro t
    have := t.prop
    omega)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn.some).trans appendTriple)⟩

end MetacyclicReindex

end

end

/-- The explicit Wedderburn decomposition of the rational group algebra of a split metacyclic
group `G` presented as `ZMod (p ^ n) ⋊ ZMod (p ^ m)` via `eG`, with the cyclic groups
written multiplicatively. Here `p` is an odd prime, `2 ≤ n`, `s ≤ n - 1` and `s ≤ m`.
The action of the second cyclic generator sends the first generator to `r` modulo `p ^ n`,
and this residue has multiplicative order `p ^ s`.

The three products apply when `m ≤ n - s`, when `m = (n - s) + k` with `1 ≤ k ≤ s`,
and when `m = (n - s) + k` with `1 ≤ k` and `s < k`, respectively. A function type
indexed by `Fin c` denotes `c` copies of the indicated algebra. The hypotheses allow
`s = 0`, so they include the trivial action. -/
public theorem exists_algEquiv_splitMetacyclic
    (p n m s : ℕ) (r : ℤ) (hp : p.Prime) (hpodd : Odd p)
    (hn : 2 ≤ n) (hsn : s ≤ n - 1) (hsm : s ≤ m)
    (horder : orderOf (r : ZMod (p ^ n)) = p ^ s)
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (G : Type*) [Group G]
    (eG : G ≃* SemidirectProduct (Multiplicative (ZMod (p ^ n)))
      (Multiplicative (ZMod (p ^ m))) φ) :
    (m ≤ n - s →
      Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
        (ℚ ×
          ((i : Set.Icc 1 m) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
          ((i : Set.Icc (m + 1) (n - s)) → Fin (p ^ m) → CyclotomicField (p ^ i.1) ℚ) ×
          ((t : Set.Icc 1 s) → Fin (p ^ (m - t.1)) →
            Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))))) ∧
    (∀ k : ℕ, 1 ≤ k → m = (n - s) + k →
      (k ≤ s →
        Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
          (ℚ ×
            ((i : Set.Icc 1 (n - s)) →
              Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((i : Set.Icc (n - s + 1) m) →
              Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((t : Set.Icc 1 (k - 1)) → Fin (p ^ (n - s)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
            ((t : Set.Icc 1 (k - 1)) → (i : Set.Icc (n - s + 1) (m - t.1)) →
              Fin (p ^ (n - s) - p ^ (n - s - 1)) →
                Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)) ×
            ((t : Set.Icc k s) → Fin (p ^ (m - t.1)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))))) ∧
      (s < k →
        Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
          (ℚ ×
            ((i : Set.Icc 1 (n - s)) →
              Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((i : Set.Icc (n - s + 1) m) →
              Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((t : Set.Icc 1 s) → Fin (p ^ (n - s)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
            ((t : Set.Icc 1 s) → (i : Set.Icc (n - s + 1) (m - t.1)) →
              Fin (p ^ (n - s) - p ^ (n - s - 1)) →
                Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)))))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hsn' : s < n := by omega
  have hh : 1 ≤ n - s := by omega
  let r₀ := (r : ZMod (p ^ n)).val
  have hr : ∀ v ≤ n, orderOf (r₀ : ZMod (p ^ v)) = p ^ (v - (n - s)) :=
    MetacyclicArithmetic.residueOrder p n s r hp hpodd hsn' horder
  have hrp : Nat.Coprime r₀ p :=
    MetacyclicArithmetic.natural_coprime_of_order r₀ hp (by omega) hh hr
  have hφ' : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r₀ : ZMod (p ^ n)) := by
    simpa only [r₀, ZMod.natCast_zmod_val] using hφ
  obtain ⟨e⟩ := MetacyclicDecomposition.total_decomposition hp hpodd hh
    (Nat.sub_add_cancel (Nat.le_of_lt hsn')).symm hsm hrp hr φ hφ'
  let E : MonoidAlgebra ℚ G ≃ₐ[ℚ] MetacyclicDecomposition.TotalAlgebra p (n - s) m s :=
    (MonoidAlgebra.domCongr ℚ ℚ eG).trans e
  constructor
  · intro hcase
    exact ⟨E.trans (MetacyclicReindex.formulaA_equiv p n m s hp hcase).some⟩
  · intro k hk hmk
    constructor
    · intro hks
      exact ⟨E.trans (MetacyclicReindex.formulaB_equiv p n m s k hp hh hk hmk hks).some⟩
    · intro hsk
      exact ⟨E.trans (MetacyclicReindex.formulaC_equiv p n m s k hp hh hk hmk hsk).some⟩

end MonoidAlgebra

end
