/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Finite augmented supercommutative algebra coefficients

Balduzzi–Carmeli–Fioresi, *A comparison of the functors of points of
supermanifolds*, J. Algebra Appl. 12 (2013), 1250152, Definition 3.1
(arXiv:0902.1824), define real/complex super Weil algebras as finite-dimensional
unital supercommutative graded algebras with a graded nilpotent ideal of
codimension one. Their Example 3.5 is a Grassmann algebra.

Over a field of characteristic different from two, the parity-involution and
parity-invariant augmentation data here give those graded coefficient conditions:
the parity eigenspaces split, and the augmentation kernel is graded and nilpotent.
We record a chosen uniform bound `order+1`, not the least height of the source.
This is the same algebraic setting over arbitrary such fields, not a smooth or
holomorphic model assumption.

In characteristic two the fixed and negated parity equations coincide. The
structure remains meaningful as finite augmented parity-coefficient data, but
it does not supply an independent grading and does not claim the classical
Definition 3.1 in that characteristic. The arbitrary native-grading APIs handle
genuine graded algebras in characteristic two separately.

The kernel and filtration use native `LinearMap.ker`, `RingHom.ker` and ideal
powers. Ordered-product and reduced-target lemmas are independent of finiteness,
parity and the field hypothesis over general commutative scalars.
-/

@[expose] public section

universe u v w

namespace Submodule

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]

/-- For a submodule of an associative unital algebra over a commutative semiring,
its `n`th power is zero exactly when every ordered product of `n` elements of
that submodule is zero. Degree zero is the scalar-image submodule, not `⊤`. -/
theorem pow_eq_bot_iff_ordered_products (P : Submodule R A) (n : ℕ) :
    P ^ n = ⊥ ↔ ∀ x : Fin n → A, (∀ i, x i ∈ P) → (List.ofFn x).prod = 0 := by
  constructor
  · intro h x hx
    have hm : (List.ofFn x).prod ∈ P ^ n :=
      Submodule.pow_subset_pow P (Set.mem_pow.mpr ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩)
    simpa only [h, Submodule.mem_bot] using hm
  · intro h
    apply le_antisymm
    · intro x hx
      rw [Submodule.pow_eq_span_pow_set] at hx
      refine Submodule.span_induction (p := fun x _ ↦ x = 0) ?_ rfl ?_ ?_ hx
      · intro x hx
        obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
        exact h (fun i ↦ (f i).1) (fun i ↦ (f i).2)
      · intro x y _ _ hx hy
        rw [hx, hy, add_zero]
      · intro r x _ hx
        rw [hx, smul_zero]
    · exact bot_le

end Submodule

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
variable (ε : A →ₐ[R] R)

/-- The augmentation-ideal filtration of an associative `R`-algebra is the native
ideal power `(ker ε)^n` restricted to `R`-scalars. Its zeroth term is the whole
algebra, whereas positive terms are powers of the linear augmentation kernel. -/
def augmentationIdealFiltration (n : ℕ) : Submodule R A :=
  ((RingHom.ker ε.toRingHom) ^ n).restrictScalars R

/-- Degree zero of the augmentation-ideal filtration is the whole algebra. -/
@[simp]
theorem augmentationIdealFiltration_zero : ε.augmentationIdealFiltration 0 = ⊤ := by
  apply le_antisymm le_top
  intro x _
  change x ∈ (RingHom.ker ε.toRingHom) ^ 0
  rw [Submodule.pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- In a positive degree, the augmentation-ideal filtration equals the
corresponding noncommutative power of the linear augmentation kernel. -/
theorem augmentationIdealFiltration_eq_kernel_pow {n : ℕ} (hn : n ≠ 0) :
    ε.augmentationIdealFiltration n = LinearMap.ker ε.toLinearMap ^ n := by
  rw [augmentationIdealFiltration, Submodule.restrictScalars_pow hn]
  have hk : (RingHom.ker ε.toRingHom).restrictScalars R = LinearMap.ker ε.toLinearMap := by
    ext x
    simp
  rw [hk]

/-- Multiplication adds augmentation-ideal filtration degrees. The carrier
algebra need not be commutative and no nilpotence or finiteness is assumed. -/
theorem augmentationIdealFiltration_mul_le (m n : ℕ) :
    ε.augmentationIdealFiltration m * ε.augmentationIdealFiltration n ≤
      ε.augmentationIdealFiltration (m + n) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  change x * y ∈ (RingHom.ker ε.toRingHom) ^ (m + n)
  rw [Ideal.IsTwoSided.pow_add]
  exact Submodule.mul_mem_mul hx hy

/-- A uniform bound on ordered products in an augmentation kernel implies the
same nilpotence exponent for its native two-sided ideal. No field or parity is needed. -/
theorem augmentationIdeal_pow_eq_bot (n : ℕ)
    (h : ∀ x : Fin (n + 1) → A, (∀ i, ε (x i) = 0) → (List.ofFn x).prod = 0) :
    (RingHom.ker ε.toRingHom) ^ (n + 1) = ⊥ := by
  have hk : LinearMap.ker ε.toLinearMap ^ (n + 1) = ⊥ :=
    (Submodule.pow_eq_bot_iff_ordered_products _ _).mpr (fun x hx ↦
      h x (fun i ↦ LinearMap.mem_ker.mp (hx i)))
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ ε.augmentationIdealFiltration (n + 1) := hx
    rw [ε.augmentationIdealFiltration_eq_kernel_pow (Nat.succ_ne_zero n), hk] at hx'
    exact hx'
  · exact bot_le

/-- Over a commutative ring `R`, if the `(n+1)`st power of the two-sided ideal `ker ε` of an
`R`-algebra map `ε : A →ₐ[R] R` is zero, then every ordered product of `n + 1` elements of
`ker ε` is zero. This is the converse of `augmentationIdeal_pow_eq_bot`. -/
theorem list_ofFn_prod_eq_zero_of_pow_eq_bot {n : ℕ}
    (h : (RingHom.ker ε.toRingHom) ^ (n + 1) = ⊥) (x : Fin (n + 1) → A)
    (hx : ∀ i, ε (x i) = 0) : (List.ofFn x).prod = 0 := by
  have hk : LinearMap.ker ε.toLinearMap ^ (n + 1) = ⊥ := by
    rw [← ε.augmentationIdealFiltration_eq_kernel_pow (Nat.succ_ne_zero n),
      augmentationIdealFiltration, h, Submodule.restrictScalars_bot]
  exact (Submodule.pow_eq_bot_iff_ordered_products _ _).mp hk x
    (fun i ↦ LinearMap.mem_ker.mpr (hx i))

/-- If a native augmentation ideal has zero `m`th power, its filtration is zero
in every degree `n ≥ m`. This uses two-sided ideal powers in an associative
algebra, without parity, finiteness or a field hypothesis. -/
theorem augmentationIdealFiltration_eq_bot_of_pow {m n : ℕ}
    (h : (RingHom.ker ε.toRingHom) ^ m = ⊥) (hmn : m ≤ n) :
    ε.augmentationIdealFiltration n = ⊥ := by
  apply le_antisymm
  · intro x hx
    change x ∈ (RingHom.ker ε.toRingHom) ^ n at hx
    have hx' := Ideal.pow_le_pow_right hmn hx
    exact (Submodule.mem_bot R).mpr (by simpa only [h, Ideal.mem_bot] using hx')
  · exact bot_le

/-- If every element of the augmentation kernel is nilpotent, an algebra map
to any reduced associative `R`-algebra is the scalar augmentation
`x ↦ algebraMap R B (ε x)`. Finiteness, parity and target commutativity are unnecessary. -/
theorem eq_scalarAugmentation_of_nilpotent_ker
    (h : ∀ x : A, ε x = 0 → IsNilpotent x)
    {B : Type w} [Ring B] [Algebra R B] [IsReduced B] (f : A →ₐ[R] B) :
    f = (Algebra.ofId R B).comp ε := by
  ext x
  have hk : ε (x - algebraMap R A (ε x)) = 0 := by simp
  have hf : f (x - algebraMap R A (ε x)) = 0 := (h _ hk).map f |>.eq_zero
  have hx : f x - algebraMap R B (ε x) = 0 := by
    simpa only [map_sub, f.commutes] using hf
  exact sub_eq_zero.mp hx

end AlgHom

/-- Finite augmented parity-coefficient data on an associative unital `k`-algebra:
`SuperCommAlgebra` parity, a parity-invariant augmentation, finite dimension,
and a chosen uniform bound on ordered products of `order+1` kernel elements.
For `char k ≠ 2` this records the graded super Weil conditions of
Balduzzi–Carmeli–Fioresi, Definition 3.1, generalized from real/complex scalars.
In characteristic two it is only parity-coefficient data and supplies no
independent grading. No minimality of the chosen bound is asserted. -/
structure SuperWeilAlgebra (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] where
  /-- Parity and the primitive supercommutativity laws on the existing algebra. -/
  super : SuperCommAlgebra k A
  /-- The scalar-valued augmentation. -/
  augmentation : A →ₐ[k] k
  /-- Augmentation is invariant under parity. -/
  augmentation_parity : ∀ x, augmentation (super.parity x) = augmentation x
  /-- The existing carrier is a finite module over the field. -/
  moduleFinite : Module.Finite k A
  /-- A chosen uniform nilpotence order, not a least order. -/
  order : ℕ
  /-- Ordered products of exactly `order+1` augmentation-zero elements vanish. -/
  kernel_products : ∀ x : Fin (order + 1) → A,
    (∀ i, augmentation (x i) = 0) → (List.ofFn x).prod = 0

namespace SuperWeilAlgebra

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]

/-- An augmentation-zero element of a super-Weil algebra is zero at the exact
stored exponent `order+1`, by applying the ordered-product law to a constant family. -/
theorem pow_eq_zero (W : SuperWeilAlgebra k A) {x : A} (hx : W.augmentation x = 0) :
    x ^ (W.order + 1) = 0 := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    W.kernel_products (fun _ ↦ x) (fun _ ↦ hx)

/-- Every element of the augmentation kernel of a super-Weil algebra is nilpotent. -/
theorem nilpotent_ker (W : SuperWeilAlgebra k A) (x : A) (hx : W.augmentation x = 0) :
    IsNilpotent x := ⟨W.order + 1, W.pow_eq_zero hx⟩

/-- The augmentation-ideal filtration vanishes in every degree above the stored
order. The filtration is by native ideal powers, so degree zero is the whole carrier. -/
theorem filtration_eq_bot (W : SuperWeilAlgebra k A) {n : ℕ} (hn : W.order < n) :
    W.augmentation.augmentationIdealFiltration n = ⊥ :=
  W.augmentation.augmentationIdealFiltration_eq_bot_of_pow
    (W.augmentation.augmentationIdeal_pow_eq_bot W.order W.kernel_products)
    (Nat.succ_le_iff.mpr hn)

end SuperWeilAlgebra
