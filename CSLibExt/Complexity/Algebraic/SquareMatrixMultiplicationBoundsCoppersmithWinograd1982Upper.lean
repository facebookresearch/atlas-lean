/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.Bertrand

/-!
# Coppersmith–Winograd's 1982 bound on the square exponent

The proof gives the slightly stronger bound `2.49` using the small Coppersmith–Winograd tensor.
Balanced partitions of the tensor positions index square products. Hashing and a polynomial
weight select a large batch of independent products. Using the batch twice gives a rank bound
for a single square product. Coefficient extraction over the base field makes the construction
valid for finite fields as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent
open scoped BigOperators Topology

universe u v

private theorem rank_iff_indexed {R A B C : Type*} [Semiring R]
    {T : A → B → C → R} {r : ℕ} :
    HasTrilinearRankAtMost T r ↔
      ∃ f : Fin r → RankOneTrilinearTerm R A B C, ∀ a b c, T a b c = ∑ i, (f i).eval a b c := by
  classical
  constructor
  · rintro ⟨l, hl, ht⟩
    let f (i : Fin r) : RankOneTrilinearTerm R A B C :=
      if hi : i.val < l.length then l[i.val] else ⟨0, 0, 0⟩
    refine ⟨f, fun a b c => ?_⟩
    rw [ht, ← Fin.sum_univ_fun_getElem]
    calc
      _ = ∑ i ∈ Finset.univ.map (Fin.castLEEmb hl), (f i).eval a b c := by
        simp [f, Finset.sum_map]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have h : ¬ i.val < l.length := fun h => hi (Finset.mem_map.mpr
          ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [f, h, RankOneTrilinearTerm.eval]
  · rintro ⟨f, hf⟩
    refine ⟨List.ofFn f, by simp, fun a b c => ?_⟩
    rw [hf, List.map_ofFn, List.sum_ofFn]
    rfl

private theorem rank_pullback {R A B C D E G : Type*} [Semiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r)
    (f : D → A) (g : E → B) (k : G → C) :
    HasTrilinearRankAtMost (fun a b c => T (f a) (g b) (k c)) r := by
  obtain ⟨l, hl, he⟩ := h
  refine ⟨l.map (fun p => ⟨p.left ∘ f, p.middle ∘ g, p.right ∘ k⟩), by simpa using hl,
    fun a b c => ?_⟩
  rw [List.map_map]
  exact he (f a) (g b) (k c)

private theorem rank_product {R A B C D E G : Type*} [CommSemiring R]
    {S : A → B → C → R} {T : D → E → G → R} {r s : ℕ}
    (hS : HasTrilinearRankAtMost S r) (hT : HasTrilinearRankAtMost T s) :
    HasTrilinearRankAtMost
      (fun (a : A × D) (b : B × E) (c : C × G) => S a.1 b.1 c.1 * T a.2 b.2 c.2)
      (r * s) := by
  obtain ⟨f, hf⟩ := rank_iff_indexed.mp hS
  obtain ⟨g, hg⟩ := rank_iff_indexed.mp hT
  apply rank_iff_indexed.mpr
  let e : Fin (r * s) ≃ Fin r × Fin s := finProdFinEquiv.symm
  let term (p : Fin r × Fin s) : RankOneTrilinearTerm R (A × D) (B × E) (C × G) :=
    ⟨fun a => (f p.1).left a.1 * (g p.2).left a.2,
      fun b => (f p.1).middle b.1 * (g p.2).middle b.2,
      fun c => (f p.1).right c.1 * (g p.2).right c.2⟩
  refine ⟨term ∘ e, fun a b c => ?_⟩
  have he := Equiv.sum_comp e (fun p => (term p).eval a b c)
  change _ = ∑ i, (term (e i)).eval a b c
  rw [hf, hg, Finset.sum_mul, he, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, RankOneTrilinearTerm.eval, term]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def tensorPowerCoefficients {R A B C : Type*} [CommSemiring R]
    (T : A → B → C → R) (n : ℕ) (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) : R :=
  ∏ i, T (a i) (b i) (c i)

private theorem rank_power {R A B C : Type*} [CommSemiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r) (n : ℕ) :
    HasTrilinearRankAtMost (tensorPowerCoefficients T n) (r ^ n) := by
  induction n with
  | zero =>
    exact ⟨[⟨1, 1, 1⟩], by simp, fun a b c => by
      simp [tensorPowerCoefficients, RankOneTrilinearTerm.eval]⟩
  | succ n ih =>
    rw [pow_succ']
    have hpow : tensorPowerCoefficients T (n + 1) =
        fun a b c => T (a 0) (b 0) (c 0) * ∏ i : Fin n, T (a i.succ) (b i.succ) (c i.succ) := by
      funext a b c
      exact Fin.prod_univ_succ _
    rw [hpow]
    exact rank_pullback (rank_product h ih) (fun a : Fin (n + 1) → A => (a 0, fun i => a i.succ))
      (fun b : Fin (n + 1) → B => (b 0, fun i => b i.succ))
      (fun c : Fin (n + 1) → C => (c 0, fun i => c i.succ))

private theorem rank_coeff {F A B C : Type*} [Field F] {T : A → B → C → Polynomial F}
    {r : ℕ} (h : HasTrilinearRankAtMost T r) (d : ℕ) :
    HasTrilinearRankAtMost (fun a b c => (T a b c).coeff d) (r * ((d + 1) * (d + 1))) := by
  classical
  obtain ⟨f, hf⟩ := rank_iff_indexed.mp h
  let e : Fin (r * ((d + 1) * (d + 1))) ≃ Fin r × Fin (d + 1) × Fin (d + 1) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let g (p : Fin r × Fin (d + 1) × Fin (d + 1)) : RankOneTrilinearTerm F A B C :=
    ⟨fun x => if p.2.2.val ≤ p.2.1.val then ((f p.1).left x).coeff p.2.2 else 0,
      fun y => ((f p.1).middle y).coeff (p.2.1.val - p.2.2.val),
      fun z => ((f p.1).right z).coeff (d - p.2.1.val)⟩
  apply rank_iff_indexed.mpr
  refine ⟨g ∘ e, fun x y z => ?_⟩
  have he := Equiv.sum_comp e (fun p => (g p).eval x y z)
  change (T x y z).coeff d = ∑ i, (g (e i)).eval x y z
  rw [hf, he, Fintype.sum_prod_type]
  change Polynomial.lcoeff F d (∑ i, (f i).eval x y z) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g, RankOneTrilinearTerm.eval, Fintype.sum_prod_type, Polynomial.lcoeff_apply,
    Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  let p (b : ℕ) := ((f j).left x).coeff b * ((f j).middle y).coeff (a.val - b) *
    ((f j).right z).coeff (d - a.val)
  let p' (b : ℕ) := (if b ≤ a.val then ((f j).left x).coeff b else 0) *
    ((f j).middle y).coeff (a.val - b) * ((f j).right z).coeff (d - a.val)
  change (∑ b : Fin (a.val + 1), p b.val) = ∑ b : Fin (d + 1), p' b.val
  rw [Fin.sum_univ_eq_sum_range p, Fin.sum_univ_eq_sum_range p']
  calc
    _ = ∑ b ∈ Finset.range (a.val + 1), p' b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Finset.mem_range] at hb
      simp only [p, p', ite_eq_left (show b ≤ a.val by omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro b _ hb
      simp only [Finset.mem_range] at hb
      simp only [p', ite_eq_right (show ¬ b ≤ a.val by omega), zero_mul]

/-- A leading-coefficient identity supplies a polynomial-overhead rank bound on every power. -/
private theorem rank_power_of_leading {F A B C : Type*} [Field F]
    {P : A → B → C → Polynomial F} {T : A → B → C → F}
    {r d : ℕ} (hP : HasTrilinearRankAtMost P r)
    (h : ∀ a b c, ∃ Q, P a b c = Polynomial.X ^ d *
      (Polynomial.C (T a b c) + Polynomial.X * Q)) (n : ℕ) :
    HasTrilinearRankAtMost (tensorPowerCoefficients T n) (r ^ n * ((d * n + 1) * (d * n + 1))) := by
  classical
  convert rank_coeff (rank_power hP n) (d * n) using 1
  funext a b c
  choose Q hQ using h
  simp only [tensorPowerCoefficients, hQ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  change _ = Polynomial.constantCoeff _
  simp

section SmallTensor

variable {R : Type*} [CommRing R] {q : ℕ}

private def zeroCoordinate (a : Fin (q + 1)) : R := if a = 0 then 1 else 0

private def nonzeroCoordinate (a : Fin (q + 1)) : R := if a = 0 then 0 else 1

private def coordinate (i : Fin q) (a : Fin (q + 1)) : R := if i.succ = a then 1 else 0

private def matchingCoordinate (a b : Fin (q + 1)) : R :=
  if a = b ∧ a ≠ 0 then 1 else 0

private theorem sum_coordinate (a : Fin (q + 1)) :
    ∑ i, (coordinate i a : R) = nonzeroCoordinate a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [coordinate, nonzeroCoordinate]
  · simp [coordinate, nonzeroCoordinate]

private theorem sum_coordinate_mul (a b : Fin (q + 1)) :
    ∑ i, (coordinate i a : R) * coordinate i b = matchingCoordinate a b := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [coordinate, matchingCoordinate]
  · rw [Finset.sum_eq_single j]
    · simp [coordinate, matchingCoordinate]
    · intro i _ hi
      simp [coordinate, hi]
    · simp

private def smallTensor (a b c : Fin (q + 1)) : R :=
  zeroCoordinate a * matchingCoordinate b c +
    zeroCoordinate b * matchingCoordinate a c + zeroCoordinate c * matchingCoordinate a b

private def smallSupport (a b c : Fin (q + 1)) : Prop :=
  (a = 0 ∧ b ≠ 0 ∧ b = c) ∨ (b = 0 ∧ a ≠ 0 ∧ a = c) ∨ (c = 0 ∧ a ≠ 0 ∧ a = b)

private theorem smallTensor_eq (a b c : Fin (q + 1)) :
    letI := Classical.propDecidable
    (smallTensor a b c : R) = if smallSupport a b c then 1 else 0 := by
  classical
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp_all [smallTensor, smallSupport, zeroCoordinate, matchingCoordinate, and_comm, eq_comm]

end SmallTensor

section Degeneration

open Polynomial

variable {F : Type*} [Field F] {q : ℕ}

private noncomputable def smallTensorPolynomial (a b c : Fin (q + 1)) : Polynomial F :=
  (∑ i, X * (zeroCoordinate a + X * coordinate i a) *
    (zeroCoordinate b + X * coordinate i b) * (zeroCoordinate c + X * coordinate i c)) -
  (zeroCoordinate a + X ^ 2 * nonzeroCoordinate a) *
    (zeroCoordinate b + X ^ 2 * nonzeroCoordinate b) *
    (zeroCoordinate c + X ^ 2 * nonzeroCoordinate c) +
  (1 - (q : Polynomial F) * X) * zeroCoordinate a * zeroCoordinate b * zeroCoordinate c

private theorem rank_smallTensorPolynomial :
    HasTrilinearRankAtMost (smallTensorPolynomial (F := F) (q := q)) (q + 2) := by
  let terms : Fin q → RankOneTrilinearTerm (Polynomial F)
      (Fin (q + 1)) (Fin (q + 1)) (Fin (q + 1)) :=
    fun i => ⟨fun a => X * (zeroCoordinate a + X * coordinate i a),
      fun b => zeroCoordinate b + X * coordinate i b,
      fun c => zeroCoordinate c + X * coordinate i c⟩
  refine ⟨List.ofFn terms ++
    [⟨fun a => -(zeroCoordinate a + X ^ 2 * nonzeroCoordinate a),
        fun b => zeroCoordinate b + X ^ 2 * nonzeroCoordinate b,
        fun c => zeroCoordinate c + X ^ 2 * nonzeroCoordinate c⟩,
      ⟨fun a => (1 - (q : Polynomial F) * X) * zeroCoordinate a,
        zeroCoordinate, zeroCoordinate⟩], by simp, fun a b c => ?_⟩
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  simp only [smallTensorPolynomial, List.map_ofFn, List.sum_ofFn, Function.comp_def, terms,
    RankOneTrilinearTerm.eval, neg_mul, sub_eq_add_neg, add_assoc]

private theorem three_factor (a b c x y z t : Polynomial F) :
    (a + t * x) * (b + t * y) * (c + t * z) =
      a * b * c + t * (a * b * z + a * c * y + b * c * x) +
        t ^ 2 * (a * (y * z) + b * (x * z) + c * (x * y)) + t ^ 3 * (x * y * z) := by
  ring

private theorem smallTensorPolynomial_leading (a b c : Fin (q + 1)) :
    ∃ Q : Polynomial F, smallTensorPolynomial a b c =
      X ^ 3 * (C (smallTensor a b c) + X * Q) := by
  let a₀ : Polynomial F := zeroCoordinate a
  let b₀ : Polynomial F := zeroCoordinate b
  let c₀ : Polynomial F := zeroCoordinate c
  let a₁ : Polynomial F := nonzeroCoordinate a
  let b₁ : Polynomial F := nonzeroCoordinate b
  let c₁ : Polynomial F := nonzeroCoordinate c
  let L : Polynomial F := a₀ * b₀ * c₁ + a₀ * c₀ * b₁ + b₀ * c₀ * a₁
  let Q₂ : Polynomial F := a₀ * (b₁ * c₁) + b₀ * (a₁ * c₁) + c₀ * (a₁ * b₁)
  let Q₃ : Polynomial F := ∑ i, coordinate i a * coordinate i b * coordinate i c
  have hsmall :
      (smallTensor a b c : Polynomial F) = C (smallTensor a b c : F) := by
    simp only [smallTensor_eq]
    split <;> simp
  have h :
      (∑ i, (a₀ + X * coordinate i a) * (b₀ + X * coordinate i b) *
        (c₀ + X * coordinate i c)) =
      (q : Polynomial F) * (a₀ * b₀ * c₀) + X * L +
        X ^ 2 * C (smallTensor a b c : F) + X ^ 3 * Q₃ := by
    simp_rw [three_factor]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate, sum_coordinate_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L, Q₃]
    rw [← hsmall]
    dsimp [smallTensor, a₀, b₀, c₀, a₁, b₁, c₁]
    ring
  refine ⟨Q₃ - Q₂ - X ^ 2 * (a₁ * b₁ * c₁), ?_⟩
  unfold smallTensorPolynomial
  change (∑ i, X * (a₀ + X * coordinate i a) *
    (b₀ + X * coordinate i b) * (c₀ + X * coordinate i c)) -
    (a₀ + X ^ 2 * a₁) * (b₀ + X ^ 2 * b₁) * (c₀ + X ^ 2 * c₁) +
      (1 - (q : Polynomial F) * X) * a₀ * b₀ * c₀ = _
  simp_rw [mul_assoc X, ← Finset.mul_sum, h, three_factor a₀ b₀ c₀ a₁ b₁ c₁]
  change _ - (a₀ * b₀ * c₀ + X ^ 2 * L + (X ^ 2) ^ 2 * Q₂ +
    (X ^ 2) ^ 3 * (a₁ * b₁ * c₁)) + _ = _
  ring

end Degeneration

section Partitions

private abbrev Position (m : ℕ) := Fin (3 * m)

private abbrev Block (m : ℕ) := Finset (Position m)

private abbrev BalancedBlock (m : ℕ) := {x : Block m // x.card = m}

/-- The three zero sets in a supported coefficient of the tensor power. -/
private structure BalancedPartition (m : ℕ) where
  left : BalancedBlock m
  middle : BalancedBlock m
  right : BalancedBlock m
  disjoint : Disjoint left.val middle.val
  right_eq : right.val = (left.val ∪ middle.val)ᶜ

private abbrev BalancedPartition.blocks {m : ℕ} (e : BalancedPartition m) :=
  (e.left, e.middle, e.right)

private theorem BalancedPartition.blocks_injective {m : ℕ} :
    Function.Injective (BalancedPartition.blocks : BalancedPartition m → _) := by
  rintro ⟨a, b, c, hab, hc⟩ ⟨a', b', c', hab', hc'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
  rfl

private noncomputable instance {m : ℕ} : Fintype (BalancedPartition m) :=
  Fintype.ofInjective _ BalancedPartition.blocks_injective

private theorem BalancedPartition.mem_cases {m : ℕ} (e : BalancedPartition m)
    (i : Position m) :
    (i ∈ e.left.val ∧ i ∉ e.middle.val ∧ i ∉ e.right.val) ∨
      (i ∈ e.middle.val ∧ i ∉ e.right.val ∧ i ∉ e.left.val) ∨
      (i ∈ e.right.val ∧ i ∉ e.left.val ∧ i ∉ e.middle.val) := by
  have hd : i ∈ e.left.val → i ∈ e.middle.val → False :=
    fun hx hy => Finset.disjoint_left.mp e.disjoint hx hy
  rw [e.right_eq, Finset.mem_compl, Finset.mem_union]
  tauto

private theorem BalancedPartition.right_compl {m : ℕ} (e : BalancedPartition m) :
    e.right.valᶜ = e.left.val ∪ e.middle.val := by
  rw [e.right_eq, compl_compl]

private theorem BalancedPartition.eq_of_left_middle {m : ℕ} {e f : BalancedPartition m}
    (hx : e.left = f.left) (hy : e.middle = f.middle) : e = f := by
  apply BalancedPartition.blocks_injective
  have hz : e.right = f.right := Subtype.ext (by rw [e.right_eq, f.right_eq, hx, hy])
  exact Prod.ext hx (Prod.ext hy hz)

private def BalancedPartition.rotate {m : ℕ} (e : BalancedPartition m) : BalancedPartition m where
  left := e.middle
  middle := e.right
  right := e.left
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro i hi
    rw [e.right_eq, Finset.mem_compl, Finset.mem_union, not_not]
    exact Or.inr hi
  right_eq := by
    ext i
    rw [Finset.mem_compl, Finset.mem_union]
    rcases e.mem_cases i with h | h | h <;> tauto

private def BalancedPartition.rotation (m : ℕ) : BalancedPartition m ≃ BalancedPartition m where
  toFun := BalancedPartition.rotate
  invFun := fun e => e.rotate.rotate
  left_inv := fun _ => BalancedPartition.blocks_injective rfl
  right_inv := fun _ => BalancedPartition.blocks_injective rfl

private theorem BalancedPartition.eq_of_left_right {m : ℕ} {e f : BalancedPartition m}
    (hx : e.left = f.left) (hz : e.right = f.right) : e = f := by
  apply (BalancedPartition.rotation m).injective
  apply (BalancedPartition.rotation m).injective
  exact BalancedPartition.eq_of_left_middle hz hx

private theorem card_balancedBlock (m : ℕ) :
    Fintype.card (BalancedBlock m) = (3 * m).choose m := by
  classical
  let e : BalancedBlock m ≃ ↥((Finset.univ : Block m).powersetCard m) :=
    Equiv.subtypeEquivProp (funext fun _ => propext (by simp [Finset.mem_powersetCard]))
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  simp

private theorem card_leftFiber {m : ℕ} (x : BalancedBlock m) :
    Fintype.card {e : BalancedPartition m // e.left = x} = (2 * m).choose m := by
  classical
  let e : {e : BalancedPartition m // e.left = x} ≃ ↥(x.valᶜ.powersetCard m) :=
    { toFun := fun e => ⟨e.val.middle.val, Finset.mem_powersetCard.mpr
        ⟨by
          intro i hi
          rw [Finset.mem_compl, ← e.property]
          exact fun hx => Finset.disjoint_left.mp e.val.disjoint hx hi,
          e.val.middle.property⟩⟩
      invFun := fun s =>
        let hs := Finset.mem_powersetCard.mp s.property
        have hd : Disjoint x.val s.val := Finset.disjoint_left.mpr fun i hi hs' =>
          (Finset.mem_compl.mp (hs.1 hs')) hi
        ⟨⟨x, ⟨s, hs.2⟩, ⟨(x.val ∪ s.val)ᶜ, by
          rw [Finset.card_compl, Finset.card_union_of_disjoint hd, x.property, hs.2,
            Fintype.card_fin]
          omega⟩, hd, rfl⟩, rfl⟩
      left_inv := fun e => Subtype.ext
        (BalancedPartition.eq_of_left_middle e.property.symm (Subtype.ext rfl))
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin, x.property, show 3 * m - m = 2 * m by omega]

private theorem card_middleFiber {m : ℕ} (x : BalancedBlock m) :
    Fintype.card {e : BalancedPartition m // e.middle = x} = (2 * m).choose m := by
  classical
  rw [← card_leftFiber x]
  exact Fintype.card_congr ((BalancedPartition.rotation m).subtypeEquiv fun _ => Iff.rfl)

private theorem card_rightFiber {m : ℕ} (x : BalancedBlock m) :
    Fintype.card {e : BalancedPartition m // e.right = x} = (2 * m).choose m := by
  classical
  rw [← card_middleFiber x]
  exact Fintype.card_congr ((BalancedPartition.rotation m).subtypeEquiv fun _ => Iff.rfl)

private theorem card_balancedPartition (m : ℕ) :
    Fintype.card (BalancedPartition m) = (3 * m).choose m * (2 * m).choose m := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (BalancedPartition.left (m := m))),
    Fintype.card_sigma]
  simp [card_leftFiber]

private def shareBlock {m : ℕ} (e f : BalancedPartition m) : Prop :=
  e.left = f.left ∨ e.middle = f.middle ∨ e.right = f.right

private noncomputable def neighbors {m : ℕ} (e : BalancedPartition m) :
    Finset (BalancedPartition m) := by
  classical
  exact Finset.univ.filter fun f => e ≠ f ∧ shareBlock e f

private theorem mem_neighbors {m : ℕ} {e f : BalancedPartition m} :
    f ∈ neighbors e ↔ e ≠ f ∧ shareBlock e f := by
  classical
  simp [neighbors]

private theorem card_neighbors_le {m : ℕ} (e : BalancedPartition m) :
    (neighbors e).card ≤ 3 * (2 * m).choose m := by
  classical
  let fiber (projection : BalancedPartition m → BalancedBlock m) :=
    Finset.univ.filter fun f => projection f = projection e
  have hsub : neighbors e ⊆ fiber BalancedPartition.left ∪
      fiber BalancedPartition.middle ∪ fiber BalancedPartition.right := by
    intro f hf
    obtain ⟨_, he⟩ := mem_neighbors.mp hf
    simpa [fiber, shareBlock, or_assoc, eq_comm] using he
  have hleft : (fiber BalancedPartition.left).card = (2 * m).choose m := by
    rw [← Fintype.card_subtype]
    exact card_leftFiber e.left
  have hmiddle : (fiber BalancedPartition.middle).card = (2 * m).choose m := by
    rw [← Fintype.card_subtype]
    exact card_middleFiber e.middle
  have hright : (fiber BalancedPartition.right).card = (2 * m).choose m := by
    rw [← Fintype.card_subtype]
    exact card_rightFiber e.right
  apply (Finset.card_le_card hsub).trans
  have h := Finset.card_union_le (fiber BalancedPartition.left) (fiber BalancedPartition.middle)
  have h' := Finset.card_union_le (fiber BalancedPartition.left ∪ fiber BalancedPartition.middle)
    (fiber BalancedPartition.right)
  omega

end Partitions

section Hashing

variable {m M : ℕ} [Fact M.Prime]

private abbrev Weights (m M : ℕ) := Position m → ZMod M

private abbrev HashParameters (m M : ℕ) := Weights m M × ZMod M × ZMod M

private def hashLeft (w : HashParameters m M) (x : BalancedBlock m) : ZMod M :=
  w.2.1 + ∑ i ∈ x.val, w.1 i

private def hashMiddle (w : HashParameters m M) (y : BalancedBlock m) : ZMod M :=
  w.2.2 + ∑ i ∈ y.val, w.1 i

private noncomputable def hashRight (w : HashParameters m M) (z : BalancedBlock m) : ZMod M :=
  (w.2.1 + w.2.2 + ∑ i ∈ z.valᶜ, w.1 i) / 2

private theorem two_ne_zero_zmod (hM : 2 < M) : (2 : ZMod M) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change ((2 : ℕ) : ZMod M).val = (0 : ZMod M).val at hv
  rw [ZMod.val_natCast_of_lt hM, ZMod.val_zero] at hv
  omega

private theorem hash_progression (hM : 2 < M) (w : HashParameters m M)
    (e : BalancedPartition m) :
    hashLeft w e.left + hashMiddle w e.middle = 2 * hashRight w e.right := by
  unfold hashLeft hashMiddle hashRight
  rw [e.right_compl, Finset.sum_union e.disjoint]
  field_simp [two_ne_zero_zmod hM]
  ring

private def selected (w : HashParameters m M) (e : BalancedPartition m) : Prop :=
  hashLeft w e.left = hashMiddle w e.middle ∧ hashLeft w e.left = hashRight w e.right ∧
    (hashLeft w e.left).val < M / 2

private def isolated (w : HashParameters m M) (e : BalancedPartition m) : Prop :=
  selected w e ∧ ∀ f ∈ neighbors e, ¬ selected w f

private noncomputable instance (w : HashParameters m M) (e : BalancedPartition m) :
    Decidable (selected w e) := Classical.propDecidable _

private noncomputable instance (w : HashParameters m M) (e : BalancedPartition m) :
    Decidable (isolated w e) := Classical.propDecidable _

private theorem card_selected (hM : 2 < M) (e : BalancedPartition m) :
    Fintype.card {w : HashParameters m M // selected w e} =
      Fintype.card (Weights m M) * (M / 2) := by
  classical
  let E : {w : HashParameters m M // selected w e} ≃ Weights m M × Fin (M / 2) :=
    { toFun := fun w => (w.val.1, ⟨(hashLeft w.val e.left).val, w.property.2.2⟩)
      invFun := fun p =>
        let t : ZMod M := p.2.val
        let w : HashParameters m M :=
          (p.1, t - ∑ i ∈ e.left.val, p.1 i, t - ∑ i ∈ e.middle.val, p.1 i)
        have hx : hashLeft w e.left = t := sub_add_cancel _ _
        have hy : hashMiddle w e.middle = t := sub_add_cancel _ _
        have hz := hash_progression hM w e
        ⟨w, hx.trans hy.symm, by
          rw [hx, hy, ← two_mul] at hz
          exact hx.trans (mul_left_cancel₀ (two_ne_zero_zmod hM) hz),
          by rw [hx, ZMod.val_natCast_of_lt (by have := p.2.isLt; omega)]; exact p.2.isLt⟩
      left_inv := by
        intro w
        apply Subtype.ext
        simp only [ZMod.natCast_zmod_val, hashLeft, add_sub_cancel_right]
        exact Prod.ext rfl (Prod.ext rfl (by
          change hashLeft w.val e.left - _ = _
          rw [w.property.1]
          exact add_sub_cancel_right _ _))
      right_inv := by
        intro p
        refine Prod.ext rfl ?_
        apply Fin.ext
        change (hashLeft _ e.left).val = p.2.val
        rw [hashLeft, sub_add_cancel, ZMod.val_natCast_of_lt (by have := p.2.isLt; omega)] }
  rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_fin]

private theorem eq_of_weights {w v : Weights m M} {S T : Block m} {j : Position m}
    (hS : j ∈ S) (hT : j ∉ T) (h : ∀ i, i ≠ j → w i = v i)
    (hw : ∑ i ∈ S, w i = ∑ i ∈ T, w i)
    (hv : ∑ i ∈ S, v i = ∑ i ∈ T, v i) : w = v := by
  have hsum : ∑ i ∈ S.erase j, w i = ∑ i ∈ S.erase j, v i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi)
  have hsum' : ∑ i ∈ T, w i = ∑ i ∈ T, v i :=
    Finset.sum_congr rfl fun i hi => h i (fun hij => hT (hij ▸ hi))
  rw [← Finset.sum_erase_add _ _ hS] at hw hv
  ext i
  by_cases hi : i = j
  · subst i
    exact add_left_cancel (hw.trans (hsum'.trans hv.symm) |>.trans
      (congrArg (fun s => s + v j) hsum.symm))
  · exact h i hi

private theorem exists_sum_constraint {e f : BalancedPartition m} (hef : f ∈ neighbors e) :
    ∃ S T : Block m, S ≠ T ∧ ∀ w : HashParameters m M, selected w e → selected w f →
      ∑ i ∈ S, w.1 i = ∑ i ∈ T, w.1 i := by
  obtain ⟨hne, hleft | hmiddle | hright⟩ := mem_neighbors.mp hef
  · refine ⟨e.middle.val, f.middle.val, fun h =>
      hne (BalancedPartition.eq_of_left_middle hleft (Subtype.ext h)), ?_⟩
    intro w he hf
    have hh : hashMiddle w e.middle = hashMiddle w f.middle :=
      he.1.symm.trans ((congrArg (hashLeft w) hleft).trans hf.1)
    exact add_left_cancel hh
  · refine ⟨e.left.val, f.left.val, fun h =>
      hne (BalancedPartition.eq_of_left_middle (Subtype.ext h) hmiddle), ?_⟩
    intro w he hf
    have hh : hashLeft w e.left = hashLeft w f.left :=
      he.1.trans ((congrArg (hashMiddle w) hmiddle).trans hf.1.symm)
    exact add_left_cancel hh
  · refine ⟨e.left.val, f.left.val, fun h =>
      hne (BalancedPartition.eq_of_left_right (Subtype.ext h) hright), ?_⟩
    intro w he hf
    have hh : hashLeft w e.left = hashLeft w f.left :=
      he.2.1.trans ((congrArg (hashRight w) hright).trans hf.2.1.symm)
    exact add_left_cancel hh

private theorem card_selected_pair_le {e f : BalancedPartition m} (hef : f ∈ neighbors e) :
    Fintype.card {w : HashParameters m M // selected w e ∧ selected w f} ≤
      Fintype.card (Weights m M) := by
  classical
  obtain ⟨S, T, hne, hsum⟩ := exists_sum_constraint (M := M) hef
  have hpivot : ∃ j, (j ∈ S ∧ j ∉ T) ∨ (j ∈ T ∧ j ∉ S) := by
    by_contra! h
    exact hne (Finset.ext fun j => ⟨(h j).1, (h j).2⟩)
  obtain ⟨j, hj⟩ := hpivot
  apply Fintype.card_le_of_injective
    (fun w : {w : HashParameters m M // selected w e ∧ selected w f} =>
      Function.update w.val.1 j (hashLeft w.val e.left))
  intro w v h
  have hweights : w.val.1 = v.val.1 := by
    have heq (i : Position m) (hi : i ≠ j) : w.val.1 i = v.val.1 i := by
      simpa only [Function.update_of_ne hi] using congrFun h i
    have hw := hsum _ w.property.1 w.property.2
    have hv := hsum _ v.property.1 v.property.2
    rcases hj with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · exact eq_of_weights hS hT heq hw hv
    · exact eq_of_weights hT hS heq hw.symm hv.symm
  have hx : hashLeft w.val e.left = hashLeft v.val e.left := by
    simpa only [Function.update_self] using congrFun h j
  have hy : hashMiddle w.val e.middle = hashMiddle v.val e.middle :=
    w.property.1.1.symm.trans (hx.trans v.property.1.1)
  apply Subtype.ext
  exact Prod.ext hweights (Prod.ext
    (by unfold hashLeft at hx; rw [hweights] at hx; exact add_right_cancel hx)
    (by unfold hashMiddle at hy; rw [hweights] at hy; exact add_right_cancel hy))

private theorem selected_indicator_le (w : HashParameters m M) (e : BalancedPartition m) :
    (if selected w e then 1 else 0) ≤
      (if isolated w e then 1 else 0) +
        ∑ f ∈ neighbors e, (if selected w e ∧ selected w f then 1 else 0 : ℕ) := by
  classical
  by_cases he : selected w e
  · by_cases hi : isolated w e
    · simp [he, hi]
    · have : ∃ f ∈ neighbors e, selected w f := by
        by_contra! hn
        exact hi ⟨he, hn⟩
      obtain ⟨f, hf, hsel⟩ := this
      simpa only [ite_eq_left he, ite_eq_right hi, zero_add, ite_eq_left (And.intro he hsel)] using
        (Finset.single_le_sum (f := fun g => if selected w e ∧ selected w g then 1 else 0)
          (fun _ _ => Nat.zero_le _) hf)
  · simp [he]

private theorem sum_selected_le (hM : 2 < M) (e : BalancedPartition m) :
    Fintype.card (Weights m M) * (M / 2) ≤
      (∑ w : HashParameters m M, (if isolated w e then 1 else 0 : ℕ)) +
        (3 * (2 * m).choose m) * Fintype.card (Weights m M) := by
  classical
  have h := Finset.sum_le_sum
    (fun (w : HashParameters m M) (_ : w ∈ Finset.univ) => selected_indicator_le w e)
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := neighbors e)] at h
  have hsel : (∑ w : HashParameters m M, (if selected w e then 1 else 0 : ℕ)) =
      Fintype.card (Weights m M) * (M / 2) := by
    rw [← card_selected hM e, Fintype.card_subtype, Finset.card_filter]
  rw [hsel] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ f ∈ neighbors e, Fintype.card (Weights m M) := by
      apply Finset.sum_le_sum
      intro f hf
      simpa only [Fintype.card_subtype, Finset.card_filter] using card_selected_pair_le (M := M) hf
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_neighbors_le e)

private theorem exists_isolated [NeZero M] (hM : 12 * (2 * m).choose m + 4 ≤ M)
    (hM' : M ≤ 32 * (2 * m).choose m) {s : ℕ}
    (hs : 128 * s < (3 * m).choose m) :
    ∃ w : HashParameters m M, s ≤ Fintype.card {e : BalancedPartition m // isolated w e} := by
  classical
  let V := (3 * m).choose m
  let D := (2 * m).choose m
  let W := Fintype.card (Weights m M)
  have hW : 0 < W := Fintype.card_pos
  have hD : 0 < D := Nat.choose_pos (by omega)
  have h2 : 2 < M := by omega
  have hMpos : 0 < M := by omega
  by_contra! h
  have hsum := Finset.sum_le_sum (fun (e : BalancedPartition m) (_ : e ∈ Finset.univ) =>
    sum_selected_le h2 e)
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, card_balancedPartition, nsmul_eq_mul,
    Nat.cast_id] at hsum
  have hcard (w : HashParameters m M) :
      (∑ e : BalancedPartition m, (if isolated w e then 1 else 0 : ℕ)) ≤ s := by
    simpa only [Fintype.card_subtype, Finset.card_filter] using (h w).le
  have hsum' : V * D * (W * (M / 2)) ≤ W * M * M * s + V * D * (3 * D * W) := by
    refine hsum.trans (Nat.add_le_add_right ?_ _)
    calc
      _ ≤ ∑ _w : HashParameters m M, s :=
        Finset.sum_le_sum fun w _ => hcard w
      _ = _ := by simp [HashParameters, W, Fintype.card_prod, ZMod.card, mul_assoc]
  have hcancel : V * D * (M / 2) ≤ M * M * s + V * D * (3 * D) := by
    apply Nat.le_of_mul_le_mul_right (c := W) _ hW
    simpa only [Nat.add_mul, mul_left_comm, mul_comm, mul_assoc] using hsum'
  have hgap : M + 4 * (3 * D) ≤ 4 * (M / 2) := by
    dsimp [D]
    omega
  have hbnd : V * D * M ≤ 4 * (M * M * s) := by
    have h₁ := Nat.mul_le_mul_left (V * D) hgap
    have h₂ := Nat.mul_le_mul_left 4 hcancel
    simp only [Nat.mul_add, ← mul_assoc] at h₁ h₂
    linarith only [h₁, h₂, show V * D * 4 * (3 * D) = 4 * (V * D) * (3 * D) by ring,
      show V * D * 4 * (M / 2) = 4 * (V * D) * (M / 2) by ring]
  have hc : V * D ≤ 4 * M * s := by
    apply Nat.le_of_mul_le_mul_right (c := M) _ hMpos
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hbnd
  have hc' : V * D ≤ (128 * s) * D := calc
    _ ≤ 4 * M * s := hc
    _ ≤ 4 * (32 * D) * s := by gcongr
    _ = _ := by ring
  exact (not_le_of_gt hs) (Nat.le_of_mul_le_mul_right hc' hD)

end Hashing

section Extraction

open Polynomial

variable {F : Type*} [Field F] {m M q s : ℕ}

private def batchTensor (F : Type*) [Field F] (q s : ℕ)
    (a b c : Fin s × MatrixCoordinate q q) : F :=
  if a.1 = b.1 ∧ b.1 = c.1 then squareMatrixMultiplicationTensor F q a.2 b.2 c.2 else 0

private noncomputable def digits (m q : ℕ) : Fin (q ^ m) ≃ (Fin m → Fin q) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def blockIndex (x : BalancedBlock m) : ↥x.val ≃ Fin m :=
  Fintype.equivFinOfCardEq (by simp [x.property])

private noncomputable def digit (x : BalancedBlock m) (a : Fin (q ^ m)) {i : Position m}
    (hi : i ∈ x.val) : Fin (q + 1) :=
  ((digits m q a) (blockIndex x ⟨i, hi⟩)).succ

private theorem digit_ne_zero (x : BalancedBlock m) (a : Fin (q ^ m)) {i : Position m}
    (hi : i ∈ x.val) : digit x a hi ≠ 0 := Fin.succ_ne_zero _

private theorem digits_eq {x : BalancedBlock m} {a b : Fin (q ^ m)}
    (h : ∀ i (hi : i ∈ x.val), digit x a hi = digit x b hi) : a = b := by
  apply (digits m q).injective
  funext j
  let i := (blockIndex x).symm j
  have hi := Fin.succ_injective _ (h i.val i.property)
  change digits m q a (blockIndex x i) = digits m q b (blockIndex x i) at hi
  rwa [Equiv.apply_symm_apply] at hi

private noncomputable def blockCoordinates (e : BalancedPartition m)
    (a : MatrixCoordinate (q ^ m) (q ^ m)) (i : Position m) : Fin (q + 1) :=
  if i ∈ e.left.val then 0
  else if hi : i ∈ e.middle.val then digit e.middle a.1 hi
  else if hi : i ∈ e.right.val then digit e.right a.2 hi else 0

private theorem blockCoordinates_zero (e : BalancedPartition m)
    (a : MatrixCoordinate (q ^ m) (q ^ m)) (i : Position m) :
    blockCoordinates e a i = 0 ↔ i ∈ e.left.val := by
  rcases e.mem_cases i with h | h | h <;>
    simp [blockCoordinates, h.1, h.2.1, h.2.2, digit_ne_zero]

private theorem support_same_partition (e : BalancedPartition m)
    (a b c : MatrixCoordinate (q ^ m) (q ^ m)) :
    (∀ i, smallSupport (blockCoordinates e a i) (blockCoordinates e.rotate b i)
      (blockCoordinates e.rotate.rotate c i)) ↔
      a.1 = c.2 ∧ a.2 = b.1 ∧ b.2 = c.1 := by
  have hx (i : Position m) (hi : i ∈ e.left.val) :
      smallSupport (blockCoordinates e a i) (blockCoordinates e.rotate b i)
        (blockCoordinates e.rotate.rotate c i) ↔ digit e.left b.2 hi = digit e.left c.1 hi := by
    obtain ⟨hy, hz⟩ := by have := e.mem_cases i; exact (by tauto :
      i ∉ e.middle.val ∧ i ∉ e.right.val)
    simp [smallSupport, blockCoordinates, BalancedPartition.rotate, hi, hy, hz, digit_ne_zero]
  have hy (i : Position m) (hi : i ∈ e.middle.val) :
      smallSupport (blockCoordinates e a i) (blockCoordinates e.rotate b i)
        (blockCoordinates e.rotate.rotate c i) ↔ digit e.middle a.1 hi = digit e.middle c.2 hi := by
    obtain ⟨hz, hx⟩ := by have := e.mem_cases i; exact (by tauto :
      i ∉ e.right.val ∧ i ∉ e.left.val)
    simp [smallSupport, blockCoordinates, BalancedPartition.rotate, hi, hz, hx, digit_ne_zero]
  have hz (i : Position m) (hi : i ∈ e.right.val) :
      smallSupport (blockCoordinates e a i) (blockCoordinates e.rotate b i)
        (blockCoordinates e.rotate.rotate c i) ↔ digit e.right a.2 hi = digit e.right b.1 hi := by
    obtain ⟨hx, hy⟩ := by have := e.mem_cases i; exact (by tauto :
      i ∉ e.left.val ∧ i ∉ e.middle.val)
    simp [smallSupport, blockCoordinates, BalancedPartition.rotate, hi, hx, hy, digit_ne_zero]
  constructor
  · intro h
    exact ⟨digits_eq (fun i hi => (hy i hi).mp (h i)),
      digits_eq (fun i hi => (hz i hi).mp (h i)), digits_eq (fun i hi => (hx i hi).mp (h i))⟩
  · rintro ⟨hac, hab, hbc⟩ i
    rcases e.mem_cases i with h | h | h
    · exact (hx i h.1).mpr (congrArg (fun a => digit e.left a h.1) hbc)
    · exact (hy i h.1).mpr (congrArg (fun a => digit e.middle a h.1) hac)
    · exact (hz i h.1).mpr (congrArg (fun a => digit e.right a h.1) hab)

private theorem tensorPower_smallTensor_eq (a b c : Position m → Fin (q + 1)) :
    letI := Classical.propDecidable
    tensorPowerCoefficients (smallTensor (R := F)) (3 * m) a b c =
      if ∀ i, smallSupport (a i) (b i) (c i) then 1 else 0 := by
  classical
  by_cases h : ∀ i, smallSupport (a i) (b i) (c i)
  · simp [tensorPowerCoefficients, smallTensor_eq, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [smallTensor_eq, hi])

private theorem support_partition (x y z : BalancedPartition m)
    (a b c : MatrixCoordinate (q ^ m) (q ^ m))
    (h : ∀ i, smallSupport (blockCoordinates x a i) (blockCoordinates y.rotate b i)
      (blockCoordinates z.rotate.rotate c i)) :
    ∃ e : BalancedPartition m, e.left = x.left ∧ e.middle = y.middle ∧ e.right = z.right := by
  have ho (i : Position m) :
      (i ∈ x.left.val ∧ i ∉ y.middle.val ∧ i ∉ z.right.val) ∨
      (i ∈ y.middle.val ∧ i ∉ z.right.val ∧ i ∉ x.left.val) ∨
      (i ∈ z.right.val ∧ i ∉ x.left.val ∧ i ∉ y.middle.val) := by
    have hi := h i
    have hx := blockCoordinates_zero x a i
    have hy := blockCoordinates_zero y.rotate b i
    have hz := blockCoordinates_zero z.rotate.rotate c i
    change blockCoordinates y.rotate b i = 0 ↔ i ∈ y.middle.val at hy
    change blockCoordinates z.rotate.rotate c i = 0 ↔ i ∈ z.right.val at hz
    unfold smallSupport at hi
    simp only [ne_eq, hx, hy, hz] at hi
    rcases hi with h | h | h
    · exact Or.inl ⟨h.1, h.2.1, fun h' => h.2.1 (hy.mp (h.2.2.trans (hz.mpr h')))⟩
    · exact Or.inr (Or.inl ⟨h.1, fun h' => h.2.1 (hx.mp (h.2.2.trans (hz.mpr h'))), h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, fun h' => h.2.1 (hx.mp (h.2.2.trans (hy.mpr h')))⟩)
  refine ⟨⟨x.left, y.middle, z.right, Finset.disjoint_left.mpr (fun i hi hy => ?_), ?_⟩,
    rfl, rfl, rfl⟩
  · have := ho i
    tauto
  · ext i
    rw [Finset.mem_compl, Finset.mem_union]
    have := ho i
    tauto

private theorem rank_map {R A B C : Type*} [Semiring R] {S : Type*} [Semiring S]
    (f : R →+* S) {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r) :
    HasTrilinearRankAtMost (fun a b c => f (T a b c)) r := by
  obtain ⟨g, hg⟩ := rank_iff_indexed.mp h
  exact rank_iff_indexed.mpr ⟨fun i =>
    ⟨f ∘ (g i).left, f ∘ (g i).middle, f ∘ (g i).right⟩, fun a b c => by
      simp only [hg, map_sum, RankOneTrilinearTerm.eval, map_mul, Function.comp_apply]⟩

private theorem rank_scale {R A B C : Type*} [CommSemiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r)
    (x : A → R) (y : B → R) (z : C → R) :
    HasTrilinearRankAtMost (fun a b c => x a * y b * z c * T a b c) r := by
  obtain ⟨f, hf⟩ := rank_iff_indexed.mp h
  refine rank_iff_indexed.mpr ⟨fun i =>
    ⟨fun a => x a * (f i).left a, fun b => y b * (f i).middle b, fun c => z c * (f i).right c⟩,
    fun a b c => ?_⟩
  rw [hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [RankOneTrilinearTerm.eval]; ring

private theorem leading_power (a b c : Position m → Fin (q + 1)) :
    ∃ Q : Polynomial F,
      tensorPowerCoefficients smallTensorPolynomial (3 * m) a b c =
        X ^ (3 * (3 * m)) *
          (C (tensorPowerCoefficients smallTensor (3 * m) a b c) + X * Q) := by
  classical
  choose Q hQ using (smallTensorPolynomial_leading (F := F) (q := q))
  let p := ∏ i : Position m, (C (smallTensor (a i) (b i) (c i)) + X * Q (a i) (b i) (c i))
  have hp : constantCoeff p = tensorPowerCoefficients smallTensor (3 * m) a b c := by
    simp [p, tensorPowerCoefficients]
  have hd : X ∣ p - C (tensorPowerCoefficients smallTensor (3 * m) a b c) := by
    apply X_dvd_iff.mpr
    change p.coeff 0 = _ at hp
    rw [coeff_sub, coeff_C_zero, hp, sub_self]
  obtain ⟨D, hD⟩ := hd
  refine ⟨D, ?_⟩
  have he : p = C (tensorPowerCoefficients smallTensor (3 * m) a b c) + X * D :=
    (sub_eq_iff_eq_add.mp hD).trans (add_comm _ _)
  simp only [tensorPowerCoefficients, hQ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  exact congrArg (X ^ (3 * (3 * m)) * ·) he

private theorem shifted_coefficient {d L δ : ℕ} {t v : F} {Q : Polynomial F}
    (h : (δ = L ∧ t = v) ∨ (v = 0 ∧ (t = 0 ∨ L < δ))) :
    ∃ S : Polynomial F, X ^ δ * (X ^ d * (C t + X ^ (L + 1) * Q)) =
      X ^ (d + L) * (C v + X * S) := by
  rcases h with ⟨hδ, rfl⟩ | ⟨rfl, rfl | hδ⟩
  · subst δ
    refine ⟨X ^ L * Q, ?_⟩
    simp only [pow_add, pow_one]
    ring
  · refine ⟨X ^ δ * Q, ?_⟩
    simp only [map_zero, zero_add, pow_succ, pow_add]
    ring
  · obtain ⟨k, hk⟩ : ∃ k, δ = L + 1 + k := ⟨δ - (L + 1), by omega⟩
    refine ⟨X ^ k * (C t + X ^ (L + 1) * Q), ?_⟩
    rw [hk]
    simp only [map_zero, zero_add, pow_add, pow_one]
    ring

private theorem hash_weight_eq_iff {x y z : ZMod M} [NeZero M]
    (hx : x.val < M / 2) (hy : y.val < M / 2) (hz : z.val < M / 2)
    (h : x + y = 2 * z) :
    let L := 2 * M ^ 2
    let δ := x.val ^ 2 + y.val ^ 2 + (L - 2 * z.val ^ 2)
    L ≤ δ ∧ (δ = L ↔ x = y ∧ x = z) := by
  dsimp only
  have hmod : ((x.val + y.val : ℕ) : ZMod M) = ((z.val + z.val : ℕ) : ZMod M) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val, two_mul] using h
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hr : (x.val : ℤ) + y.val = (z.val : ℤ) + z.val := by exact_mod_cast hval
  have hsub : 2 * z.val ^ 2 ≤ 2 * M ^ 2 := by gcongr; omega
  have hδ :
      2 * (((x.val ^ 2 + y.val ^ 2 + (2 * M ^ 2 - 2 * z.val ^ 2) : ℕ) : ℤ) -
        (2 * M ^ 2 : ℕ)) = ((x.val : ℤ) - y.val) ^ 2 := by
    push_cast [Nat.cast_sub hsub]
    nlinarith [congrArg (fun z : ℤ => z ^ 2) hr]
  refine ⟨by have := sq_nonneg ((x.val : ℤ) - y.val); omega, ?_⟩
  constructor
  · intro he
    have hd : ((x.val : ℤ) - y.val) ^ 2 = 0 := by
      rw [he, sub_self, mul_zero] at hδ
      exact hδ.symm
    have hsub' : (x.val : ℤ) - y.val = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn hd
    have hxy : x.val = y.val := by exact_mod_cast sub_eq_zero.mp hsub'
    exact ⟨ZMod.val_injective M hxy, ZMod.val_injective M (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    omega

private theorem exists_batch_polynomial [Fact M.Prime]
    (hM : 2 < M) (w : HashParameters m M)
    (edges : Fin s → BalancedPartition m) (hEdges : Function.Injective edges)
    (hIso : ∀ i, isolated w (edges i)) :
    ∃ d : ℕ, ∃ P : (Fin s × MatrixCoordinate (q ^ m) (q ^ m)) →
        (Fin s × MatrixCoordinate (q ^ m) (q ^ m)) →
        (Fin s × MatrixCoordinate (q ^ m) (q ^ m)) → Polynomial F,
      HasTrilinearRankAtMost P ((q + 2) ^ (3 * m)) ∧
      ∀ a b c, ∃ Q, P a b c = X ^ d * (C (batchTensor F (q ^ m) s a b c) + X * Q) := by
  classical
  let V := Fin s × MatrixCoordinate (q ^ m) (q ^ m)
  let L := 2 * M ^ 2
  let E := (expand F (L + 1)).toRingHom
  let f (a : V) := blockCoordinates (edges a.1) a.2
  let g (b : V) := blockCoordinates (edges b.1).rotate b.2
  let j (c : V) := blockCoordinates (edges c.1).rotate.rotate c.2
  let x (i : Fin s) := hashLeft w (edges i).left
  let y (i : Fin s) := hashMiddle w (edges i).middle
  let z (i : Fin s) := hashRight w (edges i).right
  let hP := rank_map E (rank_pullback (rank_power
    (rank_smallTensorPolynomial (F := F) (q := q)) (3 * m)) f g j)
  refine ⟨3 * (3 * m) * (L + 1) + L, _, rank_scale hP
    (fun a => X ^ (x a.1).val ^ 2) (fun b => X ^ (y b.1).val ^ 2)
    (fun c => X ^ (L - 2 * (z c.1).val ^ 2)), ?_⟩
  intro a b c
  let δ := (x a.1).val ^ 2 + (y b.1).val ^ 2 + (L - 2 * (z c.1).val ^ 2)
  let T := tensorPowerCoefficients (smallTensor (R := F)) (3 * m) (f a) (g b) (j c)
  obtain ⟨Q, hQ⟩ := leading_power (F := F) (f a) (g b) (j c)
  have hE : E (tensorPowerCoefficients smallTensorPolynomial (3 * m) (f a) (g b) (j c)) =
      X ^ (3 * (3 * m) * (L + 1)) * (C T + X ^ (L + 1) * E Q) := by
    rw [hQ]
    simp only [E, T, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_pow,
      expand_X, expand_C, ← pow_mul, Nat.mul_comm (L + 1)]
  change ∃ Q, X ^ ((x a.1).val ^ 2) * X ^ ((y b.1).val ^ 2) *
    X ^ (L - 2 * (z c.1).val ^ 2) *
    E (tensorPowerCoefficients smallTensorPolynomial (3 * m) (f a) (g b) (j c)) = _
  rw [← pow_add, ← pow_add, hE]
  apply shifted_coefficient
  have hx (i : Fin s) : (x i).val < M / 2 := (hIso i).1.2.2
  have hy (i : Fin s) : (y i).val < M / 2 := by
    dsimp only [y]
    rw [← (hIso i).1.1]
    exact hx i
  have hz (i : Fin s) : (z i).val < M / 2 := by
    dsimp only [z]
    rw [← (hIso i).1.2.1]
    exact hx i
  by_cases hdiag : a.1 = b.1 ∧ b.1 = c.1
  · have hxy : x a.1 = y b.1 := by rw [← hdiag.1]; exact (hIso a.1).1.1
    have hxz : x a.1 = z c.1 := by rw [← hdiag.2, ← hdiag.1]; exact (hIso a.1).1.2.1
    have hδ : δ = L := by
      dsimp only [δ]
      rw [← hxy, ← hxz]
      have hle : 2 * (x a.1).val ^ 2 ≤ L := by dsimp [L]; gcongr; have := hx a.1; omega
      omega
    refine Or.inl ⟨hδ, ?_⟩
    rw [batchTensor, ite_eq_left hdiag]
    dsimp only [T, f, g, j]
    rw [← hdiag.2, ← hdiag.1]
    simp [tensorPower_smallTensor_eq, support_same_partition, squareMatrixMultiplicationTensor,
      matrixMultiplicationTensor, and_left_comm, and_comm, eq_comm]
  · refine Or.inr ⟨ite_eq_right hdiag, ?_⟩
    by_cases hsup : ∀ i, smallSupport (f a i) (g b i) (j c i)
    · obtain ⟨e, he₁, he₂, he₃⟩ := support_partition _ _ _ a.2 b.2 c.2 hsup
      have hp : x a.1 + y b.1 = 2 * z c.1 := by
        simpa only [he₁, he₂, he₃] using hash_progression hM w e
      obtain ⟨hle, heq⟩ := hash_weight_eq_iff (hx a.1) (hy b.1) (hz c.1) hp
      apply Or.inr
      refine lt_of_le_of_ne hle (fun h => ?_)
      obtain ⟨hxy, hxz⟩ := heq.mp h.symm
      have hsel : selected w e := by
        unfold selected
        rw [he₁, he₂, he₃]
        exact ⟨hxy, hxz, hx a.1⟩
      have hleft : edges a.1 = e := by
        by_contra hne
        exact (hIso a.1).2 e (mem_neighbors.mpr ⟨hne, Or.inl he₁.symm⟩) hsel
      have hmiddle : edges b.1 = e := by
        by_contra hne
        exact (hIso b.1).2 e (mem_neighbors.mpr ⟨hne, Or.inr (Or.inl he₂.symm)⟩) hsel
      have hright : edges c.1 = e := by
        by_contra hne
        exact (hIso c.1).2 e (mem_neighbors.mpr ⟨hne, Or.inr (Or.inr he₃.symm)⟩) hsel
      exact hdiag ⟨hEdges (hleft.trans hmiddle.symm), hEdges (hmiddle.trans hright.symm)⟩
    · exact Or.inl ((tensorPower_smallTensor_eq (f a) (g b) (j c)).trans (ite_eq_right hsup))

end Extraction

section BlockMultiplication

variable {F : Type*} [Field F]

private theorem rank_contract {A B C D E G : Type*} {T : A → B → C → F}
    {r : ℕ} (hT : HasTrilinearRankAtMost T r) {s : ℕ}
    (a : D → Fin s → A) (b : E → Fin s → B) (c : G → Fin s → C)
    (u : D → Fin s → F) (v : E → Fin s → F) (w : G → Fin s → F) :
    HasTrilinearRankAtMost (fun x y z => ∑ i, ∑ j, ∑ k,
      u x i * v y j * w z k * T (a x i) (b y j) (c z k)) r := by
  obtain ⟨f, hf⟩ := rank_iff_indexed.mp hT
  refine rank_iff_indexed.mpr ⟨fun t =>
    ⟨fun x => ∑ i, u x i * (f t).left (a x i),
      fun y => ∑ j, v y j * (f t).middle (b y j),
      fun z => ∑ k, w z k * (f t).right (c z k)⟩, fun x y z => ?_⟩
  simp only [hf, RankOneTrilinearTerm.eval, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))
    (t := (Finset.univ : Finset (Fin r)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  let g (i j k : Fin s) := u x i * v y j * w z k *
    ((f t).left (a x i) * (f t).middle (b y j) * (f t).right (c z k))
  change (∑ i, ∑ j, ∑ k, g i j k) = _
  calc
    _ = ∑ j, ∑ i, ∑ k, g i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, g i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, g i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [g]; ring

private def splitCoordinate {p q : ℕ} (a : MatrixCoordinate (p * q) (p * q)) :
    MatrixCoordinate p p × MatrixCoordinate q q :=
  (((finProdFinEquiv.symm a.1).1, (finProdFinEquiv.symm a.2).1),
    ((finProdFinEquiv.symm a.1).2, (finProdFinEquiv.symm a.2).2))

private theorem squareTensor_mul {p q : ℕ} (a b c : MatrixCoordinate (p * q) (p * q)) :
    squareMatrixMultiplicationTensor F (p * q) a b c =
      squareMatrixMultiplicationTensor F p (splitCoordinate a).1 (splitCoordinate b).1
        (splitCoordinate c).1 *
      squareMatrixMultiplicationTensor F q (splitCoordinate a).2 (splitCoordinate b).2
        (splitCoordinate c).2 := by
  let e : Fin (p * q) ≃ Fin p × Fin q := finProdFinEquiv.symm
  have he (x y : Fin (p * q)) : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  have h : (a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1) ↔
      ((splitCoordinate a).1.2 = (splitCoordinate b).1.1 ∧
        (splitCoordinate b).1.2 = (splitCoordinate c).1.1 ∧
        (splitCoordinate c).1.2 = (splitCoordinate a).1.1) ∧
      ((splitCoordinate a).2.2 = (splitCoordinate b).2.1 ∧
        (splitCoordinate b).2.2 = (splitCoordinate c).2.1 ∧
        (splitCoordinate c).2.2 = (splitCoordinate a).2.1) := by
    rw [he a.2 b.1, he b.2 c.1, he c.2 a.1]
    dsimp [splitCoordinate, e]
    tauto
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor, h]
  split <;> split <;> simp_all

private theorem rank_square_product {p q r s : ℕ}
    (h : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F p) r)
    (h' : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F q) s) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (p * q)) (r * s) := by
  convert rank_pullback (rank_product h h') splitCoordinate splitCoordinate splitCoordinate using 1
  funext a b c
  exact squareTensor_mul a b c

private theorem rank_square_power {q r : ℕ}
    (h : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F q) r) (n : ℕ) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (q ^ n)) (r ^ n) := by
  induction n with
  | zero =>
    exact matrixMultiplicationTensor_rank_le_product F 1 1 1
  | succ n ih =>
    rw [pow_succ q, pow_succ r]
    exact rank_square_product ih h

private def batchSupport {q s : ℕ} (a b c : Fin s × MatrixCoordinate q q) : Prop :=
  a.1 = b.1 ∧ b.1 = c.1 ∧ a.2.2 = b.2.1 ∧ b.2.2 = c.2.1 ∧ c.2.2 = a.2.1

private instance {q s : ℕ} (a b c : Fin s × MatrixCoordinate q q) :
    Decidable (batchSupport a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem batchTensor_eq_ite {q s : ℕ} (a b c : Fin s × MatrixCoordinate q q) :
    batchTensor F q s a b c = if batchSupport a b c then 1 else 0 := by
  by_cases h : a.1 = b.1 ∧ b.1 = c.1
  · simp [batchTensor, batchSupport, squareMatrixMultiplicationTensor,
      matrixMultiplicationTensor, h.1, h.2]
  · have h' : ¬ batchSupport a b c := fun hh => h ⟨hh.1, hh.2.1⟩
    simp [batchTensor, h, h']

private noncomputable def batchDigits {q s n : ℕ}
    (a : Fin (s ^ n) × MatrixCoordinate (q ^ n) (q ^ n)) (i : Fin n) :
    Fin s × MatrixCoordinate q q :=
  (digits n s a.1 i, (digits n q a.2.1 i, digits n q a.2.2 i))

private theorem rank_batch_power {q s n R : ℕ}
    (h : HasTrilinearRankAtMost (tensorPowerCoefficients (batchTensor F q s) n) R) :
    HasTrilinearRankAtMost (batchTensor F (q ^ n) (s ^ n)) R := by
  classical
  convert rank_pullback h batchDigits batchDigits batchDigits using 1
  funext a b c
  have hd {z : ℕ} (x y : Fin (z ^ n)) : x = y ↔ ∀ i, digits n z x i = digits n z y i := by
    exact ⟨fun h i => congrArg (fun x => digits n z x i) h,
      fun h => (digits n z).injective (funext h)⟩
  have hs : batchSupport a b c ↔ ∀ i, batchSupport (batchDigits a i) (batchDigits b i)
      (batchDigits c i) := by
    simp only [batchSupport, hd, batchDigits, forall_and]
  simp only [batchTensor_eq_ite, hs]
  by_cases h : ∀ i, batchSupport (batchDigits a i) (batchDigits b i) (batchDigits c i)
  · simp [tensorPowerCoefficients, batchTensor_eq_ite, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [batchTensor_eq_ite, hi])).symm

/-- Use one batch slot for each term of an outer square multiplication decomposition. -/
private theorem rank_square_of_batch {p q s r R : ℕ}
    (hb : HasTrilinearRankAtMost (batchTensor F q s) R)
    (ho : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F p) r) (hrs : r ≤ s) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (p * q)) R := by
  classical
  obtain ⟨f, hf⟩ := rank_iff_indexed.mp ho
  let e : Fin r ↪ Fin s := Fin.castLEEmb hrs
  let a (x : MatrixCoordinate (p * q) (p * q)) (i : Fin r) := (e i, (splitCoordinate x).2)
  have hc := rank_contract hb a a a (fun x i => (f i).left (splitCoordinate x).1)
    (fun x i => (f i).middle (splitCoordinate x).1) (fun x i => (f i).right (splitCoordinate x).1)
  convert hc using 1
  funext x y z
  rw [squareTensor_mul, hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [batchTensor, a, RankOneTrilinearTerm.eval]
    · intro k _ hk
      have hne : e i ≠ e k := fun h => hk (e.injective h).symm
      simp [a, batchTensor, hne]
    · simp
  · intro j _ hj
    have hne : e i ≠ e j := fun h => hj (e.injective h).symm
    apply Finset.sum_eq_zero
    intro k _
    simp [a, batchTensor, hne]
  · simp

end BlockMultiplication

section Bound

private theorem exists_many_products (F : Type*) [Field F] (m : ℕ)
    (hcard : 128 * 6 ^ m < (3 * m).choose m) :
    ∃ d : ℕ, ∀ n : ℕ, HasTrilinearRankAtMost
      (tensorPowerCoefficients (batchTensor F (10 ^ m) (6 ^ m)) n)
      ((12 ^ (3 * m)) ^ n * ((d * n + 1) * (d * n + 1))) := by
  classical
  let D := (2 * m).choose m
  obtain ⟨M, hp, hM, hM'⟩ := Nat.exists_prime_lt_and_le_two_mul (12 * D + 4) (by omega)
  let : Fact M.Prime := ⟨hp⟩
  have hD : 0 < D := Nat.choose_pos (by omega)
  have hMupper : M ≤ 32 * D := by omega
  obtain ⟨w, hw⟩ := exists_isolated (M := M) (m := m) hM.le hMupper hcard
  let chosen : Fin (6 ^ m) ↪ {e : BalancedPartition m // isolated w e} :=
    (Fin.castLEEmb hw).trans (Fintype.equivFin _).symm.toEmbedding
  obtain ⟨d, P, hP, h⟩ := exists_batch_polynomial (F := F) (q := 10) (by omega) w
    (fun i => (chosen i).val)
    (fun _ _ h => chosen.injective (Subtype.ext h)) (fun i => (chosen i).property)
  exact ⟨d, fun n => rank_power_of_leading hP h n⟩

open Filter

private theorem eventually_quadratic_mul_pow_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((d * (k * n) + 1 : ℕ) : ℝ) ^ 2 * a ^ n ≤ b ^ n := by
  let C : ℝ := ((d : ℝ) * (k : ℝ) + 1) ^ 2
  have hratio : 1 < b / a := (one_lt_div ha).mpr hab
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ 2 / (b / a) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hratio).const_mul C
  filter_upwards [hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (((d * (k * n) + 1 : ℕ) : ℝ) ^ 2) ≤ C * (n : ℝ) ^ 2 := by
    dsimp only [C]
    rw [← mul_pow]
    push_cast
    gcongr
    nlinarith
  have hh : C * (n : ℝ) ^ 2 < (b / a) ^ n := by
    rw [← mul_div_assoc] at h
    exact (div_lt_iff₀ (by positivity)).mp h |>.trans_eq (one_mul _)
  calc
    _ ≤ (C * (n : ℝ) ^ 2) * a ^ n := by gcongr
    _ ≤ ((b / a) ^ n) * a ^ n := by gcongr
    _ = b ^ n := by rw [← mul_pow, div_mul_cancel₀ _ ha.ne']

set_option maxRecDepth 2048 in
private theorem card_partition_70 : 128 * 6 ^ 70 < (210 : ℕ).choose 70 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 70 ≤ 210)]
  decide +kernel

private theorem outer_rank_fits : 7 ^ 63 ≤ (6 : ℕ) ^ 70 := by decide +kernel

private theorem second_rank_fits : ((12 : ℕ) ^ 210) ^ 6 < (6 ^ 70) ^ 25 := by
  decide +kernel

private theorem two_pow_le_ten_pow (a b : ℕ) (h : a ≤ 3 * b) :
    (2 : ℕ) ^ a ≤ 10 ^ b := calc
  _ ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
  _ = (2 ^ 3) ^ b := pow_mul _ _ _
  _ ≤ _ := Nat.pow_le_pow_left (show 2 ^ 3 ≤ (10 : ℕ) by decide) b

private theorem final_rank_arithmetic :
    ((12 : ℕ) ^ 210) ^ (25 * 100) < ((2 : ℕ) ^ 63 * 10 ^ 70) ^ (6 * 249) *
      (10 ^ 70) ^ (25 * 249) := by
  have hsmall : (12 : ℕ) ^ 30 < 2 ^ 8 * 10 ^ 30 := by decide +kernel
  have htwo := two_pow_le_ten_pow 45878 15330 (by decide)
  have hright : ((2 : ℕ) ^ 63 * 10 ^ 70) ^ (6 * 249) * (10 ^ 70) ^ (25 * 249) =
      2 ^ 94122 * 10 ^ 540330 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  rw [hright]
  calc
    _ = ((12 : ℕ) ^ 30) ^ 17500 := by rw [← pow_mul, ← pow_mul]
    _ < (2 ^ 8 * 10 ^ 30) ^ 17500 := pow_lt_pow_left₀ hsmall (by norm_num) (by decide)
    _ = 2 ^ 94122 * 2 ^ 45878 * 10 ^ 525000 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ 94122 * 10 ^ 15330 * 10 ^ 525000 := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add]

private theorem final_rank_lt_rpow :
    ((12 : ℝ) ^ 210) ^ 25 < (((2 : ℝ) ^ 63 * 10 ^ 70) ^ 6 *
      (10 ^ 70) ^ 25) ^ ((249 : ℝ) / 100) := by
  let b : ℝ := ((2 : ℝ) ^ 63 * 10 ^ 70) ^ 6 * (10 ^ 70) ^ 25
  have hb : 0 ≤ b := by positivity
  change _ < b ^ ((249 : ℝ) / 100)
  apply (Real.rpow_lt_rpow_iff (by positivity) (Real.rpow_nonneg hb _)
    (by norm_num : (0 : ℝ) < 100)).mp
  rw [← Real.rpow_mul hb, show (249 : ℝ) / 100 * 100 = (249 : ℕ) by norm_num]
  rw [show (100 : ℝ) = (100 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  dsimp only [b]
  rw [← pow_mul ((12 : ℝ) ^ 210) 25, mul_pow,
    ← pow_mul ((2 : ℝ) ^ 63 * 10 ^ 70) 6, ← pow_mul ((10 : ℝ) ^ 70) 25]
  have hn := (Nat.cast_lt (α := ℝ)).mpr final_rank_arithmetic
  push_cast only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hn
  exact hn

/-- Two uses of the batch suffice. Strassen's rank seven supplies the outer terms in the first
use, and the first construction supplies the outer terms in the second use. -/
private theorem exists_square_rank_bound (F : Type u) [Field F] :
    ∃ n r : ℕ, 2 ≤ n ∧ HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F n) r ∧
      (r : ℝ) ≤ (n : ℝ) ^ ((249 : ℝ) / 100) := by
  obtain ⟨d, h⟩ := exists_many_products F 70 card_partition_70
  let q : ℕ := 10 ^ 70
  let s : ℕ := 6 ^ 70
  let r : ℕ := 12 ^ 210
  let b : ℕ := 2 ^ 63 * q
  let B : ℕ := b ^ 6 * q ^ 25
  let p (n : ℕ) := (d * n + 1) * (d * n + 1)
  have hbatch (k : ℕ) : HasTrilinearRankAtMost (batchTensor F (q ^ k) (s ^ k))
      (r ^ k * p k) := rank_batch_power (h k)
  have hfirst (k : ℕ) : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (b ^ k))
      (r ^ k * p k) := by
    obtain ht := rank_square_power (squareMatrixMultiplicationTensor_rank_le_seven F) (63 * k)
    rw [pow_mul, pow_mul] at ht
    have hs : ((7 : ℕ) ^ 63) ^ k ≤ s ^ k :=
      Nat.pow_le_pow_left outer_rank_fits _
    rw [show b ^ k = (2 ^ 63) ^ k * q ^ k from mul_pow _ _ _]
    exact rank_square_of_batch (hbatch k) ht hs
  have hstep : ∀ᶠ k : ℕ in atTop, r ^ (6 * k) * p (6 * k) ≤ s ^ (25 * k) := by
    have hlt : (r : ℝ) ^ 6 < (s : ℝ) ^ 25 := by
      exact_mod_cast second_rank_fits
    filter_upwards [eventually_quadratic_mul_pow_le (a := (r : ℝ) ^ 6)
      (b := (s : ℝ) ^ 25) (by positivity) hlt d 6] with k hk
    rw [pow_mul, pow_mul, mul_comm]
    exact_mod_cast (by simpa only [p, Nat.cast_mul, pow_two] using hk :
      (p (6 * k) : ℝ) * ((r : ℝ) ^ 6) ^ k ≤ ((s : ℝ) ^ 25) ^ k)
  have hbound : ∀ᶠ k : ℕ in atTop,
      ((r ^ (25 * k) * p (25 * k) : ℕ) : ℝ) ≤
        ((B ^ k : ℕ) : ℝ) ^ ((249 : ℝ) / 100) := by
    have hlt : (r : ℝ) ^ 25 < (B : ℝ) ^ ((249 : ℝ) / 100) := by
      simpa only [B, b, r, q, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using final_rank_lt_rpow
    filter_upwards [eventually_quadratic_mul_pow_le (a := (r : ℝ) ^ 25)
      (by positivity) hlt d 25] with k hk
    have he : ((B ^ k : ℕ) : ℝ) ^ ((249 : ℝ) / 100) =
        ((B : ℝ) ^ ((249 : ℝ) / 100)) ^ k := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (B : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg B),
        mul_comm (k : ℝ), Real.rpow_mul (Nat.cast_nonneg B), Real.rpow_natCast]
    rw [he, Nat.cast_mul, Nat.cast_pow, pow_mul, mul_comm]
    simpa only [p, Nat.cast_mul, pow_two] using hk
  obtain ⟨k, ⟨hk, hsize⟩, hkpos⟩ := ((hstep.and hbound).and (eventually_ge_atTop 1)).exists
  refine ⟨B ^ k, r ^ (25 * k) * p (25 * k), ?_, ?_, hsize⟩
  · have hB : 2 ≤ B := by decide
    exact hB.trans (Nat.le_self_pow (by omega) _)
  · have he : B ^ k = b ^ (6 * k) * q ^ (25 * k) := by
      dsimp only [B]
      rw [mul_pow, pow_mul b, pow_mul q]
    rw [he]
    exact rank_square_of_batch (hbatch (25 * k)) (hfirst (6 * k)) hk

end Bound

/-- **Coppersmith–Winograd 1982 bound on the square exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.495548$.

Source: C15a [CW1982], Coppersmith--Winograd bound `2.495548`. -/
public theorem coppersmithWinograd1982Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((2495548 : ℝ) / 1000000)
    := by
  intro F _
  obtain ⟨n, r, hn, hr, hsize⟩ := exists_square_rank_bound F
  let R := max r (n * n)
  obtain ⟨terms, hterms⟩ := rank_iff_indexed.mp (hr.mono (le_max_left r (n * n)))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hR : (R : ℝ) ≤ (n : ℝ) ^ ((249 : ℝ) / 100) := by
    dsimp only [R]
    rw [Nat.cast_max, max_le_iff]
    refine ⟨hsize, ?_⟩
    rw [Nat.cast_mul, ← pow_two, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  apply le_trans ?_ (ENNReal.ofReal_le_ofReal (by norm_num :
    (249 : ℝ) / 100 ≤ 2495548 / 1000000))
  rw [squareMatrixMultiplicationCircuitExponent_def]
  apply rectangularCircuitExponent_le_of_admissible
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hbound⟩ :=
    DualMatrixMultiplicationBoundsWanted.bound_from_decomposition n n R 1 ((249 : ℝ) / 100) ε
      (by norm_num) (by norm_num) hε hn (le_max_right _ _) (le_max_right _ _) (by simp)
      hR terms hterms
  exact ⟨C, hC, 1, le_rfl, hbound⟩

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
