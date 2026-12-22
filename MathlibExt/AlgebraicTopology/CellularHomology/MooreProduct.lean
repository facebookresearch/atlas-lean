/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
import MathlibExt.Algebra.Homology.CyclicModuleHomology
import MathlibExt.Algebra.Homology.TensorComponentProjection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# The torsion cycle in the product of two Moore cellular chain complexes

Use the ordinary three-cell complex of a circle with a disk attached by a map of degree $m$.
The order of the cells in each product degree is increasing degree of the first factor.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.B, Proposition 3B.1, printed p. 269, and Example 3B.4, p. 272.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits HomologicalComplex MonoidalCategory
open scoped TensorProduct

namespace ChainComplex.MooreProduct

universe u

variable {R : Type u} [CommRing R]

abbrev term (R : Type u) [CommRing R] : ℕ → ModuleCat.{u} R
  | 0 | 1 | 2 => ModuleCat.of R R
  | _ + 3 => ModuleCat.of R PUnit.{u + 1}

abbrev face (m : R) : (i : ℕ) → term R (i + 1) ⟶ term R i
  | 0 => 0
  | 1 => ModuleCat.ofHom (m • (LinearMap.id : R →ₗ[R] R))
  | _ + 2 => 0

/-- **The three-cell Moore chain complex.** For $m$ in a commutative ring $R$, take a
free rank-one $R$-module in each of degrees zero, one and two, and zero elsewhere. The only
possibly nonzero differential sends the generator in degree two to $m$ times the generator
in degree one. For a positive integer attaching degree these are the cellular chains of a
circle with a disk attached by a map of that degree, with coefficients in $R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.40, printed p. 143, and §3.B, Example 3B.4,
printed p. 272, for positive integral attaching degrees. The arbitrary scalar model is
derived here. -/
abbrev factor (m : R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (term R) (face m) (by
    rintro (_ | _ | k) <;> first | exact comp_zero | exact zero_comp)

abbrev gen (R : Type u) [CommRing R] : (i : ℕ) → term R i
  | 0 | 1 | 2 => (1 : R)
  | _ + 3 => 0

abbrev coeff (R : Type u) [CommRing R] : (i : ℕ) → term R i →ₗ[R] R
  | 0 | 1 | 2 => LinearMap.id
  | _ + 3 => 0

private lemma smul_gen (i : ℕ) (x : term R i) : coeff R i x • gen R i = x := by
  rcases i with _ | _ | _ | i
  all_goals first
    | change (x : R) * 1 = x; exact mul_one _
    | change (_ : PUnit.{u + 1}) = _; exact Subsingleton.elim _ _

private lemma coeff_gen {i : ℕ} (h : i ≤ 2) : coeff R i (gen R i) = 1 := by
  interval_cases i <;> rfl

abbrev product (m n : R) := HomologicalComplex.tensorObj (factor m) (factor n)

variable (m n : R)

/-- **The ordered product cell.** Over a commutative ring, the product of the $i$-cell
of the first three-cell Moore complex and the $j$-cell of the second is the image of their
unit pure tensor in total degree $i+j$. A factor of degree greater than two contributes zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for the nine integral product
cells. The scalar version is derived here. -/
def cell (i j k : ℕ) (h : i + j = k := by decide) : (product m n).X k :=
  ιTensorObj (factor m) (factor n) i j k h ((gen R i) ⊗ₜ[R] (gen R j))

abbrev width : ℕ → ℕ
  | 0 | 4 => 1
  | 1 | 3 => 2
  | 2 => 3
  | _ + 5 => 0

private lemma width_eq (k : ℕ) : width k = min 2 k + 1 - (k - 2) := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [width]
private abbrev row {k : ℕ} (a : Fin (width k)) := k - 2 + a.val
private abbrev col {k : ℕ} (a : Fin (width k)) := k - row a

private lemma bounds {k : ℕ} (a : Fin (width k)) : row a ≤ 2 ∧ col a ≤ 2 ∧ row a + col a = k := by
  have h := a.isLt; have := width_eq k; dsimp [row, col]; omega

private def readAt (p q k : ℕ) (h : p + q = k) : (product m n).X k ⟶ ModuleCat.of R R := by
  subst k
  exact tensorComponentProjection (factor m) (factor n) p q ≫ ModuleCat.ofHom
    ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map (coeff R p) (coeff R q)))

private lemma readAt_tmul (p q i j k : ℕ) (h : p + q = k) (e : i + j = k)
    (x : term R i) (y : term R j) :
    readAt m n p q k h (ιTensorObj (factor m) (factor n) i j k e (x ⊗ₜ[R] y)) =
      if i = p then coeff R i x * coeff R j y else 0 := by
  subst k
  change ((ιTensorObj (factor m) (factor n) i j (p + q) e ≫
    readAt m n p q (p + q) rfl).hom (x ⊗ₜ[R] y)) = _
  unfold readAt
  by_cases hi : i = p
  · subst i; obtain rfl := Nat.add_left_cancel e
    rw [← Category.assoc, tensorComponentProjection_ι, Category.id_comp, ite_eq_left rfl]
    rfl
  · rw [← Category.assoc, tensorComponentProjection_other _ _ _ _ _ _ e (.inl hi),
      zero_comp, ite_eq_right hi]; rfl

private abbrev read (k : ℕ) (a : Fin (width k)) := readAt m n (row a) (col a) k (bounds a).2.2

private lemma read_tmul (i j k : ℕ) (h : i + j = k) (a : Fin (width k))
    (x : term R i) (y : term R j) :
    read m n k a (ιTensorObj (factor m) (factor n) i j k h (x ⊗ₜ[R] y)) =
      if i = row a then coeff R i x * coeff R j y else 0 := readAt_tmul ..

private def encode (k : ℕ) : (product m n).X k →ₗ[R] (Fin (width k) → R) :=
  LinearMap.pi (fun a => (read m n k a).hom)

private def decode (k : ℕ) : (Fin (width k) → R) →ₗ[R] (product m n).X k :=
  Fintype.linearCombination R (fun a : Fin (width k) => cell m n (row a) (col a) k (bounds a).2.2)

private lemma decode_apply (k : ℕ) (x : Fin (width k) → R) : decode m n k x =
    ∑ a : Fin (width k), x a • cell m n (row a) (col a) k (bounds a).2.2 := rfl

private lemma encode_cell {i j k : ℕ} (h : i + j = k) (hi : i ≤ 2) (hj : j ≤ 2)
    (a : Fin (width k)) : encode m n k (cell m n i j k h) a = if i = row a then 1 else 0 := by
  change read m n k a _ = _
  exact (read_tmul m n i j k h a (gen R i) (gen R j)).trans (by
    simp [coeff_gen (R := R) hi, coeff_gen (R := R) hj])

private lemma encode_decode (k : ℕ) (v : Fin (width k) → R) :
    encode m n k (decode m n k v) = v := by
  ext a
  simp only [decode_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single a]
  · simp [encode_cell, (bounds a).1, (bounds a).2.1]
  · intro l _ hne
    rw [encode_cell _ _ _ (bounds l).1 (bounds l).2.1, ite_eq_right, smul_zero]
    exact fun e => hne (Fin.ext (Nat.add_left_cancel e))
  · simp

private lemma decode_encode_cell {i j k : ℕ} (h : i + j = k) :
    decode m n k (encode m n k (cell m n i j k h)) = cell m n i j k h := by
  by_cases hi : 2 < i
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    simp [cell, gen]
  by_cases hj : 2 < j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
    simp [cell, gen]
  let a : Fin (width k) := ⟨i - (k - 2), by rw [width_eq]; omega⟩
  have ea : row a = i := by dsimp [row, a]; omega
  have eb : col a = j := by dsimp [col]; rw [ea]; omega
  rw [decode_apply, Finset.sum_eq_single a]
  · rw [encode_cell _ _ h (by omega) (by omega), ite_eq_left ea.symm, one_smul]
    congr
  · intro l _ hl
    rw [encode_cell _ _ h (by omega) (by omega), ite_eq_right, zero_smul]
    exact fun e => hl (Fin.ext (Nat.add_left_cancel (e.symm.trans ea.symm)))
  · simp

private lemma decode_encode (k : ℕ) (x : (product m n).X k) :
    decode m n k (encode m n k x) = x := by
  let f : (product m n).X k ⟶ (product m n).X k :=
    ModuleCat.ofHom ((decode m n k).comp (encode m n k))
  suffices h : f = 𝟙 _ from ConcreteCategory.congr_hom h x
  apply mapBifunctor.hom_ext (F := curriedTensor (ModuleCat R)) (K₁ := factor m)
    (K₂ := factor n) (c := .down ℕ)
  intro i j hij
  apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro a b
  change decode m n k (encode m n k (ιTensorObj (factor m) (factor n) i j k hij (a ⊗ₜ[R] b))) = _
  rw [← smul_gen i a, ← smul_gen j b, TensorProduct.smul_tmul_smul]
  simp only [map_smul, Category.comp_id]
  exact congrArg (fun z => (coeff R i a * coeff R j b) • z) (decode_encode_cell m n hij)

/-- **Coordinates on the nine product cells.** The degree-$k$ part of the tensor product
of the two three-cell complexes over a commutative ring is free on the pairs $(i,j)$ with
$0\le i,j\le2$ and $i+j=k$, ordered by increasing $i$. A coordinate vector is assembled by
summing the corresponding multiples of the actual tensor cells.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for integral coefficients. The
formula over a commutative ring is derived here. -/
def coordinates (k : ℕ) : (product m n).X k ≃ₗ[R] (Fin (width k) → R) :=
  LinearEquiv.ofLinearMap (encode m n k) (decode m n k)
    (LinearMap.ext (encode_decode m n k)) (LinearMap.ext (decode_encode m n k))

lemma coordinates_cell {i j k : ℕ} (h : i + j = k) (hi : i ≤ 2) (hj : j ≤ 2)
    (a : Fin (width k)) : coordinates m n k (cell m n i j k h) a =
      if i = k - 2 + a.val then 1 else 0 := encode_cell m n h hi hj a

private lemma coord_cell_fun {i j k : ℕ} (h : i + j = k) :
    coordinates m n k (cell m n i j k h) = fun a => if i = k - 2 + a.val then 1 else 0 := by
  ext a
  by_cases hi : i ≤ 2
  · by_cases hj : j ≤ 2
    · exact coordinates_cell m n h hi hj a
    · have hab := bounds a
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      have neq : i ≠ row a := by omega
      simpa [cell, gen, row] using (show (0 : R) = (if i = row a then 1 else 0) by simp [neq])
  · have hab := bounds a
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    have neq : i + 3 ≠ row a := by omega
    simpa [cell, gen, row] using (show (0 : R) = (if i + 3 = row a then 1 else 0) by simp [neq])

private lemma cell_hom_ext {k : ℕ} {M : ModuleCat.{u} R} {f g : (product m n).X k ⟶ M}
    (eq : ∀ i j (h : i + j = k), i ≤ 2 → j ≤ 2 → f (cell m n i j k h) = g (cell m n i j k h)) :
    f = g := by
  apply ModuleCat.hom_ext; ext x
  rw [← decode_encode m n k x, decode_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro a _
  simp only [map_smul]
  exact congrArg (_ • ·) (eq _ _ (bounds a).2.2 (bounds a).1 (bounds a).2.1)

private lemma face_gen (i : ℕ) : (factor m).d (i + 1) i (gen R (i + 1)) =
    (if i = 1 then m else 0) • gen R i := by
  change ((ChainComplex.of.d (term R) (face m) (i + 1) i).hom _) = _
  rw [ChainComplex.of_d]; rcases i with _ | _ | i <;> simp [face, gen]

lemma cell_boundary (i j k : ℕ) (h : i + j = k + 1) :
    (product m n).d (k + 1) k (cell m n i j (k + 1) h) =
      (if hi : i = 2 then m • cell m n 1 j k (by omega) else 0) +
      (if hj : j = 2 then ((-1 : R)^i * n) • cell m n i 1 k (by omega) else 0) := by
  have eq := congrArg (fun f : (factor m).X i ⊗ (factor n).X j ⟶ (product m n).X k =>
    f.hom (gen R i ⊗ₜ[R] gen R j)) (ιTensorObj_comp_d_down_nat (factor m) (factor n) i j k h)
  calc
    _ = _ := eq
    _ = _ := by
      simp only [ModuleCat.hom_add, LinearMap.add_apply]
      congr 1
      · cases i with
        | zero => simp
        | succ i =>
          simp only [Nat.succ_ne_zero, dite_false, Nat.add_one_sub_one, ModuleCat.hom_comp,
            LinearMap.comp_apply, ModuleCat.hom_tensorHom, ModuleCat.hom_id]
          change (ιTensorObj (factor m) (factor n) i j k (by omega)).hom
            (((factor m).d (i + 1) i (gen R (i + 1))) ⊗ₜ[R] gen R j) = _
          rw [face_gen]
          by_cases hh : i = 1
          · subst i
            simp only [cell, ↓reduceDIte, ↓reduceIte]
            rw [← TensorProduct.smul_tmul', map_smul]
          · simp [hh, show i + 1 ≠ 2 by omega]
      · cases j with
        | zero => simp
        | succ j =>
          simp only [Nat.succ_ne_zero, dite_false, Nat.add_one_sub_one, ModuleCat.hom_zsmul,
            LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
            ModuleCat.hom_tensorHom, ModuleCat.hom_id]
          change ((-1 : ℤ)^i) • (ιTensorObj (factor m) (factor n) i j k (by omega)).hom
            ((gen R i) ⊗ₜ[R] ((factor n).d (j + 1) j (gen R (j + 1)))) = _
          rw [face_gen]
          by_cases hh : j = 1
          · subst j
            simp only [cell, ↓reduceDIte, ↓reduceIte]
            rw [TensorProduct.tmul_smul, map_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
              Int.cast_neg, Int.cast_one]
            exact (mul_smul _ _ _).symm
          · simp [hh, show j + 1 ≠ 2 by omega]

abbrev V (k : ℕ) := Fin (width k) → R

@[expose]
def matrix : (k : ℕ) → (V (R := R) (k + 1)) →ₗ[R] V (R := R) k
  | 0 => 0
  | 1 => LinearMap.pi ![n • LinearMap.proj 0, m • LinearMap.proj 2]
  | 2 => LinearMap.pi ![0, m • LinearMap.proj 1 - n • LinearMap.proj 0, 0]
  | 3 => LinearMap.pi ![m • LinearMap.proj 0, n • LinearMap.proj 0]
  | _ + 4 => 0

private lemma coord_d (k : ℕ) : (product m n).d (k + 1) k ≫ (coordinates m n k).toModuleIso.hom =
    (coordinates m n (k + 1)).toModuleIso.hom ≫ ModuleCat.ofHom (matrix m n k) := by
  apply cell_hom_ext; intro i j hij hi hj
  change coordinates m n k ((product m n).d (k + 1) k (cell m n i j (k + 1) hij)) =
    matrix m n k (coordinates m n (k + 1) (cell m n i j (k + 1) hij))
  rw [cell_boundary, coord_cell_fun]
  interval_cases i <;> interval_cases j <;>
    first | omega | obtain rfl : k = _ := Nat.succ.inj hij.symm
  all_goals
    -- Use the coordinate formula before reducing the finite index types.
    simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceDIte, OfNat.one_ne_ofNat,
      one_pow, even_two, Even.neg_pow, pow_one, neg_one_mul, zero_add, add_zero, one_mul,
      map_zero, neg_smul, map_neg, map_smul, map_add]
    repeat' erw [coord_cell_fun]
    ext a; fin_cases a <;> simp [matrix, smul_eq_mul]

lemma matrix_sq (k : ℕ) : (matrix m n k).comp (matrix m n (k + 1)) = 0 := by
  apply LinearMap.ext; intro v; ext a
  rcases k with _ | _ | _ | _ | k <;> first
    | (simp [matrix]; done)
    | (fin_cases a <;> simp [matrix])
  ring

abbrev coordinateComplex := ChainComplex.of (fun k => ModuleCat.of R (V (R := R) k))
  (fun k => ModuleCat.ofHom (matrix m n k)) (fun k => ModuleCat.hom_ext (matrix_sq m n k))

/-- **The product differential in cell coordinates.** For scalar face degrees $m,n$ in a
commutative ring, use the three-cell factors with boundary from degree two to degree one
given by multiplication by the corresponding scalar. In the tensor product order the cells by
increasing degree of the first factor. The degree-two boundary takes $(a,b,c)$ to $(na,mc)$;
the degree-three boundary takes $(x,y)$ to $(0,my-nx,0)$; the degree-four boundary takes
$s$ to $(ms,ns)$. All other boundaries are zero. These matrices give a chain isomorphism
in the specified coordinates, not merely a count of cells.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Proposition 3B.1, printed p. 269, and Example 3B.4, printed
p. 272, for integral cells and signs. The scalar form over a commutative ring is derived here. -/
def modelIso : product m n ≅ coordinateComplex m n := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k => (coordinates m n k).toModuleIso) ?_
  intro i j hij
  obtain rfl : j + 1 = i := hij
  simpa [coordinateComplex] using (coord_d m n j).symm

lemma modelIso_hom_f (k : ℕ) : (modelIso m n).hom.f k = (coordinates m n k).toModuleIso.hom := by
  unfold modelIso; rfl

lemma coordinates_boundary (k : ℕ) (x : (product m n).X (k + 1)) :
    coordinates m n k ((product m n).d (k + 1) k x) =
      matrix m n k (coordinates m n (k + 1) x) := ConcreteCategory.congr_hom (coord_d m n k) x

@[expose]
def outgoing : (k : ℕ) → (V (R := R) k) →ₗ[R] V (R := R) (k - 1)
  | 0 => 0
  | k + 1 => matrix m n k

abbrev cycleModule (k : ℕ) := (outgoing m n k).ker

abbrev rowComplex (k : ℕ) := ShortComplex.moduleCatMk (matrix m n k) (outgoing m n k) (by
  cases k with
  | zero => exact LinearMap.zero_comp _
  | succ k => exact matrix_sq m n k)

private lemma coord_out (k : ℕ) (x : (product m n).X k) :
    coordinates m n (k - 1) ((product m n).d k (k - 1) x) =
      outgoing m n k (coordinates m n k x) := by
  cases k with
  | zero => rw [(product m n).shape 0 0 (by decide)]; exact map_zero _
  | succ k => exact coordinates_boundary m n k x

private lemma assembled_d (k : ℕ) (v : cycleModule m n k) :
    (product m n).d k (k - 1) ((coordinates m n k).symm v.val) = 0 := by
  apply (coordinates m n (k - 1)).injective
  change coordinates _ _ _ ((product m n).d k (k - 1) _) = _
  rw [coord_out, LinearEquiv.apply_symm_apply, map_zero]; exact v.property

private lemma next_eq (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by cases k <;> simp

lemma assembled_cycle (k : ℕ) (v : cycleModule m n k) :
    ((product m n).sc k).g ((coordinates m n k).symm v.val) = 0 := by
  change (product m n).d k ((ComplexShape.down ℕ).next k) _ = 0
  rw [next_eq]; exact assembled_d m n k v

private abbrev assemble (k : ℕ) :=
  (coordinates m n k).symm.toLinearMap.comp (outgoing m n k).ker.subtype

/-- **Class of a product cycle in cell coordinates.** A vector in the kernel of the outgoing
cellular matrix determines a class in the homology of the tensor complex, by assembling the
product cells with those coefficients and taking the resulting cycle modulo boundaries.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for integral cycles in this
cell model. The coordinate map with general scalar coefficients is derived here. -/
def classOf (k : ℕ) : cycleModule m n k →ₗ[R] (product m n).homology k :=
  (product m n).moduleCatHomologyClass (n := k) (m := k - 1) (next_eq k)
    (assemble m n k) (assembled_d m n k)

/-- **The cell coordinates give the class of the actual tensor cycle.** In the product of
the two three-cell complexes, let $z$ be a tensor chain killed by the outgoing differential.
Its class under the ordinary cycle-to-homology projection equals the class of its vector of
product-cell coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.B, Example 3B.4, printed p. 272, for the use of product-cell
representatives. The comparison for arbitrary scalar coefficients is derived here. -/
theorem native_class (k : ℕ) (z : (product m n).X k) (hz : ((product m n).sc k).g z = 0)
    (v : cycleModule m n k) (hv : coordinates m n k z = v.val) :
    (product m n).moduleCatCycleClass k z hz = classOf m n k v := by
  change (product m n).homologyπ k _ = _
  rw [classOf, moduleCatHomologyClass_apply]
  congr 1
  apply (product m n).moduleCat_iCycles_injective k
  rw [iCycles_moduleCatCyclesMk]
  exact ((product m n).moduleCat_iCycles_cyclesMk k z hz).trans
    ((coordinates m n k).eq_symm_apply.mpr hv)

lemma classOf_surjective (k : ℕ) : Function.Surjective (classOf m n k) := by
  apply (product m n).moduleCatHomologyClass_surjective (next_eq k)
    (assemble m n k) (assembled_d m n k)
  intro x hx
  exact ⟨⟨coordinates m n k x, by rw [LinearMap.mem_ker, ← coord_out, hx, map_zero]⟩,
    (coordinates m n k).symm_apply_apply x⟩

lemma classOf_eq_zero (k : ℕ) (v : cycleModule m n k) : classOf m n k v = 0 ↔
    ∃ y : V (R := R) (k + 1), matrix m n k y = v.val := by
  rw [classOf, moduleCatHomologyClass_eq_zero_iff (p := k + 1) _ _ _ _ (by simp)]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨coordinates _ _ _ y, (coordinates_boundary m n k y).symm.trans
      ((congrArg (coordinates m n k) hy).trans ((coordinates m n k).apply_symm_apply _))⟩
  · rintro ⟨y, hy⟩
    use (coordinates m n (k + 1)).symm y; apply (coordinates m n k).injective
    rw [coordinates_boundary, LinearEquiv.apply_symm_apply, hy]
    exact ((coordinates m n k).apply_symm_apply _).symm

private lemma classifier_ker {k : ℕ} {H : Type u} [AddCommGroup H] [Module R H]
    (f : cycleModule m n k →ₗ[R] H)
    (hk : ∀ v, f v = 0 ↔ ∃ y : V (R := R) (k + 1), matrix m n k y = v.val) :
    (classOf m n k).ker = f.ker :=
  Submodule.ext fun x ↦ (classOf_eq_zero m n k x).trans (hk x).symm

def classify {k : ℕ} {H : Type u} [AddCommGroup H] [Module R H] (f : cycleModule m n k →ₗ[R] H)
    (hs : Function.Surjective f)
    (hk : ∀ v, f v = 0 ↔ ∃ y : V (R := R) (k + 1), matrix m n k y = v.val) :
    (product m n).homology k ≃ₗ[R] H :=
  ((classOf m n k).quotKerEquivOfSurjective (classOf_surjective m n k)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (classifier_ker m n f hk)).trans
      (f.quotKerEquivOfSurjective hs))

lemma classify_classOf {k : ℕ} {H : Type u} [AddCommGroup H] [Module R H]
    (f : cycleModule m n k →ₗ[R] H) (hs hk) (v : cycleModule m n k) :
    classify m n f hs hk (classOf m n k v) = f v := by
  simp [classify, LinearMap.quotKerEquivOfSurjective_symm_apply]

end ChainComplex.MooreProduct
