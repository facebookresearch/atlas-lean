/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The three-dimensional Euclidean Clifford algebra and Hamilton’s quaternions -/

@[expose] public section
noncomputable section
namespace CliffordAlgebra

open Matrix

private abbrev H := Quaternion ℝ
private abbrev Q₃ := QuadraticMap.weightedSumSquares ℝ (1 : Fin 3 → ℝ)
private abbrev C₃ := CliffordAlgebra Q₃
private abbrev e (j : Fin 3) := ι Q₃ (Pi.single j 1)
private abbrev a := e 1 * e 2
private abbrev b := e 2 * e 0
private abbrev c := e 0 * e 1
private abbrev vol := c * e 2
private abbrev qi : H := ⟨0, 1, 0, 0⟩
private abbrev qj : H := ⟨0, 0, 1, 0⟩
private abbrev qk : H := ⟨0, 0, 0, 1⟩
private abbrev mat := Matrix (Fin 2) (Fin 2) H

-- Represent u + vω by a quaternion matrix, where the central symbol ω squares to -1.
private def pack (u v : H) : mat := !![u, -v; v, u]

private lemma pack_mul (s t u v : H) :
    pack s t * pack u v = pack (s * u - t * v) (s * v + t * u) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [pack, Matrix.mul_apply, Fin.sum_univ_two] <;> abel

private lemma pack_add (s t u v : H) : pack s t + pack u v = pack (s + u) (t + v) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [pack]; abel

private lemma pack_smul (r : ℝ) (u v : H) : r • pack u v = pack (r • u) (r • v) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [pack]

private lemma pack_one : (1 : mat) = pack 1 0 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [pack]

private lemma pack_scalar (r : ℝ) : algebraMap ℝ mat r = pack r 0 := by
  rw [Algebra.algebraMap_eq_smul_one, pack_one, pack_smul]; simp [Algebra.smul_def]

private abbrev pureQ (v : Fin 3 → ℝ) : H := ⟨0, v 0, v 1, v 2⟩
private def vectorRep : (Fin 3 → ℝ) →ₗ[ℝ] mat where
  toFun v := pack 0 (pureQ v)
  map_add' v w := by rw [pack_add]; congr 1 <;> ext <;> simp [pureQ]
  map_smul' r v := by rw [pack_smul]; congr 1 <;> ext <;> simp [pureQ]

private lemma vectorRep_sq (v : Fin 3 → ℝ) :
    vectorRep v * vectorRep v = algebraMap ℝ mat (Q₃ v) := by
  change pack 0 (pureQ v) * pack 0 (pureQ v) = _; rw [pack_mul, pack_scalar]
  congr 1 <;> ext <;> simp [pureQ, Q₃, Fin.sum_univ_three] <;> ring

private def qrep : C₃ →ₐ[ℝ] mat := lift Q₃ ⟨vectorRep, vectorRep_sq⟩
private lemma rep_vec (v : Fin 3 → ℝ) : qrep (ι Q₃ v) = pack 0 (pureQ v) := lift_ι_apply ..

private lemma table :
    qrep (e 0) = pack 0 qi ∧ qrep (e 1) = pack 0 qj ∧ qrep (e 2) = pack 0 qk ∧
    qrep a = pack (-qi) 0 ∧ qrep b = pack (-qj) 0 ∧ qrep c = pack (-qk) 0 ∧
    qrep vol = pack 0 1 := by
  have h0 : qrep (e 0) = pack 0 qi := by rw [rep_vec]; rfl
  have h1 : qrep (e 1) = pack 0 qj := by rw [rep_vec]; rfl
  have h2 : qrep (e 2) = pack 0 qk := by rw [rep_vec]; rfl
  refine ⟨h0, h1, h2, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, b, c, vol, map_mul, h0, h1, h2, pack_mul, zero_mul, mul_zero,
      zero_sub, add_zero] <;>
    congr 1 <;> ext <;> norm_num [qi, qj, qk]

private def evenPart (u : H) : C₃ := u.re • 1 + (-u.imI) • a + (-u.imJ) • b + (-u.imK) • c
private def oddPart (v : H) : C₃ := v.re • vol + v.imI • e 0 + v.imJ • e 1 + v.imK • e 2

private lemma rep_evenPart (u : H) : qrep (evenPart u) = pack u 0 := by
  obtain ⟨-, -, -, ha, hb, hc, -⟩ := table
  simp only [evenPart, map_add, map_smul, map_one]
  rw [ha, hb, hc, pack_one]
  simp only [pack_smul]
  simp only [pack_add, smul_zero, add_zero, neg_smul, smul_neg, neg_neg]
  congr 1; ext <;> simp [qi, qj, qk]

private lemma rep_oddPart (v : H) : qrep (oddPart v) = pack 0 v := by
  obtain ⟨h0, h1, h2, -, -, -, hv⟩ := table
  simp only [oddPart, map_add, map_smul, hv, h0, h1, h2, pack_smul, pack_add, smul_zero, add_zero]
  congr 1; ext <;> simp [qi, qj, qk]

private def parts : C₃ →ₗ[ℝ] H × H where
  toFun x := (qrep x 0 0, qrep x 1 0)
  map_add' x y := by simp
  map_smul' r x := by simp

private lemma parts_reconstruct (u v : H) : parts (evenPart u + oddPart v) = (u, v) := by
  change ((qrep _) 0 0, (qrep _) 1 0) = _
  simp [map_add, rep_evenPart, rep_oddPart, pack]

private lemma dim_cl3 : Module.finrank ℝ C₃ = 8 := by
  let bas := (Module.finBasis ℝ (Fin 3 → ℝ)).ExteriorAlgebra.map (equivExterior Q₃).symm
  rw [Module.finrank_eq_card_basis bas]; simp

private lemma parts_inj : Function.Injective parts := by
  let : FiniteDimensional ℝ C₃ := .of_finrank_pos (dim_cl3 ▸ by decide)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := parts) ?_).mpr
  · rintro ⟨u, v⟩; exact ⟨_, parts_reconstruct u v⟩
  · rw [dim_cl3, Module.finrank_prod]; norm_num [H, Quaternion.finrank_eq_four]

private lemma qrep_inj : Function.Injective qrep := fun _ _ h => parts_inj (congrArg
  (fun M : mat => (M 0 0, M 1 0)) h)

private lemma reconstruct (x : C₃) : evenPart (parts x).1 + oddPart (parts x).2 = x :=
  parts_inj (parts_reconstruct ..)

private lemma rep_parts (x : C₃) : qrep x = pack (parts x).1 (parts x).2 := by
  calc
    _ = qrep (evenPart (parts x).1 + oddPart (parts x).2) := congrArg qrep (reconstruct x).symm
    _ = _ := by rw [map_add, rep_evenPart, rep_oddPart, pack_add]; simp

private lemma even_mem_span (U : Submodule ℝ C₃) (h1 : 1 ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) (u : H) : evenPart u ∈ U := by
  exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ h1) (U.smul_mem _ ha))
    (U.smul_mem _ hb)) (U.smul_mem _ hc)

private def evenHom : H →ₐ[ℝ] C₃ := by
  let f : H →ₗ[ℝ] C₃ :=
    { toFun := evenPart
      map_add' := fun x y => by
        apply qrep_inj
        rw [map_add, rep_evenPart, rep_evenPart, rep_evenPart, pack_add, add_zero]
      map_smul' := fun r x => by
        apply qrep_inj
        change qrep (evenPart (r • x)) = qrep (r • evenPart x)
        rw [map_smul, rep_evenPart, rep_evenPart, pack_smul, smul_zero] }
  apply AlgHom.ofLinearMap f
  · apply qrep_inj; change qrep (evenPart 1) = qrep 1
    rw [rep_evenPart, map_one, pack_one]
  · intro x y; apply qrep_inj
    change qrep (evenPart (x * y)) = qrep (evenPart x * evenPart y)
    rw [map_mul, rep_evenPart, rep_evenPart, rep_evenPart, pack_mul]; simp

private lemma evenPart_even (u : H) : evenPart u ∈ even Q₃ :=
  even_mem_span (even Q₃).toSubmodule (even Q₃).one_mem (ι_mul_ι_mem_evenOdd_zero Q₃ _ _)
    (ι_mul_ι_mem_evenOdd_zero Q₃ _ _) (ι_mul_ι_mem_evenOdd_zero Q₃ _ _) u

-- The image of every even element is quaternion scalar-diagonal. Use the even induction
-- principle: scalars are diagonal, and left multiplication by two vectors preserves this form.
private lemma diagonal_of_even (x : even Q₃) : ∃ u : H, qrep x = pack u 0 := by
  apply even_induction Q₃ (motive := fun z _ => ∃ u : H, qrep z = pack u 0) _ _ _ x.val x.property
  · intro r; exact ⟨r, (qrep.commutes _).trans (pack_scalar _)⟩
  · rintro z w _ _ ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨u + v, by rw [map_add, hu, hv, pack_add, add_zero]⟩
  · rintro v w z _ ⟨u, hu⟩; refine ⟨-(pureQ v * pureQ w) * u, ?_⟩
    simp only [map_mul, rep_vec, hu, pack_mul, zero_mul, mul_zero, zero_sub, sub_zero, add_zero]

private def quatEquiv : H ≃ₐ[ℝ] even Q₃ :=
  AlgEquiv.ofBijective (evenHom.codRestrict (even Q₃) evenPart_even) ⟨fun u v h => by
    have he : qrep (evenPart u) = qrep (evenPart v) := congrArg (fun z : even Q₃ => qrep z.val) h
    rw [rep_evenPart, rep_evenPart] at he; exact congrArg (fun M : mat => M 0 0) he,
    fun x => by
      obtain ⟨u, hu⟩ := diagonal_of_even x
      exact ⟨u, Subtype.ext (qrep_inj ((rep_evenPart u).trans hu.symm))⟩⟩

private abbrev blades : Fin 8 → C₃ := ![1, e 0, e 1, e 2, c, a, b, vol]
private abbrev evenBlades : Fin 4 → C₃ := ![1, a, b, c]

private lemma basis_blades : ∃ B : Module.Basis (Fin 8) ℝ C₃, ⇑B = blades := by
  let U := Submodule.span ℝ (Set.range blades)
  have hm (i : Fin 8) : blades i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  have htop : ⊤ ≤ U := by
    intro x _; rw [← reconstruct x]; apply U.add_mem
    · exact even_mem_span U (hm 0) (hm 5) (hm 6) (hm 4) _
    · exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ (hm 7)) (U.smul_mem _ (hm 1)))
        (U.smul_mem _ (hm 2))) (U.smul_mem _ (hm 3))
  exact ⟨basisOfTopLeSpanOfCardEqFinrank blades htop (by simp [dim_cl3]),
    coe_basisOfTopLeSpanOfCardEqFinrank ..⟩

private lemma even_span_blades :
    (even Q₃).toSubmodule = Submodule.span ℝ (Set.range evenBlades) := by
  let U := Submodule.span ℝ (Set.range evenBlades)
  have hm (i : Fin 4) : evenBlades i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu⟩ := quatEquiv.surjective ⟨x, hx⟩
    have he : evenPart u = x := congrArg Subtype.val hu
    exact he ▸ even_mem_span U (hm 0) (hm 1) (hm 2) (hm 3) u
  · apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
    fin_cases i <;> first | exact (even Q₃).one_mem | exact ι_mul_ι_mem_evenOdd_zero Q₃ _ _

private lemma vol_center : vol ∈ Subalgebra.center ℝ C₃ := by
  apply Subalgebra.mem_center_iff.mpr; intro x; apply qrep_inj
  rw [map_mul qrep x vol, map_mul qrep vol x, table.2.2.2.2.2.2, rep_parts x,
    pack_mul, pack_mul]; simp

private lemma vol_sq : vol * vol = -1 := by
  apply qrep_inj; rw [map_mul, table.2.2.2.2.2.2, pack_mul, map_neg, map_one, pack_one]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [pack]

private lemma quat_real {v : H} (hi : qi * v = v * qi) (hj : qj * v = v * qj) : v = v.re := by
  have h₁ := congrArg (fun z : H => z.imJ) hi
  have h₂ := congrArg (fun z : H => z.imK) hi
  have h₃ := congrArg (fun z : H => z.imK) hj
  simp [qi, qj] at h₁ h₂ h₃
  ext <;> simp <;> linarith only [h₁, h₂, h₃]

private def centerEquiv : ℂ ≃ₐ[ℝ] Subalgebra.center ℝ C₃ := by
  let W : Subalgebra.center ℝ C₃ := ⟨vol, vol_center⟩
  have hW : W * W = -1 := Subtype.ext vol_sq
  let f := Complex.liftAux W hW
  apply AlgEquiv.ofBijective f; refine ⟨f.injective, ?_⟩
  intro x
  let u := (parts x.val).1
  let v := (parts x.val).2
  have hu (q : H) : q * u = u * q ∧ q * v = v * q := by
    have he := congrArg qrep ((Subalgebra.mem_center_iff.mp x.property) (evenPart q))
    rw [map_mul, map_mul, rep_evenPart, rep_parts x.val, pack_mul, pack_mul] at he
    simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add] at he
    exact ⟨congrArg (fun M : mat => M 0 0) he, congrArg (fun M : mat => M 1 0) he⟩
  have h₁ := quat_real (hu qi).1 (hu qj).1
  have h₂ := quat_real (hu qi).2 (hu qj).2
  refine ⟨⟨u.re, v.re⟩, Subtype.ext (qrep_inj ?_)⟩
  change qrep (algebraMap ℝ C₃ u.re + v.re • vol) = _
  rw [map_add, map_smul, AlgHom.commutes, pack_scalar, table.2.2.2.2.2.2, pack_smul, pack_add]
  rw [rep_parts x.val]; change _ = pack u v
  simp [Algebra.smul_def, h₁.symm, h₂.symm]

private lemma frame_sq (i : Fin 3) : e i ^ 2 = 1 := by
  rw [sq, ι_sq_scalar]; fin_cases i <;> norm_num [Q₃, Pi.single_apply, Fin.sum_univ_three]

private lemma frame_anticomm {i j : Fin 3} (h : i ≠ j) : e i * e j = -(e j * e i) := by
  apply ι_mul_ι_comm_of_isOrtho
  change Q₃ (Pi.single i 1 + Pi.single j 1) = Q₃ (Pi.single i 1) + Q₃ (Pi.single j 1)
  fin_cases i <;> fin_cases j <;> norm_num [Q₃, Fin.sum_univ_three, Pi.single_apply] at *

private lemma reverse_evenPart (q : H) : reverse (evenPart q) = evenPart (star q) := by
  have hr (i j : Fin 3) (hne : i ≠ j) : reverse (e i * e j) = -(e i * e j) := by
    rw [reverse.map_mul, reverse_ι, reverse_ι]; exact frame_anticomm hne.symm
  have ha : reverse a = -a := hr 1 2 (by decide)
  have hb : reverse b = -b := hr 2 0 (by decide)
  have hc : reverse c = -c := hr 0 1 (by decide)
  simp only [evenPart, map_add, map_smul, reverse.map_one]
  rw [ha, hb, hc]
  simp only [smul_neg, neg_smul, neg_neg, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]

private lemma quat_norm (q : H) : evenPart q * reverse (evenPart q) =
    algebraMap ℝ C₃ (‖q‖ ^ 2) := by
  rw [reverse_evenPart]
  change evenHom q * evenHom (star q) = _
  rw [← map_mul, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  exact evenHom.commutes _

private lemma bivector_products : a ^ 2 = -1 ∧ b ^ 2 = -1 ∧ c ^ 2 = -1 ∧
    a * b = -c ∧ b * c = -a ∧ c * a = -b ∧ a * b * c = 1 := by
  obtain ⟨-, -, -, ha, hb, hc, -⟩ := table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply qrep_inj <;>
    simp only [sq, ↓ha, ↓hb, ↓hc, map_mul, map_neg, map_one, pack_one, pack_mul] <;>
    apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    ext <;> norm_num [pack, qi, qj, qk]

/-- **Quaternions inside the Euclidean Clifford algebra in dimension three.** Let $e_1,e_2,e_3$
be the standard orthonormal generators of the real Clifford algebra with $e_r^2=1$. Distinct
generators anticommute. Write $e_{rs}=e_re_s$ and $I=e_1e_2e_3$. The eight elements
$1,e_1,e_2,e_3,e_{12},e_{23},e_{31},I$ form a real basis. The center is the copy of $\mathbb C$
whose imaginary unit is $I$, and $I^2=-1$.

The even subalgebra is the real span of $1,e_{23},e_{31},e_{12}$. Its three displayed bivectors
square to $-1$, the product of each consecutive pair in cyclic order is the negative of the third,
and $e_{23}e_{31}e_{12}=1$. There is a real algebra isomorphism from Hamilton's quaternions to
the even subalgebra taking $i,j,k$ to $-e_{23},-e_{31},-e_{12}$ respectively. Quaternion
conjugation corresponds to Clifford reversion: if $x$ is the image of $q$, then $x\tilde{x}$
is the real scalar $\|q\|^2$.

Source: C. Doran and A. Lasenby, *Geometric Algebra for Physicists*, Cambridge University Press,
2003, §1.4, (1.23)–(1.28), pp. 9–10 of the
[excerpt](https://assets.cambridge.org/97805214/80222/excerpt/9780521480222_excerpt.pdf),
for Hamilton's multiplication, conjugation and norm conventions. The Clifford basis, center,
oriented even-algebra isomorphism, and compatibility with reversion are derived here. -/
theorem euclideanThree_even_quaternion :
    let Q := QuadraticMap.weightedSumSquares ℝ (1 : Fin 3 → ℝ)
    let e := fun i : Fin 3 => ι Q (Pi.single i 1)
    let a := e 1 * e 2
    let b := e 2 * e 0
    let c := e 0 * e 1
    let w := c * e 2
    let A := CliffordAlgebra Q
    (∀ i, e i ^ 2 = 1) ∧ (∀ i j, i ≠ j → e i * e j = -(e j * e i)) ∧
      Module.finrank ℝ A = 8 ∧
      (∃ B : Module.Basis (Fin 8) ℝ A, ⇑B = ![1, e 0, e 1, e 2, c, a, b, w]) ∧
      (even Q).toSubmodule = Submodule.span ℝ (Set.range (![1, a, b, c] : Fin 4 → A)) ∧
      w ∈ Subalgebra.center ℝ A ∧ w ^ 2 = -1 ∧
      (∃ Z : ℂ ≃ₐ[ℝ] Subalgebra.center ℝ A, ∀ z, (Z z).val = algebraMap ℝ A z.re + z.im • w) ∧
      a ^ 2 = -1 ∧ b ^ 2 = -1 ∧ c ^ 2 = -1 ∧ a * b = -c ∧ b * c = -a ∧ c * a = -b ∧
      a * b * c = 1 ∧ ∃ H : Quaternion ℝ ≃ₐ[ℝ] even Q,
        (H ⟨0, 1, 0, 0⟩).val = -a ∧ (H ⟨0, 0, 1, 0⟩).val = -b ∧ (H ⟨0, 0, 0, 1⟩).val = -c ∧
        ∀ x, reverse (H x).val = (H (star x)).val ∧
          (H x).val * reverse (H x).val = algebraMap ℝ A (‖x‖ ^ 2) := by
  dsimp only
  obtain ⟨ha, hb, hc, hab, hbc, hca, habc⟩ := bivector_products
  refine ⟨frame_sq, fun _ _ h => frame_anticomm h, dim_cl3, basis_blades, even_span_blades,
    vol_center, by simpa only [sq] using vol_sq, ⟨centerEquiv, fun _ => rfl⟩,
    ha, hb, hc, hab, hbc, hca, habc, quatEquiv, ?_, ?_, ?_,
    fun q => ⟨reverse_evenPart q, quat_norm q⟩⟩
  · change evenPart qi = -a; simp [evenPart]
  · change evenPart qj = -b; simp [evenPart]
  · change evenPart qk = -c; simp [evenPart]

end CliffordAlgebra
