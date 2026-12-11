/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # The electromagnetic bivector in real spacetime algebra

Time is the first, positive-square basis vector. Electric and magnetic coordinates use
spatial vectors multiplied on the right by the time vector, and the components of the Faraday
tensor have both indices lowered.
-/

@[expose] public section

noncomputable section

namespace CliffordAlgebra
namespace Faraday

open Matrix

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

private abbrev V := Fin 4 → ℝ
private abbrev Q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : V)
private abbrev Cl := CliffordAlgebra Q
private abbrev b (i : Fin 4) : V := Pi.single i 1
private abbrev g (i : Fin 4) : Cl := ι Q (b i)
private abbrev vol (γ : Fin 4 → Cl) := γ 0 * γ 1 * γ 2 * γ 3
private abbrev relative (γ : Fin 4 → Cl) (x : Fin 3 → ℝ) := ∑ i, x i • (γ i.succ * γ 0)
private abbrev field (γ : Fin 4 → Cl) (E B : Fin 3 → ℝ) := relative γ E + vol γ * relative γ B
private abbrev coeff (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, E 0, E 1, E 2; -E 0, 0, -B 2, B 1; -E 1, B 2, 0, -B 0; -E 2, -B 1, B 0, 0]

private lemma sq_g (i : Fin 4) : g i * g i = if i = 0 then 1 else -1 := by
  rw [ι_sq_scalar]
  fin_cases i <;> norm_num [Q, b, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
    Pi.single_apply]

private lemma ortho {i j : Fin 4} (h : i ≠ j) : Q.IsOrtho (b i) (b j) := by
  change Q (b i + b j) = Q (b i) + Q (b j)
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [Q, b,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, Pi.single_apply]

private lemma gs {i j : Fin 4} (h : j < i) : g i * g j = -(g j * g i) :=
  ι_mul_ι_comm_of_isOrtho (ortho h.ne')

private lemma gs_tail {i j : Fin 4} (h : j < i) (x : Cl) :
    g i * (g j * x) = -(g j * (g i * x)) := ι_mul_ι_mul_of_isOrtho x (ortho h.ne')

private lemma sq_tail (i : Fin 4) (x : Cl) : g i * (g i * x) = if i = 0 then x else -x := by
  rw [← mul_assoc, sq_g]; split <;> simp

-- Put products of individual frame vectors into increasing index order.
local macro "frame_simp" : tactic => `(tactic|
  simp (disch := decide) only [show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    Fin.reduceFinMk, Fin.isValue, mul_assoc, gs_tail, sq_tail, gs, sq_g, ite_eq_left rfl,
    ite_eq_right (by decide : (1 : Fin 4) ≠ 0), ite_eq_right (by decide : (2 : Fin 4) ≠ 0),
    ite_eq_right (by decide : (3 : Fin 4) ≠ 0), neg_mul, mul_neg, neg_neg,
    ↓reduceIte, mul_one, one_mul, neg_one_mul, mul_neg_one])

private lemma vol_anti (i : Fin 4) : vol g * g i = -(g i * vol g) := by
  fin_cases i <;> dsimp only [vol] <;> frame_simp

private lemma vol_twist (x : Cl) : vol g * x = involute x * vol g := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
    have he : v = ∑ i, v i • b i := by ext j; simp [b, Pi.single_apply, Finset.sum_apply]
    rw [involute_ι, he, map_sum, Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [vol_anti]
  | add x y hx hy => simp [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

private lemma vol_times_rel (B : Fin 3 → ℝ) : vol g * relative g B =
    -(B 0 • (g 2 * g 3)) - B 1 • (g 3 * g 1) - B 2 • (g 1 * g 2) := by
  simp only [vol, relative, Fin.sum_univ_three, mul_add, mul_smul_comm]
  frame_simp
  module

private lemma field_sq (E B : Fin 3 → ℝ) : (field g E B) ^ 2 =
    (E ⬝ᵥ E - B ⬝ᵥ B) • (1 : Cl) + (2 * (E ⬝ᵥ B)) • vol g := by
  simp only [field, vol_times_rel]
  simp only [relative, dotProduct, Fin.sum_univ_three, sq, vol,
    add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
  frame_simp
  module

private lemma observer_split (E B : Fin 3 → ℝ) :
    relative g E = (1 / 2 : ℝ) • (field g E B - g 0 * field g E B * g 0) ∧
    vol g * relative g B = (1 / 2 : ℝ) • (field g E B + g 0 * field g E B * g 0) := by
  simp only [field, vol_times_rel]
  simp only [relative, Fin.sum_univ_three, add_mul, mul_add, sub_mul,
    mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
  constructor <;> frame_simp <;> module

private lemma metric (i j : Fin 4) : Q.associated (b i) (b j) =
    if i = j then (if i = 0 then 1 else -1) else 0 := by
  by_cases h : i = j
  · subst j; rw [QuadraticMap.associated_eq_self_apply]
    fin_cases i <;> norm_num [Q, b, Fin.sum_univ_four, Pi.single_apply]
  · rw [ite_eq_right h]; exact (Q.associated_isOrtho).2 (ortho h)

private lemma grade_pair {i j : Fin 4} (h : i ≠ j) :
    equivExterior Q (g i * g j) ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ (M := V))) ^ 2 := by
  change changeForm changeForm.associated_neg_proof _ ∈ _
  rw [changeForm_ι_mul_ι]
  have ho : (-Q).associated (b i) (b j) = 0 := by
    simp [QuadraticMap.associated, metric, h]
  rw [ho, map_zero, sub_zero, sq]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

private lemma field_grade (E B : Fin 3 → ℝ) :
    equivExterior Q (field g E B) ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ (M := V))) ^ 2 := by
  simp only [field, vol_times_rel]
  simp only [relative, Fin.sum_univ_three, map_add, map_sub, map_smul,
    map_neg]
  repeat first | exact grade_pair (by decide) | apply Submodule.add_mem | apply Submodule.sub_mem
               | apply Submodule.neg_mem | apply Submodule.smul_mem

private lemma contract_pair (i j : Fin 4) (d : Module.Dual ℝ V) :
    contractRight (g i * g j) d = d (b j) • g i - d (b i) • g j := by
  rw [contractRight_mul_ι, contractRight_ι, Algebra.smul_def]
  simp [Algebra.smul_def]

private lemma components (E B : Fin 3 → ℝ) (μ ν : Fin 4) :
    contractRight (contractRight (field g E B) (Q.associated (b ν))) (Q.associated (b μ)) =
      algebraMap ℝ Cl (coeff E B μ ν) := by
  simp only [field, vol_times_rel]
  simp only [relative, Fin.sum_univ_three, map_add, map_neg, map_sub,
    map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    contract_pair, contractRight_ι, metric]
  fin_cases μ <;> fin_cases ν <;>
    norm_num [coeff, Algebra.algebraMap_eq_smul_one]

-- The six field coordinates form a subspace containing every commutator of two vectors.
private def fieldSpace : Submodule ℝ Cl where
  carrier := {x | ∃ E B, x = field g E B}
  zero_mem' := ⟨0, 0, by simp [field, relative]⟩
  add_mem' := by
    rintro x y ⟨E, B, rfl⟩ ⟨E', B', rfl⟩
    refine ⟨E + E', B + B', ?_⟩
    simp only [field, relative, Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add]; abel
  smul_mem' := by
    rintro c x ⟨E, B, rfl⟩
    refine ⟨c • E, c • B, ?_⟩
    simp only [field, relative, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      smul_add, mul_smul_comm]

private lemma frame_comm_mem (i j : Fin 4) : g i * g j - g j * g i ∈ fieldSpace := by
  have e (k : Fin 3) : g k.succ * g 0 ∈ fieldSpace :=
    ⟨Pi.single k 1, 0, by simp [field, relative, Pi.single_apply, Finset.sum_ite_eq']⟩
  have m (k : Fin 3) : vol g * (g k.succ * g 0) ∈ fieldSpace :=
    ⟨0, Pi.single k 1, by simp [field, relative, Pi.single_apply, Finset.sum_ite_eq']⟩
  have e₁ := e 0; have e₂ := e 1; have e₃ := e 2
  have m₁ := m 0; have m₂ := m 1; have m₃ := m 2
  dsimp only [vol] at m₁ m₂ m₃
  revert e₁ e₂ e₃ m₁ m₂ m₃
  frame_simp
  intro e₁ e₂ e₃ m₁ m₂ m₃
  fin_cases i <;> fin_cases j <;> frame_simp <;>
    first | solve | simp | apply fieldSpace.sub_mem <;> simp_all only [Submodule.neg_mem_iff]

private lemma vector_comm_mem (u v : V) : ι Q u * ι Q v - ι Q v * ι Q u ∈ fieldSpace := by
  have rep (u : V) : ι Q u = ∑ i, u i • g i := by
    have hu : u = ∑ i, u i • b i := by ext j; simp [b, Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [hu, map_sum]; simp only [map_smul]
  rw [rep u, rep v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun i j ↦ (v i * u j) • (g j * g i)), ← Finset.sum_sub_distrib]
  refine fieldSpace.sum_mem fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine fieldSpace.sum_mem fun j _ ↦ ?_
  simpa only [smul_sub, mul_comm (v j) (u i)] using
    fieldSpace.smul_mem (u i * v j) (frame_comm_mem i j)

private lemma rotor_covariance (R : spinGroup Q) (E B : Fin 3 → ℝ) :
    let T := fun x : Cl ↦ (R : Cl) * x * reverse (R : Cl)
    T (field g E B) = field (fun i ↦ T (g i)) E B ∧ (T (field g E B)) ^ 2 = (field g E B) ^ 2 ∧
      T (field g E B) ∈ fieldSpace := by
  have hrev : reverse (R : Cl) = star (R : Cl) := by
    rw [star_def, spinGroup.involute_eq R.property]
  have h₁ : (R : Cl) * reverse (R : Cl) = 1 := hrev ▸ spinGroup.coe_mul_star_self R
  have h₂ : reverse (R : Cl) * (R : Cl) = 1 := hrev ▸ spinGroup.coe_star_mul_self R
  let T : Cl →ₐ[ℝ] Cl :=
    { toFun := fun x ↦ (R : Cl) * x * reverse (R : Cl)
      map_zero' := by simp
      map_one' := by simpa using h₁
      map_add' := by intros; simp only [add_mul, mul_add]
      map_mul' := by intros; simp only [mul_assoc, ← mul_assoc (reverse (R : Cl)) (R : Cl),
        h₂, one_mul]
      commutes' := fun x ↦ by rw [← Algebra.commutes, mul_assoc, h₁, mul_one] }
  have hvol : T (vol g) = vol g := by
    change (R : Cl) * vol g * reverse (R : Cl) = _
    rw [← spinGroup.involute_eq R.property, ← vol_twist, spinGroup.involute_eq R.property,
      mul_assoc, h₁, mul_one]
  have hvec (i : Fin 4) : T (g i) ∈ LinearMap.range (ι Q) := by
    have h := spinGroup.conjAct_smul_ι_mem_range_ι (x := spinGroup.toUnits R) R.property (b i)
    change (R : Cl) * g i * (↑(R⁻¹) : Cl) ∈ _ at h
    change (R : Cl) * g i * reverse (R : Cl) ∈ _
    rwa [hrev]
  have hpair {i j : Fin 4} (hij : i ≠ j) : T (g i * g j) ∈ fieldSpace := by
    obtain ⟨u, hu⟩ := hvec i
    obtain ⟨v, hv⟩ := hvec j
    have hswap : g j * g i = -(g i * g j) := ι_mul_ι_comm_of_isOrtho (ortho hij.symm)
    have he : g i * g j = (1 / 2 : ℝ) • (g i * g j - g j * g i) := by rw [hswap]; module
    rw [he, map_smul, map_sub, map_mul, map_mul, ← hu, ← hv]
    exact fieldSpace.smul_mem _ (vector_comm_mem u v)
  change T (field g E B) = field (fun i ↦ T (g i)) E B ∧ (T (field g E B)) ^ 2 = _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [field, relative, vol, map_add, map_mul, map_sum, map_smul]
  · rw [← map_pow, field_sq, map_add, map_smul, map_one, map_smul, hvol]
  · change T (field g E B) ∈ fieldSpace
    simp only [field, vol_times_rel]
    simp only [relative, Fin.sum_univ_three, map_add, map_sub, map_smul, map_neg]
    repeat first | exact hpair (by decide) | apply Submodule.add_mem | apply Submodule.sub_mem
                 | apply Submodule.neg_mem | apply Submodule.smul_mem

private lemma scalar_pseudo_injective (a b c d : ℝ)
    (h : a • (1 : Cl) + b • vol g = c • (1 : Cl) + d • vol g) : a = c ∧ b = d := by
  have hI : vol g * vol g = -1 := by dsimp only [vol]; frame_simp
  have hz : (a - c) • (1 : Cl) + (b - d) • vol g = 0 := by
    rw [sub_smul, sub_smul]; linear_combination (norm := module) h
  have hs : ((a - c) ^ 2 + (b - d) ^ 2) • (1 : Cl) = 0 := calc
    _ = ((a - c) • (1 : Cl) + (b - d) • vol g) * ((a - c) • (1 : Cl) - (b - d) • vol g) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hI]
      module
    _ = 0 := by rw [hz, zero_mul]
  rw [← Algebra.algebraMap_eq_smul_one, map_eq_zero] at hs
  constructor <;> nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]

/-- **Electromagnetic bivector in spacetime algebra.**
For electric and magnetic coordinates $E,B$ in the inertial frame $(\gamma_0,\ldots,\gamma_3)$
with signature $(+,-,-,-)$, the Faraday bivector is $F=\mathbf E+I\mathbf B$. Here
$\mathbf X=\sum_k X_k\gamma_k\gamma_0$ and $I=\gamma_0\gamma_1\gamma_2\gamma_3$.

Source: J. Dressel, K. Y. Bliokh and F. Nori, *Spacetime algebra as a powerful tool for
electromagnetism*, Physics Reports 589 (2015), 1–71, §5.1, (5.2), p. 52 of arXiv:1411.5002v3
(https://arxiv.org/pdf/1411.5002v3), in natural units. -/
def electromagneticBivector (E B : Fin 3 → ℝ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)) :=
  let q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
  let γ (i : Fin 4) := ι q (Pi.single i 1)
  let relative (X : Fin 3 → ℝ) := ∑ i, X i • (γ i.succ * γ 0)
  relative E + γ 0 * γ 1 * γ 2 * γ 3 * relative B

/-- **Observer split, tensor components and Lorentz invariants of the Faraday bivector.**
The electromagnetic bivector $F$ is of grade two. Contracting first with $\gamma_\nu$ and then
with $\gamma_\mu$ gives the covariant electromagnetic tensor $F_{\mu\nu}$. Its diagonal entries
are zero; its six independent entries are $F_{01}=E_1$, $F_{02}=E_2$, $F_{03}=E_3$,
$F_{12}=-B_3$, $F_{23}=-B_1$ and $F_{31}=-B_2$, with $F_{\nu\mu}=-F_{\mu\nu}$.
The time-conjugation parts $(F-\gamma_0F\gamma_0)/2$ and $(F+\gamma_0F\gamma_0)/2$ recover
$\mathbf E$ and $I\mathbf B$. The square is $F^2=(|E|^2-|B|^2)+2(E\cdot B)I$.
For a rotor $R$, put $T(x)=Rx\widetilde R$. Constructing the field with the same coordinates
in the transformed frame gives $T(F)$, and $T(F)^2=F^2$. Electric and magnetic coordinates
$E',B'$ of $T(F)$ exist in the original frame; any such pair satisfies
$|E'|^2-|B'|^2=|E|^2-|B|^2$ and $E'\cdot B'=E\cdot B$.

Source: J. Dressel, K. Y. Bliokh and F. Nori, *Spacetime algebra as a powerful tool for
electromagnetism*, Physics Reports 589 (2015), 1–71, arXiv:1411.5002v3
(https://arxiv.org/pdf/1411.5002v3): (3.21)–(3.22), p. 29 (components), (3.42), p. 36 and
(5.2), p. 52 (observer split), (3.55)–(3.59), pp. 42–43 (rotations and boosts), and
(5.14)–(5.16), pp. 56–57 (square and invariants).
The joint frame identity for any rotor and the displayed lowered signs are derived here. -/
theorem electromagneticBivector_spec (E B : Fin 3 → ℝ) :
    let q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
    let γ (i : Fin 4) := ι q (Pi.single i 1)
    let I := γ 0 * γ 1 * γ 2 * γ 3
    let relative (γ' : Fin 4 → CliffordAlgebra q) (x : Fin 3 → ℝ) := ∑ i, x i • (γ' i.succ * γ' 0)
    let F := electromagneticBivector E B
    let lower (i : Fin 4) := q.associated (Pi.single i 1)
    let C : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, E 0, E 1, E 2; -E 0, 0, -B 2, B 1; -E 1, B 2, 0, -B 0; -E 2, -B 1, B 0, 0]
    equivExterior q F ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ (M := Fin 4 → ℝ))) ^ 2 ∧
    (∀ μ ν, contractRight (contractRight F (lower ν)) (lower μ) =
      algebraMap ℝ (CliffordAlgebra q) (C μ ν)) ∧
    relative γ E = (1 / 2 : ℝ) • (F - γ 0 * F * γ 0) ∧
    I * relative γ B = (1 / 2 : ℝ) • (F + γ 0 * F * γ 0) ∧
    F ^ 2 = (E ⬝ᵥ E - B ⬝ᵥ B) • (1 : CliffordAlgebra q) + (2 * (E ⬝ᵥ B)) • I ∧
    ∀ R : spinGroup q, let T := fun x : CliffordAlgebra q ↦ ↑R * x * reverse (R : CliffordAlgebra q)
      T F = relative (T ∘ γ) E + T (γ 0) * T (γ 1) * T (γ 2) * T (γ 3) * relative (T ∘ γ) B ∧
        (T F) ^ 2 = F ^ 2 ∧ (∃ E' B', T F = electromagneticBivector E' B') ∧
        ∀ E' B', T F = electromagneticBivector E' B' →
          E' ⬝ᵥ E' - B' ⬝ᵥ B' = E ⬝ᵥ E - B ⬝ᵥ B ∧ E' ⬝ᵥ B' = E ⬝ᵥ B := by
  refine ⟨field_grade E B, components E B, (observer_split E B).1, (observer_split E B).2,
    field_sq E B, fun R ↦ ?_⟩
  obtain ⟨hcov, hsq, hEB⟩ := rotor_covariance R E B
  refine ⟨hcov, hsq, hEB, fun E' B' he ↦ ?_⟩
  change (R : Cl) * field g E B * reverse (R : Cl) = field g E' B' at he
  dsimp only at hsq
  rw [he, field_sq, field_sq] at hsq
  have hh := scalar_pseudo_injective _ _ _ _ hsq
  exact ⟨hh.1, by linarith [hh.2]⟩

end Faraday
end CliffordAlgebra
