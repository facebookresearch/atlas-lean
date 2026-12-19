/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Critical integers for a mixed tensor of symmetric powers
-/

namespace CriticalSymmetricCube
open Finset
private def h (i j : ℕ) : ℕ :=
  11 * i + j

private def crit (e : ℕ) (k : ℤ) : Prop :=
  (¬∃ i ≤ 3, ∃ j ≤ e, 2 * h i j = 33 + e) ∧
    ∀ i ≤ 3, ∀ j ≤ e, 2 * h i j < 33 + e → (h i j : ℤ) < k ∧ k ≤ 33 + (e : ℤ) - h i j

private def law (e : ℕ) (k : ℤ) : Prop :=
  (e ≤ 10 ∧ 12 + (e : ℤ) ≤ k ∧ k ≤ 22) ∨ (12 ≤ e ∧ e % 2 = 0 ∧ 2 * k = 34 + (e : ℤ))

private lemma mirror (e i j : ℕ) (hi : i ≤ 3) (hj : j ≤ e) :
    h (3 - i) (e - j) + h i j = 33 + e ∧ 3 - i ≠ i := by unfold h; omega

private lemma classification (e : ℕ) (k : ℤ) : crit e k ↔ law e k := by
  unfold crit h law
  constructor
  · rintro ⟨n, lower⟩; by_cases small : e ≤ 10
    · have c := lower 1 (by decide) e le_rfl (by omega); left; omega
    · by_cases even : e % 2 = 0
      · have c := lower 1 (by decide) ((e + 10) / 2) (by omega) (by omega); right; omega
      · exact (n ⟨1, by decide, (e + 11) / 2, by omega, by omega⟩).elim
  · rintro (⟨s, l, u⟩ | ⟨s, r, h⟩)
    · constructor
      · rintro ⟨i, hi, j, hj, a⟩; omega
      · intro i hi j hj a; omega
    · constructor
      · rintro ⟨i, hi, j, hj, a⟩; omega
      · intro i hi j hj a; omega

private instance instCriticalLawDecidable (e : ℕ) (k : ℤ) : Decidable (law e k) := by
  unfold law; infer_instance

private lemma cnt :
    (∑ e ∈ range 41, ((Icc (-1 : ℤ) 45).filter fun k => law e k).card) = 81 := by
  unfold law; decide +kernel

/--
**Critical integers for a tensor of modular and elliptic symmetric powers.**
Let $M$ be the weight-eleven motive of the modular discriminant $\Delta$, and let
$H=H^1(E)$ for an elliptic curve $E$ over $\mathbf Q$, for example $y^2=x^3-x$.
Use Hodge indices $0,11$ for $M$ and $0,1$ for $H$, each of multiplicity one;
complex conjugation exchanges the two basis types in each factor. For
$\operatorname{Sym}^3 M\otimes\operatorname{Sym}^e H$, the critical integers are exactly
$$\begin{cases}
\{k:12+e\le k\le22\},&0\le e\le10,\\
\varnothing,&e\ge11\text{ odd},\\
\{(34+e)/2\},&e\ge12\text{ even}.
\end{cases}$$
There are $81$ choices of exponent and critical integer in total for $0\le e\le40$.

Use the archimedean criterion: for each first Hodge index $a$ less than half the
weight $w$, both gamma factors are regular precisely when $a<k\le w-a$.
A middle Hodge space with both conjugation signs excludes every integer.
Here $w=33+e$, and the monomials have first index $11i+j$ with
$0\le i\le3$ and $0\le j\le e$. Conjugation takes the monomial with exponents
$i,j$ to the one with exponents $3-i,e-j$. Since $3-i\ne i$, each conjugate
orbit in the middle contributes both signs. This computation does not assert
rationality or nonvanishing of any special value.

Source: posed as exercises in R. Harron, [p-adic L-functions: the known and unknown](https://swc-math.github.io/aws/2018/2018HarronProblems.pdf#page=19),
Problems 4.1–4.2, pp. 18–19, Arizona Winter School 2018. The notes give the
criterion and the tensor rule. The mixed symmetric-power formula is derived here. -/
public theorem critical_integers_for_the_symmetric_cube_of_delta_tensor_elliptic_powers :
    let H (i j : ℕ) : ℕ := 11 * i + j
    let C (e : ℕ) (k : ℤ) : Prop :=
      (¬∃ i ≤ 3, ∃ j ≤ e, 2 * H i j = 33 + e) ∧
        ∀ i ≤ 3, ∀ j ≤ e, 2 * H i j < 33 + e → (H i j : ℤ) < k ∧ k ≤ 33 + (e : ℤ) - H i j
    (∀ e i j : ℕ, i ≤ 3 → j ≤ e → H (3 - i) (e - j) + H i j = 33 + e ∧ 3 - i ≠ i) ∧
      (∀ e : ℕ,
          ∀ k : ℤ,
            C e k ↔
              (e ≤ 10 ∧ 12 + (e : ℤ) ≤ k ∧ k ≤ 22) ∨
                (12 ≤ e ∧ e % 2 = 0 ∧ 2 * k = 34 + (e : ℤ))) ∧
        (∀ e ≤ 40, ∀ k : ℤ, C e k → k ∈ Icc (-1 : ℤ) 45) ∧
          (let decC (e : ℕ) (k : ℤ) : Decidable (C e k) := Classical.propDecidable _
          (∑ e ∈ range 41, (@Finset.filter ℤ (C e) (decC e) (Icc (-1 : ℤ) 45)).card) = 81) := by
  intro H C; refine ⟨mirror, classification, ?_, ?_⟩
  · intro e he k hk; change crit e k at hk; rw [classification] at hk; unfold law at hk
    rw [mem_Icc]; omega
  · convert cnt using 1; apply sum_congr rfl; intro e _; apply congrArg Finset.card
    ext k
    simp only [mem_filter]
    exact and_congr_right (fun _ => classification e k)

end CriticalSymmetricCube
