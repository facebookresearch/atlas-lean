/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CongruenceSubgroup

/-- **The double coset operator $[\Gamma \alpha \Gamma]_2$ on weight-two cusp forms.**
Let $N$ be a positive integer, $\Gamma$ a group of level $N$ (a subgroup of
$\mathrm{SL}_2(\mathbb{Z})$ with $\Gamma_1(N) \le \Gamma \le \Gamma_0(N)$), and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with $\det \alpha > 0$. The double coset operator is the
$\mathbb{C}$-linear map
$$S_2(\Gamma) \to S_2(\Gamma), \qquad
f \mapsto f \mid [\Gamma \alpha \Gamma]_2 = \sum_\nu f \mid_2 \alpha_\nu$$
for any finite disjoint decomposition $\Gamma \alpha \Gamma = \bigsqcup_\nu \Gamma \alpha_\nu$
into right cosets. Here $S_2(\Gamma)$ is `CuspForm` of weight $2$ for the image of $\Gamma$ in
$\mathrm{GL}_2(\mathbb{R})$, the double coset is viewed in $\mathrm{GL}_2(\mathbb{Q})$ via
`Matrix.SpecialLinearGroup.mapGL`, and $\mid_2$ is Mathlib's weight-$2$ slash action applied to
the image in $\mathrm{GL}_2(\mathbb{R})$; for $\det > 0$ it is
$(f \mid_2 \beta)(z) = \det(\beta)\,(c z + d)^{-2} f(\beta z)$, Shimura's $[\beta]_2$.
The subtype quantifies over all finite disjoint decompositions, so the sum is independent of
the representatives.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*,
J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 and §2, p. 527;
J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter I, §5, p. 83;
*Modular Forms* (UB/UAB, spring 2024), §4, Proposition 4.2. -/
public def_wanted doubleCosetOperatorWeightTwo
    (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (α : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hN : 0 < N) (hΓ1 : Gamma1 N ≤ Γ) (hΓ0 : Γ ≤ Gamma0 N)
    (hα : 0 < (Matrix.GeneralLinearGroup.det α : ℚ)) :
    { T : CuspForm ↑Γ 2 →ₗ[ℂ] CuspForm ↑Γ 2 //
      ∀ (f : CuspForm ↑Γ 2) (t : Finset (Matrix.GeneralLinearGroup (Fin 2) ℚ)),
        let H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
          Γ.map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ)
        ((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {α} *
          (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) =
          ⋃ a ∈ t, (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a}) →
        (∀ a ∈ t, ∀ a' ∈ t,
          Set.Nonempty (((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a}) ∩
            ((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a'})) → a = a') →
        ⇑(T f) = ∑ a ∈ t, ⇑f ∣[(2 : ℤ)] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) a) }

end CongruenceSubgroup
