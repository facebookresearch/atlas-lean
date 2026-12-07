/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.GroupTheory.Index

/-!
# The first minimum of a sublattice of finite index

For $\mathbb{Z}$-submodules $L_1 \subseteq L_2$ of a real normed space with $L_1 \ne 0$ and
finite index $d = [L_2 : L_1]$, the first minima satisfy

$$\lambda(L_2) \le \lambda(L_1) \le d\, \lambda(L_2).$$

The first inequality holds because every nonzero vector of $L_1$ lies in $L_2$; the second because
$d\, x \in L_1$ for every $x \in L_2$. Applied to the period lattices of an isogeny of complex
abelian varieties, for the norm of the Riemann form, these are the two inequalities of Lemme 3.4
of Gaudron and Rémond's *Théorème des périodes et degrés minimaux d'isogénies*.

* `ZLattice.firstMinimum_le_relIndex_mul_firstMinimum`: both inequalities.
-/

@[expose] public section

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The set whose infimum is the first minimum is bounded below by `0`.
omit [NormedSpace ℝ E] in
private lemma bddBelow_norm_image (L : Submodule ℤ E) :
    BddBelow ((fun x : E ↦ ‖x‖) '' {x | x ∈ L ∧ x ≠ 0}) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x⟩

/-- **The first minimum of a sublattice of finite index** (Gaudron and Rémond, Lemme 3.4, lattice
form). Let $E$ be a real normed space and $L_1 \subseteq L_2$ two $\mathbb{Z}$-submodules of $E$
with $L_1 \ne 0$, such that $L_1$ has finite index $d = [L_2 : L_1]$ in $L_2$. Let $\lambda(L)$
be the first minimum, the infimum of the norms of the nonzero vectors of $L$. Then

$$\lambda(L_2) \le \lambda(L_1) \le d\, \lambda(L_2).$$

The first inequality holds because the nonzero vectors of $L_1$ are nonzero vectors of $L_2$. For
the second, $d\, x$ lies in $L_1$ for every $x \in L_2$, since the quotient $L_2 / L_1$ has order
$d$, and $d\, x \ne 0$ when $x \ne 0$; so $\lambda(L_1) \le d\, |x|$ for every nonzero $x \in L_2$.

In Gaudron and Rémond's proof, $L_2$ is the period lattice $\Omega_B$ of a complex abelian
variety $B$, $L_1 = df(\Omega_A)$ is the image of the period lattice of $A$ under the tangent map
of an isogeny $f \colon A \to B$, of index $\deg f$, and the norm is that of the Riemann form of
a polarization $L$ of $B$; the two inequalities are then
$\rho(B, L) \le \rho(A, f^* L) \le (\deg f)\, \rho(B, L)$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, Lemme 3.4 and its proof, p. 9. -/
theorem firstMinimum_le_relIndex_mul_firstMinimum {L₁ L₂ : Submodule ℤ E} (h : L₁ ≤ L₂)
    (h₁ : L₁ ≠ ⊥) (hd : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≠ 0) :
    firstMinimum L₂ ≤ firstMinimum L₁ ∧
      firstMinimum L₁ ≤ (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) * firstMinimum L₂ := by
  set d := L₁.toAddSubgroup.relIndex L₂.toAddSubgroup
  have hne₁ : ((fun x : E ↦ ‖x‖) '' {x | x ∈ L₁ ∧ x ≠ 0}).Nonempty := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L₁).mp h₁
    exact ⟨_, x, ⟨hx, hx0⟩, rfl⟩
  refine ⟨csInf_le_csInf (bddBelow_norm_image L₂) hne₁ ?_, ?_⟩
  · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨x, ⟨h hx, hx0⟩, rfl⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  -- `λ(L₁) / d` is a lower bound for the norms of the nonzero vectors of `L₂`.
  have hlow : firstMinimum L₁ / d ≤ firstMinimum L₂ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L₁).mp h₁
    refine le_csInf ⟨_, x, ⟨h hx, hx0⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    have hdy : d • y ∈ L₁ := by
      have := AddSubgroup.nsmul_relIndex_mem L₁.toAddSubgroup (K := L₂.toAddSubgroup) hy
      exact this
    have hcast : d • y = (d : ℝ) • y := (Nat.cast_smul_eq_nsmul ℝ d y).symm
    have hdy0 : d • y ≠ 0 := by
      rw [hcast]
      exact smul_ne_zero hd0.ne' hy0
    have hle : firstMinimum L₁ ≤ ‖d • y‖ :=
      csInf_le (bddBelow_norm_image L₁) ⟨_, ⟨hdy, hdy0⟩, rfl⟩
    rw [hcast, norm_smul, Real.norm_natCast] at hle
    rw [div_le_iff₀ hd0]
    linarith
  rwa [div_le_iff₀ hd0, mul_comm] at hlow

end ZLattice
