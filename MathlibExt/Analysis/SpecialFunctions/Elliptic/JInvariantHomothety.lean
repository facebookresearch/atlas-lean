/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.HomothetyClasses

/-!
# The $j$-invariant of homothetic lattices

The $j$-invariant `PeriodPair.jInvariant` of a lattice depends only on its homothety class
(`PeriodPair.jInvariant_eq_of_isHomothetic`). Hence the $j$-invariant
$j(\tau) = j([1, \tau])$ of the lattice $\mathbb{Z} + \mathbb{Z}\tau$, $\tau$ in the upper
half-plane, is invariant under $\mathrm{SL}_2(\mathbb{Z})$
(`PeriodPair.jInvariant_ofTau_smul`), in particular under $\tau \mapsto \tau + 1$ and
$\tau \mapsto -1/\tau$.

The source is Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT
OpenCourseWare, Fall 2025, Lecture 15, Theorem 15.5 (the forward implication), Theorem 15.8 and
Lemma 15.9 (the forward implication).
-/

@[expose] public section

set_option autoImplicit false

namespace PeriodPair

/-- **Homothetic lattices have the same $j$-invariant.** If the period pairs $L$ and $L'$ are
homothetic, that is $\Lambda' = c\Lambda$ for some $c \neq 0$ (`PeriodPair.IsHomothetic`), then
$j(L) = j(L')$. This is `PeriodPair.jInvariant_eq_of_lattice_eq_smul` for the relation
`PeriodPair.IsHomothetic`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare,
Fall 2025, Lecture 15, Theorem 15.5, p. 4: "Two lattices L and L′ are homothetic if and only if
j(L) = j(L′)" (this is the implication from homothetic to equal $j$-invariants; its proof uses
$g_2(\lambda L) = \lambda^{-4} g_2(L)$ and $g_3(\lambda L) = \lambda^{-6} g_3(L)$). -/
theorem jInvariant_eq_of_isHomothetic {L L' : PeriodPair} (h : L.IsHomothetic L') :
    L.jInvariant = L'.jInvariant := by
  obtain ⟨c, hc, hL⟩ := h
  exact (jInvariant_eq_of_lattice_eq_smul hc hL).symm

/-- **The $j$-invariant of a scaled period pair.** For $\alpha \in \mathbb{C}^\times$,
$j(\alpha L) = j(L)$.

Source: Sutherland, *18.783 Elliptic Curves*, Lecture 15, Theorem 15.5, p. 4. -/
theorem jInvariant_scale (L : PeriodPair) (α : ℂˣ) : (L.scale α).jInvariant = L.jInvariant :=
  (jInvariant_eq_of_isHomothetic ⟨α, α.ne_zero, lattice_scale L α⟩).symm

/-- **The $j$-function is invariant under the modular group.** For $\tau$ in the upper
half-plane and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, the lattices $[1, \gamma\tau]$ and
$[1, \tau]$ have the same $j$-invariant: $j(\gamma\tau) = j(\tau)$ for the $j$-function
$j(\tau) = j([1, \tau])$.

Source: Sutherland, *18.783 Elliptic Curves*, Lecture 15, Definition 15.7 and Lemma 15.9, p. 6:
"For any τ, τ′ ∈ H we have j(τ) = j(τ′) if and only if τ′ = γτ for some γ ∈ Γ" (this is the
implication from $\tau' = \gamma\tau$ to $j(\tau') = j(\tau)$); here it follows from
`PeriodPair.isHomothetic_ofTau_iff` and `PeriodPair.jInvariant_eq_of_isHomothetic`. -/
theorem jInvariant_ofTau_smul (τ : UpperHalfPlane) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (ofTau ((γ • τ : UpperHalfPlane) : ℂ) (γ • τ).im_pos.ne').jInvariant =
      (ofTau (τ : ℂ) τ.im_pos.ne').jInvariant :=
  (jInvariant_eq_of_isHomothetic ((isHomothetic_ofTau_iff τ (γ • τ)).mpr ⟨γ, rfl⟩)).symm

/-- **$j(\tau + 1) = j(\tau)$ and $j(-1/\tau) = j(\tau)$** for the $j$-function
$j(\tau) = j([1, \tau])$ on the upper half-plane.

Source: Sutherland, *18.783 Elliptic Curves*, Lecture 15, Theorem 15.8, p. 5: the $j$-function
"satisfies j(−1/τ) = j(τ) and j(τ + 1) = j(τ)" (the holomorphy part of that theorem is not
stated here). -/
theorem jInvariant_ofTau_T_and_S (τ : UpperHalfPlane) :
    (ofTau ((ModularGroup.T • τ : UpperHalfPlane) : ℂ)
        (ModularGroup.T • τ).im_pos.ne').jInvariant = (ofTau (τ : ℂ) τ.im_pos.ne').jInvariant ∧
      (ofTau ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)
        (ModularGroup.S • τ).im_pos.ne').jInvariant = (ofTau (τ : ℂ) τ.im_pos.ne').jInvariant :=
  ⟨jInvariant_ofTau_smul τ _, jInvariant_ofTau_smul τ _⟩

end PeriodPair
