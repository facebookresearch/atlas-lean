/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryRows
public import MathlibExt.Algebra.Homology.ZeroDifferentialBoundaryFunctor

/-!
# Actual edges and missing edges in the outgoing boundary row

At a missing shape edge the differential and its boundary factorization
are zero. That factorization is epi exactly when its target boundary object
is zero. Short exactness also requires the original cycle inclusion to
span the source degree object, equivalently that its actual outgoing
differential is zero. These are characterizations of the original maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.KernelBoundary

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I}

/-- **Boundary factor at a missing edge.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. If the shape does not permit $i\to j$, the differential
factor $b_{ij}:K_i\to B_j(K)$ is zero.

Source: derived here. -/
@[simp]
theorem toBoundary_eq_zero_of_not_rel (K : HomologicalComplex C c) (i j : I)
    (hij : ¬ c.Rel i j) : toBoundary K i j = 0 := by
  apply (cancel_mono (inclusion K j)).1
  rw [toBoundary_inclusion, CategoryTheory.Limits.zero_comp]
  exact K.shape i j hij

/-- **Invertible cycle inclusion.** Let $\mathcal C$ be an abelian category, let $c$ be a complex
shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object
of a complex $K$ of shape $c$. The cycle inclusion $Z_i(K)\to K_i$ is invertible exactly when
the differential from $i$ to its native successor is zero.

Source: derived here. -/
theorem isIso_iCycles_iff_outgoing_zero (K : HomologicalComplex C c) (i : I) :
    IsIso (K.iCycles i) ↔ K.d i (c.next i) = 0 := by
  constructor
  · intro h
    letI := h
    exact zero_of_epi_comp (K.iCycles i) (K.iCycles_d i (c.next i))
  · intro h
    exact K.isIso_iCycles i (c.next i) rfl h

/-- **Epimorphic boundary factor criterion.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. The differential factor $b_{ij}:K_i\to B_j(K)$ is epic
exactly when the shape permits $i\to j$ or $B_j(K)$ is zero.

Source: derived here. -/
theorem toBoundary_epi_iff (K : HomologicalComplex C c) (i j : I) :
    Epi (toBoundary K i j) ↔ c.Rel i j ∨ IsZero (K.boundaries j) := by
  classical
  constructor
  · intro h
    by_cases hij : c.Rel i j
    · exact Or.inl hij
    · letI := h
      exact Or.inr (IsZero.of_epi_eq_zero (toBoundary K i j)
        (toBoundary_eq_zero_of_not_rel K i j hij))
  · rintro (hij | hzero)
    · exact toBoundary_epi K i j (c.prev_eq' hij)
    · exact hzero.epi (toBoundary K i j)

/-- **Short exact row at a missing edge.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. If the shape does not permit $i\to j$, then $0\to
Z_i(K)\to K_i\to B_j(K)\to0$ is short exact exactly when the native outgoing differential at $i$
is zero and $B_j(K)$ is zero.

Source: derived here. -/
theorem outgoingRow_shortExact_iff_of_not_rel (K : HomologicalComplex C c) (i j : I)
    (hij : ¬ c.Rel i j) :
    (outgoingRow K i j).ShortExact ↔
      K.d i (c.next i) = 0 ∧ IsZero (K.boundaries j) := by
  let S := outgoingRow K i j
  have hg : S.g = 0 := toBoundary_eq_zero_of_not_rel K i j hij
  constructor
  · intro hS
    have hcycles : Epi (K.iCycles i) := (S.exact_iff_epi hg).mp hS.exact
    letI := hcycles
    have hd := zero_of_epi_comp (K.iCycles i) (K.iCycles_d i (c.next i))
    letI : Epi (toBoundary K i j) := hS.epi_g
    exact ⟨hd, IsZero.of_epi_eq_zero (toBoundary K i j)
      (toBoundary_eq_zero_of_not_rel K i j hij)⟩
  · rintro ⟨hd, hzero⟩
    letI : IsIso (K.iCycles i) := K.isIso_iCycles i (c.next i) rfl hd
    exact
      { exact := (S.exact_iff_epi hg).mpr (by change Epi (K.iCycles i); infer_instance)
        mono_f := by change Mono (K.iCycles i); infer_instance
        epi_g := hzero.epi S.g }

/-- **Short exact row criterion.** Let $\mathcal C$ be an abelian category, let $c$ be a complex
shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object
of a complex $K$ of shape $c$. The row $0\to Z_i(K)\to K_i\to B_j(K)\to0$ is short exact exactly
when the shape permits $i\to j$, or both the native outgoing differential at $i$ and $B_j(K)$
are zero.

Source: derived here. -/
theorem outgoingRow_shortExact_iff (K : HomologicalComplex C c) (i j : I) :
    (outgoingRow K i j).ShortExact ↔
      c.Rel i j ∨ (K.d i (c.next i) = 0 ∧ IsZero (K.boundaries j)) := by
  classical
  by_cases hij : c.Rel i j
  · exact ⟨fun _ => Or.inl hij, fun _ => outgoingRow_shortExact_of_rel K i j hij⟩
  · rw [outgoingRow_shortExact_iff_of_not_rel K i j hij]
    exact ⟨Or.inr, fun h => h.elim (fun h' => False.elim (hij h')) id⟩

/-- **Short exact rows for zero differentials.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. If every differential of $K$ is zero, the row
$0\to Z_i(K)\to K_i\to B_j(K)\to0$ is short exact for every $i,j$.

Source: derived here. -/
theorem outgoingRow_shortExact_of_zero_differentials (K : HomologicalComplex C c)
    (hK : ∀ i j, K.d i j = 0) (i j : I) : (outgoingRow K i j).ShortExact := by
  apply (outgoingRow_shortExact_iff K i j).mpr
  right
  let Z : HomologicalComplex.ZeroDifferential.Complexes C c := ⟨K, hK⟩
  exact ⟨hK i (c.next i),
    HomologicalComplex.ZeroDifferential.boundaryObject_isZero C c j Z⟩

end HomologicalComplex.KernelBoundary
