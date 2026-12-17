/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Invariants

/-!
# Fixed-point submodules and normal quotient actions over arbitrary rings

For a ring $R$, a group $G$ and an $R$-linear representation $\rho$ on $V$,
the actual fixed-point submodule is $\bigcap_g\ker(\rho(g)-1)$. A normal subgroup
$N\trianglelefteq G$ acts trivially on its own fixed submodule, which is stable
under $G$. The existing subrepresentation and quotient-action constructions
therefore give a $G/N$-representation without commutativity of $R$.

Source: derived here.
-/

@[expose] public section

namespace Representation

noncomputable section

section Ring

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [Module R V]
variable (ρ : Representation R G V)

/-- **The fixed-point submodule is the intersection of the original kernels.**
For an arbitrary ring $R$, define $V^G=\bigcap_{g\in G}\ker(\rho(g)-1)$ inside
the original left $R$-module $V$.

Source: derived here. -/
def invariantsRing : Submodule R V := ⨅ g : G, LinearMap.ker (ρ g - LinearMap.id)

/-- **Kernel intersection membership is the original fixed-vector condition.**
For $x\in V$, $x\in V^G$ if and only if $\rho(g)x=x$ for every $g\in G$.

Source: derived here. -/
@[simp] lemma mem_invariantsRing (x : V) : x ∈ invariantsRing ρ ↔ ∀ g : G, ρ g x = x := by
  simp only [invariantsRing, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

variable (N : Subgroup G) [N.Normal]

/-- **The original group action preserves the normal fixed-point submodule.**
For $g\in G$, $\rho(g)(V^N)\subseteq V^N$, by conjugation of $N$ and the
original representation law. The ring $R$ may be noncommutative.

Source: derived here. -/
lemma invariantsRing_le_comap (g : G) :
    invariantsRing (ρ.comp N.subtype) ≤
      (invariantsRing (ρ.comp N.subtype)).comap (ρ g) := by
  intro x hx
  change ρ g x ∈ invariantsRing (ρ.comp N.subtype)
  apply (mem_invariantsRing _ _).2
  intro n
  have h := (mem_invariantsRing _ x).1 hx
    ⟨g⁻¹ * n.val * g, Subgroup.Normal.conj_mem' ‹_› n.val n.property g⟩
  simpa using congrArg (ρ g) h

/-- **Normal fixed points carry the original restricted group action.**
The existing subrepresentation on $V^N=\bigcap_{n\in N}\ker(\rho(n)-1)$ is
the original $G$-action restricted to those vectors.

Source: derived here. -/
abbrev toInvariantsRing : Representation R G (invariantsRing (ρ.comp N.subtype)) :=
  subrepresentation ρ _ (invariantsRing_le_comap ρ N)

/-- **The normal subgroup acts trivially on its actual fixed points.** For
$n\in N$ and $x\in V^N$, the restricted action satisfies $\rho(n)x=x$.

Source: derived here. -/
instance toInvariantsRing_isTrivial : IsTrivial ((toInvariantsRing ρ N).comp N.subtype) where
  out n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (mem_invariantsRing _ x.val).1 x.property n

/-- **The normal fixed-point action descends to the original quotient group.**
For every ring $R$ and $N\trianglelefteq G$, the existing quotient construction
gives $V^N$ its action of $G/N$, with $q(g)x=\rho(g)x$.

Source: derived here. -/
abbrev quotientToInvariantsRing :
    Representation R (G ⧸ N) (invariantsRing (ρ.comp N.subtype)) :=
  ofQuotient (toInvariantsRing ρ N) N

/-- **The quotient action has the original coefficient value.** For
$g\in G$ and $x\in V^N$, the underlying vector of $q(g)x$ is $\rho(g)x$.

Source: derived here. -/
@[simp] lemma quotientToInvariantsRing_coe_apply (g : G)
    (x : invariantsRing (ρ.comp N.subtype)) :
    (quotientToInvariantsRing ρ N (g : G ⧸ N) x).val = ρ g x.val := rfl

/-- **The quotient fixed-point inclusion intertwines the original action.**
Inflation of $V^N$ along $q:G\to G/N$ maps to $V$ by its actual submodule inclusion.

Source: derived here. -/
abbrev quotientToInvariantsRing_lift :
    IntertwiningMap ((quotientToInvariantsRing ρ N).comp (QuotientGroup.mk' N)) ρ :=
  ⟨(invariantsRing (ρ.comp N.subtype)).subtype, fun _ => rfl⟩

end Ring

section NativeComparison

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- **The Ring fixed points specialize to the existing commutative fixed points.**
For commutative $R$ and the same original $\rho$, the kernel intersection
equals the existing invariant submodule as a submodule of $V$.

Source: derived here. -/
lemma invariantsRing_eq_invariants (ρ : Representation R G V) :
    invariantsRing ρ = invariants ρ := by
  ext x
  simp only [mem_invariantsRing, mem_invariants]

end NativeComparison

end

end Representation
