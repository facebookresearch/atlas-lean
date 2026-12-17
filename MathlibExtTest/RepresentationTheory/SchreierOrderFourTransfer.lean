/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExtTest.GroupTheory.SchreierOrderFour
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransfer
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree

/-!
# **A nonzero one-cocycle transfer from the order-two subgroup**

Let \(G=\mathbf Z/4\mathbf Z\), \(H=\{0,2\}\), and \(T=\{0,1\}\),
with multiplicative notation for the group. Give \(A=\mathbf Z/4\mathbf Z\)
the trivial integral action. The cocycle \(c(0)=0,c(2)=2\) transfers to a
\(G\)-cocycle taking value \(2\) on the generator. Its cohomology class is
nonzero, and the degree-zero norm of \(1\) is \(2\ne0\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open groupCohomology SchreierOrderFour

namespace SchreierOrderFourTransfer

def A : Rep ℤ G := Rep.of (Representation.trivial ℤ G (ZMod 4))
instance : A.IsTrivial := by infer_instance

local instance : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

/-- **The two terms of the transversal sum.** For the actual order-four
model, the finite right transversal is precisely \(T=\{1,u\}\).

Source: derived here.
-/
theorem transversal_univ : (Finset.univ : Finset (T : Set G)) = {tOne, tU} := by
  classical
  ext t
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases t.2 with ht | ht
  · exact Or.inl (Subtype.ext ht)
  · exact Or.inr (Subtype.ext ht)

/-- **The nonzero character of the subgroup.** On \(H=\{1,s\}\), let
\(c(1)=0\) and \(c(s)=2\) in the trivial coefficient module \(A\).

Source: derived here.
-/
def character : H → A := fun h => if (h : G) = 1 then 0 else 2

/-- **The character is a one-cocycle.** The values \(c(1)=0,c(s)=2\) obey
\(c(h_1h_2)=c(h_1)+c(h_2)\), since \(2+2=0\) in \(A\).

Source: derived here.
-/
def characterCocycle : cocycles₁ (Rep.res H.subtype A) := by
  refine ⟨character, ?_⟩
  rw [mem_cocycles₁_iff]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- **The degree-zero norm is nonzero.** For \(A\) with trivial action,
\(N_T(1)=1+1=2\ne0\) in \(\mathbf Z/4\mathbf Z\).

Source: derived here.
-/
theorem norm_one : corestrictionZero A T (1 : A) = 2 := by
  classical
  rw [corestrictionZero_apply, transversal_univ]
  simp [A, tOne, tU, u, Representation.trivial_apply]

/-- **The transferred cocycle has nonzero generator value.** The two
Schreier factors of \(u\) are \(1\) and \(s\), so
\(\operatorname{tr}_T(c)(u)=c(1)+c(s)=2\).

Source: derived here.
-/
theorem transfer_generator : corestrictionCochainOne A T character u = 2 := by
  classical
  have h₀ : T.schreierFactor tOne u = 1 := congrArg Prod.fst first_step
  have h₁ : T.schreierFactor tU u = hS := congrArg Prod.fst second_step
  rw [corestrictionCochainOne_apply, transversal_univ]
  simp [A, tOne, tU, h₀, h₁, character, hS, s, u, Representation.trivial_apply]

/-- **The transferred class is nonzero.** With trivial action the
one-coboundaries vanish; the generator value \(2\ne0\) detects the
nonzero class of \(\operatorname{tr}_T(c)\) in \(H^1(G,A)\).

Source: derived here.
-/
theorem transferred_class_ne_zero :
    corestrictionH1OfRightTransversal A T
      (H1π (Rep.res H.subtype A) characterCocycle) ≠ 0 := by
  intro h
  rw [corestrictionH1OfRightTransversal_H1π] at h
  have hb := (H1π_eq_zero_iff (corestrictionCocyclesOne A T characterCocycle)).1 h
  rw [coboundaries₁_eq_bot A, Submodule.mem_bot] at hb
  have hv := congrFun hb u
  change corestrictionCochainOne A T character u = 0 at hv
  rw [transfer_generator] at hv
  exact (by decide : (2 : ZMod 4) ≠ 0) hv

/-- **The norm detects the finite-index trace.** The explicit coefficient
value \(N_T(1)=2\) is nonzero independently of the quotient cocycle map.

Source: derived here.
-/
theorem norm_one_ne_zero : corestrictionZero A T (1 : A) ≠ 0 := by
  rw [norm_one]
  decide

end SchreierOrderFourTransfer
