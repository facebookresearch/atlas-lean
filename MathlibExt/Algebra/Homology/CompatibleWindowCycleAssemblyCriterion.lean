/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ModuleOriginalCycleBoundaryData

/-!
# Assembling original total cycles from compatible finite-window cycles

Let $T$ be the original total complex and $W_r$ its original finite-window
complexes, with actual projection cochain maps $q_r:T\to W_r$ and actual bonding
cochain maps. Suppose compatible degree-$n$ window values assemble to an original
term in $T^n$, and the degree-$n+1$ projections jointly detect zero. Any compatible
family of finite-window cycles then assembles to an original total cycle: the
native cochain squares show every projection of its differential is zero, and
joint zero detection kills that original differential.

The assumptions concern original term coordinates. They do not assume cycle
lifting, any graded comparison, or spectral-sequence convergence.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R]
  (T : CochainComplex (ModuleCat R) ℤ)
  (W : ℕ → CochainComplex (ModuleCat R) ℤ)
  (q : ∀ r, T ⟶ W r) (bond : ∀ r, W (r + 1) ⟶ W r)
  (n : ℤ)

/-- **Compatible original finite-window term values.** A family retains its
actual original window values and actual cochain bonding components in degree
$n$.

Source: derived here. -/
def CompatibleWindowTermValues (x : ∀ r, (W r).X n) : Prop :=
  ∀ r, (bond r).f n (x (r + 1)) = x r

/-- **Original coordinate zero detection closes the assembled term.** If an
original term $z\in T^n$ projects to a cycle in every finite window, and the
original projections in degree $n+1$ jointly detect zero, then $z$ is an original
total cycle. The proof uses the actual cochain commutation equations.

Source: derived here. -/
lemma assembledOriginalTerm_isCycle
    (hdetect : ∀ y : T.X ((ComplexShape.up ℤ).next n),
      (∀ r, (q r).f ((ComplexShape.up ℤ).next n) y = 0) → y = 0)
    (z : T.X n)
    (hcycle : ∀ r, (W r).dFrom n ((q r).f n z) = 0) :
    z ∈ originalModuleCycles T n := by
  rw [LinearMap.mem_ker]
  apply hdetect
  intro r
  have h := congrArg
    (fun f : T.X n ⟶ (W r).X ((ComplexShape.up ℤ).next n) => f.hom z)
    ((q r).comm n ((ComplexShape.up ℤ).next n))
  change (W r).dFrom n ((q r).f n z) =
    (q r).f ((ComplexShape.up ℤ).next n) (T.dFrom n z) at h
  exact h.symm.trans (hcycle r)

/-- **Actual compatible finite-window cycles lift from term assembly.** Assume
compatible original degree-$n$ term families assemble through the actual maps
$q_r$, and degree-$n+1$ projections jointly detect zero. Then every compatible
family of actual window cycles is realized by an actual original total cycle,
with every original finite coordinate retained.

Source: derived here. -/
lemma compatibleWindowCycles_lift_of_originalTermAssembly
    (hassemble : ∀ x : ∀ r, (W r).X n,
      CompatibleWindowTermValues W bond n x →
        ∃ z : T.X n, ∀ r, (q r).f n z = x r)
    (hdetect : ∀ y : T.X ((ComplexShape.up ℤ).next n),
      (∀ r, (q r).f ((ComplexShape.up ℤ).next n) y = 0) → y = 0)
    (w : ∀ r, originalModuleCycles (W r) n)
    (hw : ∀ r, (bond r).f n (w (r + 1)).val = (w r).val) :
    ∃ z : originalModuleCycles T n, ∀ r, (q r).f n z.val = (w r).val := by
  obtain ⟨z, hz⟩ := hassemble (fun r => (w r).val) hw
  have hzc : z ∈ originalModuleCycles T n :=
    assembledOriginalTerm_isCycle T W q n hdetect z (fun r => by
      rw [hz r]
      exact (w r).property)
  exact ⟨⟨z, hzc⟩, hz⟩

/-- **The assembled original cycle retains its leading coordinate.** If the
original leading map $\ell$ factors through one actual finite-window projection
and the prescribed window family has leading value $e$, the assembled cycle has
that same original leading value.

Source: derived here. -/
lemma assembledOriginalCycle_leading
    {E : Type*} [AddCommGroup E] [Module R E]
    (leading : T.X n →ₗ[R] E) (windowLeading : (W 0).X n →ₗ[R] E)
    (hleading : ∀ z : T.X n, windowLeading ((q 0).f n z) = leading z)
    (w : ∀ r, originalModuleCycles (W r) n)
    (e : E) (hw : windowLeading (w 0).val = e)
    (z : originalModuleCycles T n) (hz : ∀ r, (q r).f n z.val = (w r).val) :
    leading z.val = e := by
  rw [← hleading, hz 0, hw]

end HomologicalComplex
