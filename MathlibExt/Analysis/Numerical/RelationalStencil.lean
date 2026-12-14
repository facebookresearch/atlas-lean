/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.CFL
public import Mathlib.Data.Finset.Union

/-!
# Relational dependency bounds for explicit stencils

An update at a site can read from any specified relation of output sites to input sites,
without a metric or translation symmetry. Dependencies for several updates compose in the
reverse of update time. For finite read sets, taking successive finite unions computes the
same sufficient set of initial sites. The resulting set need not be minimal.
-/

@[expose] public section

namespace MathlibExt.Numerical.CFL

variable {ι V : Type*}

/-- `reads j k` permits the update at `j` to depend on the old value at `k`. -/
def IsRelLocalStencil (reads : ι → ι → Prop) (step : (ι → V) → ι → V) : Prop :=
  ∀ (u v : ι → V) (j : ι), (∀ k, reads j k → u k = v k) → step u j = step v j

/-- Composing local updates follows the outer update's dependency first and then the inner
update's dependency. -/
theorem IsRelLocalStencil.comp {r s : ι → ι → Prop} {f g : (ι → V) → ι → V}
    (hf : IsRelLocalStencil r f) (hg : IsRelLocalStencil s g) :
    IsRelLocalStencil (fun i k => ∃ j, r i j ∧ s j k) (f ∘ g) := by
  intro u v i h
  apply hf _ _ i
  intro j hj
  exact hg u v j fun k hk => h k ⟨j, hj, hk⟩

/-- The initial sites that can affect a final site along a chain of specified reads.
At time zero the only required initial site is the site itself. -/
def stencilDependencies (reads : ℕ → ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0, j, k => k = j
  | n + 1, j, k => ∃ mid, reads n j mid ∧ stencilDependencies reads n mid k

/-- Agreement on the backwards dependency relation suffices for equal final values. -/
theorem advance_isRelLocalStencil (step : ℕ → (ι → V) → ι → V) (reads : ℕ → ι → ι → Prop)
    (hlocal : ∀ n, IsRelLocalStencil (reads n) (step n)) (n : ℕ) :
    IsRelLocalStencil (stencilDependencies reads n) (advance step n) := by
  induction n with
  | zero =>
    intro u v j h
    exact h j rfl
  | succ n ih => exact (hlocal n).comp ih

/-- The original radius-based condition is relational locality for the read relation
induced by all shifts in the radius window. -/
theorem isLocalStencil_iff_rel (shift : ι → ℤ → ι) (r : ℕ) (step : (ι → V) → ι → V) :
    IsLocalStencil shift r step ↔
      IsRelLocalStencil (fun j k => ∃ d : ℤ, |d| ≤ (r : ℤ) ∧ shift j d = k) step := by
  constructor
  · intro h u v j hagree
    exact h u v j fun d hd => hagree _ ⟨d, hd, rfl⟩
  · intro h u v j hagree
    apply h u v j
    rintro _ ⟨d, hd, rfl⟩
    exact hagree d hd

/-- Compute the sufficient initial read sites for each final site from finite read sets. -/
def dependencySites [DecidableEq ι] (reads : ℕ → ι → Finset ι) : ℕ → ι → Finset ι
  | 0, j => {j}
  | n + 1, j => (reads n j).biUnion (dependencySites reads n)

/-- The finite computation enumerates exactly the dependency relation, not necessarily the
smallest set needed by a particular update. -/
theorem mem_dependencySites_iff [DecidableEq ι] (reads : ℕ → ι → Finset ι)
    (n : ℕ) (j k : ι) :
    k ∈ dependencySites reads n j ↔ stencilDependencies (fun m a b => b ∈ reads m a) n j k := by
  induction n generalizing j with
  | zero => simp only [dependencySites, stencilDependencies, Finset.mem_singleton]
  | succ n ih =>
    simp only [dependencySites, stencilDependencies, Finset.mem_biUnion, ih]

/-- If each update is local to its specified read set, matching the computed initial sites
makes the final values agree. -/
theorem advance_eq_of_agree_dependencySites [DecidableEq ι] (step : ℕ → (ι → V) → ι → V)
    (reads : ℕ → ι → Finset ι)
    (hlocal : ∀ n, IsRelLocalStencil (fun j k => k ∈ reads n j) (step n))
    (u v : ι → V) (n : ℕ) (j : ι) (h : ∀ k ∈ dependencySites reads n j, u k = v k) :
    advance step n u j = advance step n v j :=
  advance_isRelLocalStencil step _ hlocal n u v j fun k hk =>
    h k ((mem_dependencySites_iff reads n j k).mpr hk)

end MathlibExt.Numerical.CFL
