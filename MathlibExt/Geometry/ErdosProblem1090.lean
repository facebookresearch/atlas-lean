/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Combinatorics.HalesJewett

/-!
# Erdős Problem 1090

For every natural number `k ≥ 3`, a finite planar set forces a monochromatic line
containing at least `k` points under every two-colouring. Hales–Jewett supplies a
combinatorial line in a finite grid. Two linear functionals project the grid to the
plane while preserving distinct points and reflecting membership in its lines.

Formalization provenance: Source record `FC-ErdosProblem1090`, ported from
FormalConjectures `ErdosProblems/1090.lean` (`theorem erdos_1090`). The
`answer(True)` wrapper is dropped; the unused hypothesis is anonymous.

The proof's provenance relative to `plby/lean-proofs`,
`src/v4.29.1/ErdosProblems/Erdos1090.lean`, has not been established.

Source: T. F. Bloom, Erdos Problem #1090 (accessed 26 Nov 2026),
https://www.erdosproblems.com/1090. The source records Graham–Selfridge for
`k = 3` and Hunter via Hales–Jewett for the general case.
-/

@[expose] public section

namespace MathlibExt.Geometry.ErdosProblem1090Wanted

/-- Finite planar sets with monochromatic collinear `k`-sets in every
2-colouring. -/
def conjecture : Prop :=
  ∀ (k : ℕ), ∀ (_ : 3 ≤ k),
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c

private theorem exists_projection {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (q : ι → V) :
    ∃ P : V →ₗ[ℝ] (Fin 2 → ℝ),
      (∀ x y, P (q x) = P (q y) → q x = q y) ∧
      ∀ x y z, q x ≠ q y → ∀ r : ℝ,
        P (q z) = r • (P (q y) - P (q x)) + P (q x) →
        q z = r • (q y - q x) + q x := by
  classical
  let D := {p : ι × ι // q p.1 ≠ q p.2}
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero
    (K := ℝ) (fun p : D => q p.1.1 - q p.1.2)
    (fun p => sub_ne_zero.mpr p.2)
  let w (p : ι × ι × ι) :=
    f (q p.2.1 - q p.1) • (q p.2.2 - q p.1) -
      f (q p.2.2 - q p.1) • (q p.2.1 - q p.1)
  let T := {p : ι × ι × ι // w p ≠ 0}
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero
    (K := ℝ) (fun p : T => w p.1) (fun p => p.2)
  let P : V →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun i => if i = 0 then f else g
  have hP0 (v : V) : P v 0 = f v := by simp [P]
  have hP1 (v : V) : P v 1 = g v := by simp [P]
  refine ⟨P, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) h
    exact hf ⟨(x, y), hxy⟩ (by simpa [hP0, map_sub] using sub_eq_zero.mpr h0)
  · intro x y z hxy r h
    have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) h
    have h1 := congrArg (fun v : Fin 2 → ℝ => v 1) h
    have h0' : f (q z - q x) = r * f (q y - q x) := by
      simpa [hP0, map_sub, sub_eq_iff_eq_add] using h0
    have h1' : g (q z - q x) = r * g (q y - q x) := by
      simpa [hP1, map_sub, sub_eq_iff_eq_add] using h1
    have hw : w (x, y, z) = 0 := by
      by_contra hw
      apply hg ⟨(x, y, z), hw⟩
      change g (f (q y - q x) • (q z - q x) - f (q z - q x) • (q y - q x)) = 0
      rw [map_sub, map_smul, map_smul]
      change f (q y - q x) * g (q z - q x) - f (q z - q x) * g (q y - q x) = 0
      rw [h0', h1']
      ring
    have hfxy : f (q y - q x) ≠ 0 := hf ⟨(y, x), hxy.symm⟩
    have he : f (q y - q x) • ((q z - q x) - r • (q y - q x)) = 0 := by
      rw [smul_sub, smul_smul, mul_comm (f (q y - q x)) r, ← h0']
      exact hw
    have he' : (q z - q x) - r • (q y - q x) = 0 :=
      (smul_eq_zero.mp he).resolve_left hfxy
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he')

private def gridPoint {ι : Type*} {k : ℕ} (x : ι → Fin k) : ι → ℝ :=
  fun i => (x i).val

private theorem gridPoint_injective {ι : Type*} {k : ℕ} :
    Function.Injective (@gridPoint ι k) := by
  intro x y h
  funext i
  apply Fin.ext
  have h' : ((x i).val : ℝ) = (y i).val := congrFun h i
  exact_mod_cast h'

private theorem line_injective {ι α : Type*} (l : Combinatorics.Line α ι) :
    Function.Injective l := by
  obtain ⟨i, hi⟩ := l.proper
  intro a b h
  simpa [Combinatorics.Line.coe_apply, hi] using congrFun h i

private theorem grid_line_eq {ι : Type*} {k : ℕ} (l : Combinatorics.Line (Fin k) ι)
    (a b : Fin k) (ha : a.val = 0) (hb : b.val = 1) (c : Fin k) :
    gridPoint (l c) = (c.val : ℝ) • (gridPoint (l b) - gridPoint (l a)) +
      gridPoint (l a) := by
  funext i
  cases hi : l.idxFun i <;>
    simp [gridPoint, Combinatorics.Line.coe_apply, hi, ha, hb]

private theorem grid_line_complete {ι : Type*} {k : ℕ} (l : Combinatorics.Line (Fin k) ι)
    (a b : Fin k) (ha : a.val = 0) (hb : b.val = 1) (x : ι → Fin k)
    (r : ℝ) (hx : gridPoint x = r • (gridPoint (l b) - gridPoint (l a)) +
      gridPoint (l a)) : ∃ c, x = l c := by
  obtain ⟨i, hi⟩ := l.proper
  have hr : r = ((x i).val : ℝ) := by
    simpa [gridPoint, Combinatorics.Line.coe_apply, hi, ha, hb] using (congrFun hx i).symm
  refine ⟨x i, ?_⟩
  apply gridPoint_injective
  rw [grid_line_eq l a b ha hb, ← hr]
  exact hx

/--
Resolved true: The site records 'yes' (Graham-Selfridge for k = 3; Hunter: a generic projection
of [k]^n into R^2 works, by Hales-Jewett), and the database status is 'proved (Lean)'. The Lean
target (S of collinear points with |S| >= k, A ∩ affineSpan S ⊆ S, S monochromatic) matches the
source's 'a line containing at least k points of A, all the same colour'. The Hales-Jewett
argument checks out: a generic projection keeps each combinatorial line's k points collinear and
puts no other grid point on that line. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: T. F. Bloom, Erdos Problem #1090 (accessed
26 Nov 2026), https://www.erdosproblems.com/1090; formal proof linked from formal-conjectures
erdos_1090,
https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1090.lean. Moved
from `OpenConjectures/Geometry/ErdosProblem1090`.
-/
public theorem conjecture_holds : conjecture
    := by
  classical
  intro k hk
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  obtain ⟨P, hP, hreflect⟩ := exists_projection (@gridPoint ι k)
  let p (x : ι → Fin k) := P (gridPoint x)
  have hp : Function.Injective p := fun x y h => gridPoint_injective (hP x y h)
  let A : Finset (Fin 2 → ℝ) := Finset.univ.image p
  have memA (x : ι → Fin k) : p x ∈ A := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨l, c, hc⟩ := hι fun x => C ⟨p x, memA x⟩
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image (fun t => p (l t))
  have hSA : S ⊆ A := by
    intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact memA (l t)
  have memS (t : Fin k) : p (l t) ∈ S :=
    Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hline (t : Fin k) :
      p (l t) = (t.val : ℝ) • (p (l b) - p (l a)) + p (l a) := by
    dsimp [p]
    rw [grid_line_eq l a b rfl rfl]
    simp only [map_add, map_smul, map_sub]
  have hcol : Collinear ℝ (S : Set (Fin 2 → ℝ)) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨p (l a), p (l b) - p (l a), ?_⟩
    intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(t.val : ℝ), hline t⟩
  refine ⟨S, hSA, hcol, ?_, ?_, c, ?_⟩
  · have hcard : S.card = k := by
      change (Finset.univ.image (p ∘ l)).card = k
      rw [Finset.card_image_of_injective _ (hp.comp (line_injective l)), Finset.card_univ,
        Fintype.card_fin]
    exact hcard.ge
  · intro y hy hyspan
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hab : p (l a) ≠ p (l b) := by
      intro h
      have h' := congrArg Fin.val ((line_injective l) (hp h))
      change 0 = 1 at h'
      omega
    rw [← hcol.affineSpan_eq_of_ne (memS a) (memS b) hab] at hyspan
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hyspan
    have hr' : p x = r • (p (l b) - p (l a)) + p (l a) := by
      simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using hr.symm
    have hgrid := hreflect (l a) (l b) x
      (fun h => hab (congrArg P h)) r hr'
    obtain ⟨t, ht⟩ := grid_line_complete l a b rfl rfl x r hgrid
    rw [ht]
    exact memS t
  · intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact hc t

end MathlibExt.Geometry.ErdosProblem1090Wanted
