/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Which two-variable functions come from a tensor of functions?

The coefficient functions in a finite sum of pure tensors need not have finite support.
What is finite is the number of functions needed to span all rows simultaneously.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §3.2, Exercise 10, printed p. 229 (integral coefficients and two infinite
  discrete spaces).
-/

public noncomputable section

open Set TensorProduct Submodule
open scoped TensorProduct

namespace TensorProduct.FunctionRows

variable (R X Y : Type*) [CommRing R]

-- Use the scalar-function comparison in tensor-factor order $X,Y$.
abbrev rows : (X → R) ⊗[R] (Y → R) →ₗ[R] X → Y → R :=
  (piScalarRightHom R R (Y → R) X).comp (TensorProduct.comm R _ _).toLinearMap

@[simp] lemma rows_tmul (a : X → R) (b : Y → R) (x : X) (y : Y) :
    rows R X Y (a ⊗ₜ[R] b) x y = a x * b y := rfl

/-- **A function is a tensor of functions exactly when all rows have a common finite span.**
Over a commutative ring, a two-variable function is in the image of the tensor product
of the two full function modules if and only if its rows lie in one finitely generated
submodule. The individual functions can have infinite support.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for failure of the cohomology cross product on infinite discrete
sets. This characterization of the entire image over a commutative ring is derived here. -/
theorem mem_range_iff (a : X → Y → R) : a ∈ LinearMap.range (rows R X Y) ↔
    ∃ N : Submodule R (Y → R), N.FG ∧ ∀ x, a x ∈ N := by
  classical
  constructor
  · rintro ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
    | tmul f g =>
      refine ⟨span R {g}, fg_span_singleton _, fun x => ?_⟩
      exact smul_mem _ (f x) (subset_span (mem_singleton g))
    | add z w hz hw =>
      obtain ⟨N, hn, h⟩ := hz; obtain ⟨M, hm, k⟩ := hw
      refine ⟨N ⊔ M, hn.sup hm, fun x => ?_⟩
      rw [map_add, Pi.add_apply]; exact add_mem (mem_sup_left (h x)) (mem_sup_right (k x))
  · rintro ⟨N, ⟨s, rfl⟩, h⟩
    choose c hc using fun x => (mem_span_finset' (R := R)).mp (h x)
    refine ⟨∑ i : s, (fun x => c x i) ⊗ₜ[R] i.val, ?_⟩
    funext x y
    simpa only [map_sum, Finset.sum_apply, rows_tmul, Pi.smul_apply, smul_eq_mul] using
      congrFun (hc x) y

/-- **Over a Noetherian ring the tensor image is detected by the row span itself.**
The row span of a two-variable function must be finitely generated, and this condition
suffices. Over a field this means exactly that the space spanned by the rows is finite
dimensional, even when neither index set is finite.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for the discrete-space counterexample. The Noetherian
row-span criterion is derived here. -/
theorem mem_range_iff_span_fg [IsNoetherianRing R] (a : X → Y → R) :
    a ∈ LinearMap.range (rows R X Y) ↔ (span R (range a)).FG := by
  rw [mem_range_iff]; constructor
  · rintro ⟨N, h, ha⟩; exact h.of_le (span_le.mpr (range_subset_iff.mpr ha))
  · intro h; exact ⟨_, h, fun x => subset_span (mem_range_self x)⟩

/-- **An infinite identity minor obstructs a tensor expression.**
If countably many rows restrict on countably many columns to the rows of the identity
matrix, the function is not the image of a tensor. Entries outside this minor are
unrestricted. The coefficient ring is any nonzero commutative ring.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229. The obstruction using a prescribed minor, with arbitrary
entries off that minor and general coefficients, is derived here. -/
theorem not_mem_range_of_identity_minor [Nontrivial R] (a : X → Y → R) (x : ℕ → X) (y : ℕ → Y)
    (h : ∀ i j, a (x i) (y j) = if i = j then 1 else 0) : a ∉ LinearMap.range (rows R X Y) := by
  classical
  rintro ha; obtain ⟨N, fg, hn⟩ := (mem_range_iff R X Y a).mp ha
  let v : ℕ → N := fun i => ⟨a (x i), hn _⟩
  let read : N →ₗ[R] ℕ → R := LinearMap.pi fun j => (LinearMap.proj (y j)).comp N.subtype
  have eq : read ∘ v = fun i : ℕ => Pi.single i (1 : R) := by
    funext i j; simpa [v, read, Pi.single_apply, eq_comm] using h i j
  have := Module.Finite.iff_fg.mpr fg
  apply Module.Finite.not_linearIndependent_of_infinite (R := R) v
  apply LinearIndependent.of_comp read; rw [eq]; exact Pi.linearIndependent_single_one ℕ R

/-- **A weighted diagonal is a tensor image exactly when its weights have finite support.**
Over an integral domain, the matrix with prescribed diagonal entries and zero elsewhere
is a finite sum of separated products if and only if only finitely many entries are nonzero.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for the discrete-space counterexample. The classification
for arbitrary diagonal weights over an integral domain is derived here. -/
theorem single_mem_range_iff [IsDomain R] [DecidableEq X] (v : X → R) :
    (fun x => Pi.single x (v x)) ∈ LinearMap.range (rows R X X) ↔ (Function.support v).Finite := by
  classical
  rw [mem_range_iff]; constructor
  · rintro ⟨N, hN, hn⟩; by_contra h
    let J := Function.support v
    have : Infinite J := infinite_coe_iff.mpr h
    have := Module.Finite.iff_fg.mpr hN
    let w : J → N := fun i => ⟨Pi.single i.val (v i), hn i⟩
    let read : N →ₗ[R] J → R := LinearMap.pi fun j => (LinearMap.proj j.val).comp N.subtype
    apply Module.Finite.not_linearIndependent_of_infinite (R := R) w
    apply LinearIndependent.of_comp read
    have e : read ∘ w = fun i : J => Pi.single i (v i) := by
      funext i j; change (Pi.single i.val (v i) : X → R) j.val = (Pi.single i (v i) : J → R) j
      by_cases h : i = j <;> simp_all [Pi.single_apply, Subtype.ext_iff]
    rw [e]; exact Pi.linearIndependent_single_of_ne_zero (fun i => i.2)
  · intro h; let row (x : X) : X → R := Pi.single x (v x)
    refine ⟨span R (row '' Function.support v), fg_span (h.image _), fun x => ?_⟩
    by_cases hx : x ∈ Function.support v
    · exact subset_span (mem_image_of_mem row hx)
    · have hx' : v x = 0 := Function.notMem_support.mp hx
      simp [hx']

private lemma readColumn (N : Submodule R (X → R)) (w : N ⊗[R] (Y → R)) (x : X) (y : Y) :
    rows R X Y (N.subtype.rTensor (Y → R) w) x y =
      (TensorProduct.rid R N (piRightHom R R N (fun _ : Y => R) w y)).val x := by
  induction w using TensorProduct.inductionOn with
  | tmul f g => change f.val x * g y = g y * f.val x; exact mul_comm ..
  | add a b ha hb =>
    simpa only [map_add, Pi.add_apply, Submodule.coe_add] using congrArg₂ (· + ·) ha hb

/-- **Products of scalar functions detect every tensor over a principal ideal domain.**
For arbitrary index sets, a tensor of two full function modules over a principal ideal
domain is determined by its pointwise evaluations. Thus the infinite-factor obstruction
is a failure of surjectivity, not a kernel. This includes the integers and every field.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for non-isomorphism of the cross product. Injectivity
over principal ideal domains is derived here. -/
theorem injective [IsDomain R] [IsPrincipalIdealRing R] : Function.Injective (rows R X Y) := by
  apply (injective_iff_map_eq_zero _).mpr; intro z hz
  obtain ⟨N, hN, contain⟩ := exists_finite_submodule_left_of_setFinite {z} (finite_singleton z)
  obtain ⟨w, rfl⟩ := contain (mem_singleton z)
  suffices w = 0 by rw [this, map_zero]
  apply (piRightHom_finiteFactor_bijective R (fun _ : Y => R) N).1
  rw [map_zero]; funext y; apply (TensorProduct.rid R N).injective; apply Subtype.ext; funext x
  exact (readColumn R X Y N w x y).symm.trans (congrFun (congrFun hz x) y)

private lemma bijective_left [Finite X] : Function.Bijective (rows R X Y) := by
  classical
  let := Fintype.ofFinite X
  exact ((TensorProduct.comm R (X → R) (Y → R)).trans
    (piScalarRight R R (Y → R) X)).bijective

private lemma transpose (z : (X → R) ⊗[R] (Y → R)) (x : X) (y : Y) :
    rows R Y X (TensorProduct.comm R _ _ z) y x = rows R X Y z x y := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp [mul_comm]
  | add z w hz hw => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hz hw

private lemma bijective_right [Finite Y] : Function.Bijective (rows R X Y) := by
  have b := bijective_left R Y X
  constructor
  · intro v w h; apply (TensorProduct.comm R _ _).injective; apply b.1; funext y x
    rw [transpose, transpose, h]
  · intro a; obtain ⟨w, hw⟩ := b.2 (fun y x => a x y)
    exact ⟨TensorProduct.comm R _ _ w, funext fun x => funext fun y =>
      (transpose R Y X w y x).trans (congrFun (congrFun hw y) x)⟩

/-- **The tensor comparison for two function spaces is onto exactly with a finite factor.**
Over a nonzero commutative ring the tensor of two full scalar function modules fills
the full function module on their product exactly when at least one index set is finite.
In that case the comparison is bijective, including when an index set is empty.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for two infinite discrete spaces. The coefficient-ring
generality and the exact finite-factor criterion are derived here. -/
theorem surjective_iff [Nontrivial R] : Function.Surjective (rows R X Y) ↔ Finite X ∨ Finite Y := by
  classical
  refine ⟨fun surj => ?_, fun h => h.elim (fun _ => (bijective_left R X Y).2)
    (fun _ => (bijective_right R X Y).2)⟩
  by_contra! h
  have : Infinite X := h.1
  have : Infinite Y := h.2
  let x := Infinite.natEmbedding X; let y := Infinite.natEmbedding Y
  let a : X → Y → R := Function.extend x (fun i : ℕ => Pi.single (y i) (1 : R)) 0
  apply not_mem_range_of_identity_minor R X Y a x y _ (surj a)
  intro i j; rw [show a (x i) = Pi.single (y i) (1 : R) from x.injective.extend_apply ..]
  simp [Pi.single_apply, y.injective.eq_iff, eq_comm]

theorem bijective_iff [Nontrivial R] : Function.Bijective (rows R X Y) ↔ Finite X ∨ Finite Y :=
  ⟨fun h => (surjective_iff R X Y).mp h.2, fun h =>
    h.elim (fun _ => bijective_left R X Y) (fun _ => bijective_right R X Y)⟩

end TensorProduct.FunctionRows
