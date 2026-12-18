/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodicKernelModel
public import Mathlib.Algebra.BigOperators.Fin
public meta import Mathlib.Tactic

/-!
# Actual kernel model of every finite positive word

A finite word \(w:\operatorname{Fin}(d)\to\operatorname{Hom}(N,M)\), with
\(d>0\), gives actual cyclic successor maps. Its period is proved by remainder
arithmetic. The finite backward model identifies the original chosen middle
limit with the native kernel of
\((1-t^d)m-\sum_{i:\operatorname{Fin}(d)}t^i w_i(c)\), under actual zero of
the homogeneous left limit.

The finite sum and the native bundled endomorphism powers are retained in the
result; no expected outcome isomorphism is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Actual cyclic finite word.** Extend the supplied length-\(d\) word
by its actual index \(n\bmod d\), with the positive-length proof retained.

Source: derived here. -/
def cyclicWord {M N : ModuleCat.{vM} R} {d : ℕ} (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (n : ℕ) : N ⟶ M :=
  w ⟨n % d, Nat.mod_lt n hd⟩

/-- **Finite-word index readout.** At an original finite index, cyclic
extension is exactly the supplied map, including its actual endpoint modules.

Source: derived here. -/
@[simp]
theorem cyclicWord_fin {M N : ModuleCat.{vM} R} {d : ℕ} (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (i : Fin d) : cyclicWord hd w i.val = w i := by
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

/-- **The finite word has its proved actual period.** Adding \(d\) to
an index does not change its remainder, so every supplied finite word has
actual period \(d\).

Source: derived here. -/
theorem cyclicWord_period {M N : ModuleCat.{vM} R} {d : ℕ} (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (n : ℕ) : cyclicWord hd w (n + d) = cyclicWord hd w n := by
  congr 1
  apply Fin.ext
  simp [Nat.add_mod]

/-- **The original finite-word triangular tower.** Use the actual cyclic
maps in the original native inverse-sequence construction, for arbitrary
\(d>0\), ring \(R\), modules and endomorphism \(t\).

Source: derived here. -/
def finiteTower (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) : ℕᵒᵖ ⥤ ModuleCat.{vM} R :=
  tower M N t (cyclicWord hd w)

/-- **The actual finite-index word sum.** The range sum in the finite
backwards model equals the original sum over \(\operatorname{Fin}(d)\), with
\(w_i\) followed by the actual forward power \(t^i\).

Source: derived here. -/
theorem wordSum_cyclic {M N : ModuleCat.{vM} R} (t : M ⟶ M) {d : ℕ} (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) :
    wordSum t (cyclicWord hd w) d 0 = ∑ i : Fin d, w i ≫ power t i.val := by
  change (∑ i ∈ Finset.range d, cyclicWord hd w (0 + i) ≫ power t i) = _
  apply Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin d))
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact congrArg Fin.val hij
  · intro j hj
    refine ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩
    apply Fin.ext
    rfl
  · intro i hi
    simp only [Nat.zero_add]
    congr 1
    apply congrArg w
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp hi)

/-- **The original finite-period relation.** This is the actual morphism
\((1-t^d)m-\sum_{i:\operatorname{Fin}(d)}t^i w_i(c)\), using native bundled
endomorphism powers and the original finite word.

Source: derived here. -/
def finiteRelation (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ)
    (w : Fin d → (N ⟶ M)) : PeriodTwo.middle M N ⟶ M :=
  PeriodTwo.first M N ≫ (𝟙 M - ((End.of t) ^ d).asHom) -
    PeriodTwo.second M N ≫ ∑ i : Fin d, w i ≫ ((End.of t) ^ i.val).asHom

/-- **The fold relation is exactly the original finite relation.**
The proved finite-index word sum identifies the model's relation with the
literal original sum and native \(t^d\), not an assumed comparison law.

Source: derived here. -/
theorem relation_cyclic (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) :
    relation M N t (cyclicWord hd w) d = finiteRelation M N t d w := by
  rw [relation, wordSum_cyclic]
  rfl

/-- **Actual chosen-limit kernel model for every positive finite period.**
For \(d>0\), arbitrary modules and the original finite word, actual zero of
the homogeneous left limit gives an isomorphism of the original chosen middle
limit with the actual categorical kernel of the displayed finite relation.
Both directions are the constructed finite backward model.

Source: derived here. -/
def finiteLimitNativeKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limit (finiteTower M N t d hd w) ≅ kernel (finiteRelation M N t d w) := by
  have e := limitNativeKernelIso M N t (cyclicWord hd w) d hd
    (cyclicWord_period hd w) hleft
  simpa only [finiteTower, relation_cyclic] using e

/-- **Native finite-kernel inclusion readout.** The forward kernel
model followed by its actual categorical inclusion is the original index-zero
middle-limit leg, for every positive finite period and actual left vanishing.

Source: derived here. -/
@[reassoc]
theorem finiteLimitNativeKernelIso_hom_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
      kernel.ι (finiteRelation M N t d w) = limit.π (finiteTower M N t d hd w) (op 0) := by
  simpa only [finiteLimitNativeKernelIso, finiteTower, relation_cyclic] using
    limitNativeKernelIso_hom_ι M N t (cyclicWord hd w) d hd (cyclicWord_period hd w) hleft


/-- **The inverse native kernel model recovers the original initial leg.**
For every actual finite positive word, the backward kernel map followed by
index-zero limit projection is its chosen categorical kernel inclusion.

Source: derived here. -/
@[reassoc]
theorem finiteLimitNativeKernelIso_inv_π_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
      limit.π (finiteTower M N t d hd w) (op 0) = kernel.ι (finiteRelation M N t d w) := by
  rw [← finiteLimitNativeKernelIso_hom_ι M N t d hd w hleft,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.Limits.PeriodicGeneral
