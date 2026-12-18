/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodicCoordinates
public meta import Mathlib.Tactic

/-!
# Actual kernel model for every positive period

For period \(d>0\), a pair in the finite-relation kernel gives backward
components by the suffix fold of lengths \(d-i\), repeated at indices
\(i=n\bmod d\). The finite relation supplies the wraparound step.

The coherent product is lifted to the actual chosen middle limit. Under zero
of the original homogeneous left limit, actual period \(d\) and finite backwards
iteration give the reverse initial-leg kernel map and both inverse laws.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Positive-period successor remainder.** For \(d>0\), the next
remainder is zero at the wraparound index and otherwise the current remainder
plus one. The period-one case is included.

Source: derived here. -/
theorem succ_mod (n d : ℕ) (hd : 0 < d) :
    (n + 1) % d = if n % d + 1 = d then 0 else n % d + 1 := by
  by_cases hd1 : d = 1
  · subst d
    simp
  have h1 : 1 < d := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
  by_cases hn : n % d + 1 = d
  · simp [hn]
  · have hlt : n % d + 1 < d := by
      have hr := Nat.mod_lt n hd
      omega
    simp [hn, Nat.mod_eq_of_lt hlt]

/-- **Backward suffix step.** For \(i<d\), the suffix fold of length
\(d-i\) is \(t\) applied to the next suffix, plus the actual word map \(w_i\).

Source: derived here. -/
theorem backFold_suffix (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d i : ℕ) (hi : i < d) :
    backFold M N t w (d - i) i =
      backFold M N t w (d - (i + 1)) (i + 1) ≫ t + PeriodTwo.second M N ≫ w i := by
  have hlen : d - i = (d - (i + 1)) + 1 := by omega
  rw [hlen, backFold]

/-- **The full fold equals the actual kernel pair's first coordinate.**
The finite-relation kernel condition says precisely \(m=F_d(m,c)\).

Source: derived here. -/
theorem kernel_fullFold (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (z : kernelModule M N t w d) :
    (backFold M N t w d 0).hom z.val = z.val.1 := by
  have hz := z.property
  rw [relation_eq_first_sub_fold] at hz
  change z.val.1 - (backFold M N t w d 0).hom z.val = 0 at hz
  exact (sub_eq_zero.mp hz).symm

/-- **Actual backward periodic component.** At \(i=n\bmod d\), take
\(F_{d-i,i}(m,c)\) as first coordinate and retain the original \(c\).
This is a linear map of the actual finite-relation kernel module.

Source: derived here. -/
def component (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (n : ℕ) :
    kernelModule M N t w d ⟶ PeriodTwo.middle M N :=
  ModuleCat.ofHom
    (((kernelIncl M N t w d ≫ backFold M N t w (d - n % d) (n % d)).hom).prod
      (kernelIncl M N t w d ≫ PeriodTwo.second M N).hom)

/-- **Actual component value.** The constructed component evaluates to
the original suffix-fold value and the unchanged second coordinate.

Source: derived here. -/
@[simp]
theorem component_apply (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d n : ℕ) (z : kernelModule M N t w d) :
    (component M N t w d n).hom z =
      ((backFold M N t w (d - n % d) (n % d)).hom z.val, z.val.2) := rfl

/-- **Initial backward component.** The actual index-zero component is
the original kernel inclusion, by the finite relation itself.

Source: derived here. -/
@[simp]
theorem component_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) :
    component M N t w d 0 = kernelIncl M N t w d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · simpa using kernel_fullFold M N t w d z
  · rfl

/-- **Actual successor coherence of backward components.** For a
positive period and the original periodic word, every backward component
followed by its original triangular bond is the preceding component.
The finite relation proves the wraparound step.

Source: derived here. -/
theorem component_bond (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (n : ℕ) : component M N t w d (n + 1) ≫ bond M N t w n = component M N t w d n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · let i := n % d
    have hi : i < d := Nat.mod_lt n hd
    have hword : w n = w i := periodic_mod w d hd hw n
    have hs : (n + 1) % d = if i + 1 = d then 0 else i + 1 := succ_mod n d hd
    change t.hom ((backFold M N t w (d - (n + 1) % d) ((n + 1) % d)).hom z.val) +
      (w n).hom z.val.2 = (backFold M N t w (d - i) i).hom z.val
    rw [hword, hs]
    by_cases hwrap : i + 1 = d
    · rw [if_pos hwrap]
      have hlen : d - i = 1 := by omega
      have hn : (backFold M N t w d 0).hom z.val = z.val.1 :=
        kernel_fullFold M N t w d z
      have hc : (backFold M N t w (d - i) i).hom z.val =
          t.hom z.val.1 + (w i).hom z.val.2 := by rw [hlen]; rfl
      calc
        t.hom ((backFold M N t w d 0).hom z.val) + (w i).hom z.val.2 =
            t.hom z.val.1 + (w i).hom z.val.2 := by rw [hn]
        _ = (backFold M N t w (d - i) i).hom z.val := hc.symm
    · rw [if_neg hwrap]
      have he := congrArg (fun f : PeriodTwo.middle M N ⟶ M => f.hom z.val)
        (backFold_suffix M N t w d i hi)
      exact he.symm
  · rfl

/-- **The actual coherent kernel product.** Assemble the backward
periodic components into the original middle tower's countable product.

Source: derived here. -/
def kernelProduct (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) :
    kernelModule M N t w d ⟶ sequentialProduct (tower M N t w) :=
  Pi.lift (component M N t w d)

/-- **Native difference vanishes on the backward kernel product.**
Under positive-period word coherence, this follows at every original product
projection from the actual backward successor relation.

Source: derived here. -/
theorem kernelProduct_difference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n) :
    kernelProduct M N t w d ≫ sequentialDifference (tower M N t w) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    ← Category.assoc, tower_step, zero_comp]
  simp only [kernelProduct, Pi.lift_comp_π]
  rw [component_bond M N t w d hd hw, sub_self]

/-- **Actual kernel-to-chosen-limit map.** The native exact limit short
complex lifts the original coherent backward product. No zero-left-limit
hypothesis is needed for this direction.

Source: derived here. -/
def kernelToLimit (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n) :
    kernelModule M N t w d ⟶ limit (tower M N t w) :=
  (sequentialLimitShortComplex_exact (tower M N t w)).lift
    (kernelProduct M N t w d) (kernelProduct_difference M N t w d hd hw)

/-- **Every original chosen-limit leg of the backward map.** Its
\(n\)-th actual limit leg is exactly the constructed periodic component.

Source: derived here. -/
@[reassoc]
theorem kernelToLimit_π (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n) (n : ℕ) :
    kernelToLimit M N t w d hd hw ≫ limit.π (tower M N t w) (op n) =
      component M N t w d n := by
  rw [← sequentialLimitToProduct_π, ← Category.assoc]
  change ((sequentialLimitShortComplex_exact _).lift _ _ ≫
    sequentialLimitToProduct _) ≫ _ = _
  rw [ShortComplex.Exact.lift_f]
  exact Pi.lift_comp_π _ n

/-- **The original initial leg satisfies the finite relation.** Actual
period \(d\), earned from zero of the homogeneous left limit, identifies
the terminal leg in the full backwards recurrence with the initial leg.

Source: derived here. -/
theorem initial_relation_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (x : limit (tower M N t w)) :
    (relation M N t w d).hom ((limit.π (tower M N t w) (op 0)).hom x) = 0 := by
  have hf := first_backFold M N t w d 0 x
  have hp := first_periodic M N t w d hw hleft 0 x
  simp only [Nat.zero_add] at hf hp
  rw [← hp] at hf
  rw [relation_eq_first_sub_fold]
  change (firstCoordinate M N t w 0).hom x -
    (backFold M N t w d 0).hom
      ((firstCoordinate M N t w 0).hom x, (secondCoordinate M N t w 0).hom x) = 0
  exact sub_eq_zero.mpr hf

/-- **Actual chosen-limit-to-kernel map.** Under the original word
periodicity and actual zero-left-limit hypothesis, the index-zero native
limit leg gives an element of the explicit finite-relation kernel.

Source: derived here. -/
def limitToKernel (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limit (tower M N t w) ⟶ kernelModule M N t w d :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨(limit.π (tower M N t w) (op 0)).hom x,
        initial_relation_zero M N t w d hw hleft x⟩
      map_add' := by intro x y; apply Subtype.ext; exact (limit.π _ (op 0)).hom.map_add x y
      map_smul' := by intro r x; apply Subtype.ext; exact (limit.π _ (op 0)).hom.map_smul r x }

/-- **Recovery of each original kernel pair.** The backward map and
initial-leg kernel map compose to the identity on the actual kernel module.

Source: derived here. -/
theorem kernelToLimit_limitToKernel (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    kernelToLimit M N t w d hd hw ≫ limitToKernel M N t w d hw hleft =
      𝟙 (kernelModule M N t w d) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (kernelToLimit M N t w d hd hw ≫ limit.π (tower M N t w) (op 0)).hom z = z.val
  rw [kernelToLimit_π, component_zero]
  rfl

/-- **Recovery of every actual middle-limit element.** Reduce its
original index to a remainder using the earned period, then recover that leg
by finite backward iteration from the terminal leg \(d\), which equals leg zero.

Source: derived here. -/
theorem limitToKernel_kernelToLimit (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limitToKernel M N t w d hw hleft ≫ kernelToLimit M N t w d hd hw =
      𝟙 (limit (tower M N t w)) := by
  apply limit.hom_ext
  intro j
  change (limitToKernel M N t w d hw hleft ≫ kernelToLimit M N t w d hd hw) ≫
    limit.π (tower M N t w) (op j.unop) = 𝟙 _ ≫ limit.π _ (op j.unop)
  rw [Category.assoc, kernelToLimit_π, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · let i := j.unop % d
    have hi : i < d := Nat.mod_lt j.unop hd
    have hp : (firstCoordinate M N t w j.unop).hom x =
        (firstCoordinate M N t w i).hom x :=
      periodic_mod (fun n => (firstCoordinate M N t w n).hom x) d hd
        (fun n => (first_periodic M N t w d hw hleft n x).symm) j.unop
    have hf := first_backFold M N t w (d - i) i x
    have hlen : i + (d - i) = d := by omega
    rw [hlen, ← first_periodic M N t w d hw hleft 0 x] at hf
    exact hf.symm.trans hp.symm
  · exact (second_constant M N t w j.unop x).symm

/-- **Actual positive-period finite-relation module model.** For every
\(d>0\), an original periodic word and actual zero homogeneous left limit give
an isomorphism of the original middle limit with the explicit module kernel.
Both maps and inverse laws are constructed from actual native limit legs.

Source: derived here. -/
def limitKernelModuleIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limit (tower M N t w) ≅ kernelModule M N t w d where
  hom := limitToKernel M N t w d hw hleft
  inv := kernelToLimit M N t w d hd hw
  hom_inv_id := limitToKernel_kernelToLimit M N t w d hd hw hleft
  inv_hom_id := kernelToLimit_limitToKernel M N t w d hd hw hleft

/-- **The actual chosen categorical kernel model.** The native ModuleCat
kernel comparison turns the earned concrete module-kernel model into the
actual categorical kernel of \((1-t^d)m-\sum_{i<d}t^i w_i(c)\).

Source: derived here. -/
def limitNativeKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limit (tower M N t w) ≅ kernel (relation M N t w d) :=
  limitKernelModuleIso M N t w d hd hw hleft ≪≫
    (ModuleCat.kernelIsoKer (relation M N t w d)).symm


/-- **The native finite-relation inclusion is the actual initial leg.**
For the earned positive-period kernel model, its forward map followed by the
chosen native kernel inclusion is exactly the original index-zero limit leg.

Source: derived here. -/
@[reassoc]
theorem limitNativeKernelIso_hom_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (limitNativeKernelIso M N t w d hd hw hleft).hom ≫
      kernel.ι (relation M N t w d) = limit.π (tower M N t w) (op 0) := by
  change (limitToKernel M N t w d hw hleft ≫
    (ModuleCat.kernelIsoKer (relation M N t w d)).inv) ≫ _ = _
  rw [Category.assoc, ModuleCat.kernelIsoKer_inv_kernel_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl


/-- **Closed-form value of every backward component.** For the original
kernel pair \((m,c)\), its component at \(n\) has first coordinate
\(t^{d-i}m+\sum_{j<d-i}t^j w_{i+j}(c)\), with \(i=n\bmod d\), and second
coordinate \(c\). The finite backward formula supplies this readout.

Source: derived here. -/
theorem component_closed_apply (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d n : ℕ) (z : kernelModule M N t w d) :
    (component M N t w d n).hom z =
      ((power t (d - n % d)).hom z.val.1 +
        (wordSum t w (d - n % d) (n % d)).hom z.val.2, z.val.2) := by
  rw [component_apply, backFold_formula]
  rfl

/-- **Every actual native kernel-model inverse component.** The chosen
kernel-to-limit model followed by the original \(n\)-th limit projection is
its native concrete-kernel comparison followed by the explicit backward component.

Source: derived here. -/
@[reassoc]
theorem limitNativeKernelIso_inv_π (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (n : ℕ) :
    (limitNativeKernelIso M N t w d hd hw hleft).inv ≫
      limit.π (tower M N t w) (op n) =
    (ModuleCat.kernelIsoKer (relation M N t w d)).hom ≫ component M N t w d n := by
  change ((ModuleCat.kernelIsoKer (relation M N t w d)).hom ≫
    kernelToLimit M N t w d hd hw) ≫ _ = _
  rw [Category.assoc, kernelToLimit_π]

end CategoryTheory.Limits.PeriodicGeneral
