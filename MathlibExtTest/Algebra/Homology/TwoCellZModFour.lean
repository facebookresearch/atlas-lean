/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwoCellHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic

/-!
# A finite complex over the integers modulo four

The two-cell complex $K=(\mathbb Z/4\xrightarrow{2}\mathbb Z/4)$ has nonzero
homology at both vertices. Multiplication by $2$ is a nonzero chain map homotopic
to zero; multiplication by $3$ is a nonidentity chain automorphism inducing the
identity on homology. The kernel and cokernel charts retain the actual classes
$2$ and $[1]$, respectively.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.TwoCell.ZModFour

abbrev R := ZMod 4

abbrev M : ModuleCat.{0} R := ModuleCat.of R R

/-- **Multiplication by an actual residue.** The morphism $\mu_r$ is multiplication
by $r$ on the regular $\mathbb Z/4$-module.

Source: derived here.
-/
def scalar (r : R) : M ⟶ M := r • 𝟙 M

@[simp] lemma scalar_apply (r x : R) : scalar r x = r * x := by
  simp [scalar]

@[simp] lemma scalar_zero : scalar 0 = 0 := by simp [scalar]

@[simp] lemma scalar_one : scalar 1 = 𝟙 M := by simp [scalar]

@[simp] lemma scalar_add (r s : R) : scalar (r + s) = scalar r + scalar s :=
  add_smul r s (𝟙 M)

@[simp] lemma scalar_comp (r s : R) : scalar r ≫ scalar s = scalar (r * s) := by
  ext x
  simp [mul_assoc, mul_comm, mul_left_comm]

lemma scalar_two_sq : scalar 2 ≫ scalar 2 = 0 := by
  rw [scalar_comp, show (2 : R) * 2 = 0 by decide, scalar_zero]

lemma scalar_comm (r s : R) : scalar r ≫ scalar s = scalar s ≫ scalar r := by
  simp only [scalar_comp, mul_comm]

/-- **The original finite complex.** Its differential is multiplication by $2$,
with one copy of the regular module at each vertex.

Source: derived here.
-/
def complex : HomologicalComplex (ModuleCat.{0} R) shape := constant M (scalar 2)

/-- **Actual scalar chain maps.** The same scalar acts at both vertices and
commutes with the original differential.

Source: derived here.
-/
def action (r : R) : complex ⟶ complex := map (scalar r) (scalar_comm 2 r)

@[simp] lemma action_f (r : R) (i : Fin 2) : (action r).f i = scalar r := rfl

@[simp] lemma action_zero : action 0 = 0 := by ext i; simp

@[simp] lemma action_one : action 1 = 𝟙 complex := by ext i; simp

@[simp] lemma action_add (r s : R) : action (r + s) = action r + action s := by
  ext i
  simp

@[simp] lemma action_comp (r s : R) : action r ≫ action s = action (r * s) := by
  ext i
  simp

/-- **The original scalar-two contraction.** The component $h_{1,0}=1$ gives an
actual chain homotopy from multiplication by $2$ to zero.

Source: derived here.
-/
def twoNullHomotopy : Homotopy (action 2) 0 := differentialNullHomotopy M (scalar 2)

lemma homology_two (i : Fin 2) : homologyMap (action 2) i = 0 := by
  simpa using twoNullHomotopy.homologyMap_eq i

/-- **Scalar three acts identically on homology.** The equation $3=1+2$ and the
explicit scalar-two homotopy give the identity on both homology objects.

Source: derived here.
-/
lemma homology_three (i : Fin 2) : homologyMap (action 3) i = 𝟙 _ := by
  rw [show (3 : R) = 1 + 2 by decide, action_add, homologyMap_add,
    action_one, homologyMap_id, homology_two, add_zero]

lemma action_two_sq : action 2 ≫ action 2 = 0 := by
  rw [action_comp, show (2 : R) * 2 = 0 by decide, action_zero]

lemma action_three_sq : action 3 ≫ action 3 = 𝟙 complex := by
  rw [action_comp, show (3 : R) * 3 = 1 by decide, action_one]

/-- **The actual nonidentity involution.** Both inverse arrows are scalar three.

Source: derived here.
-/
def threeIso : complex ≅ complex where
  hom := action 3
  inv := action 3
  hom_inv_id := action_three_sq
  inv_hom_id := action_three_sq

lemma scalar_two_ne_zero : scalar 2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : M ⟶ M => f (1 : R)) h
  have hn : (2 : R) ≠ 0 := by decide
  exact hn (by simpa using h1)

lemma scalar_three_ne_id : scalar 3 ≠ 𝟙 M := by
  intro h
  have h1 := congrArg (fun f : M ⟶ M => f (1 : R)) h
  have hn : (3 : R) ≠ 1 := by decide
  exact hn (by simpa using h1)

lemma action_two_ne_zero : action 2 ≠ 0 := by
  intro h
  apply scalar_two_ne_zero
  simpa using congrArg (fun f : complex ⟶ complex => f.f 0) h

lemma action_three_ne_id : action 3 ≠ 𝟙 complex := by
  intro h
  apply scalar_three_ne_id
  simpa using congrArg (fun f : complex ⟶ complex => f.f 0) h

lemma scalar_two_not_mono : ¬ Mono (scalar 2) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (scalar 2)).1 h
  have h20 : (2 : R) = 0 := hi (by decide : scalar 2 (2 : R) = scalar 2 0)
  exact (by decide : (2 : R) ≠ 0) h20

lemma scalar_two_not_epi : ¬ Epi (scalar 2) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (scalar 2)).1 h (1 : R)
  have hn : ∀ x : R, (2 : R) * x ≠ 1 := by decide
  exact hn x (by simpa using hx)

/-- **The original nonzero kernel element.** The kernel of multiplication by $2$
contains the residue $2$, which is nonzero in the regular module.

Source: derived here.
-/
def twoKernel : kernel (scalar 2) :=
  (kernel.lift (scalar 2) (scalar 2) scalar_two_sq).hom (1 : R)

lemma twoKernel_inclusion : kernel.ι (scalar 2) twoKernel = (2 : R) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : R))
    (kernel.lift_ι (scalar 2) (scalar 2) scalar_two_sq)
  simpa [twoKernel] using h

lemma twoKernel_ne_zero : twoKernel ≠ 0 := by
  intro h
  have h2 := twoKernel_inclusion
  rw [h, map_zero] at h2
  exact (by decide : (0 : R) ≠ 2) h2

/-- **The original nonzero cokernel class.** The residue $1$ defines a class in the
cokernel of multiplication by $2$.

Source: derived here.
-/
def oneCokernel : cokernel (scalar 2) := cokernel.π (scalar 2) (1 : R)

lemma oneCokernel_ne_zero : oneCokernel ≠ 0 := by
  intro h
  have hq := congrArg ((ModuleCat.cokernelIsoRangeQuotient (scalar 2)).hom) h
  have hm : (1 : R) ∈ LinearMap.range (scalar 2).hom := by
    apply Submodule.Quotient.mk_eq_zero.mp
    simpa [oneCokernel, ← ModuleCat.comp_apply,
      ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom] using hq
  obtain ⟨x, hx⟩ := hm
  have hn : ∀ x : R, (2 : R) * x ≠ 1 := by decide
  exact hn x (by simpa using hx)

/-- **The actual degree-zero homology element.** Transport the original kernel
residue $2$ through the inverse canonical kernel chart.

Source: derived here.
-/
def classZero : complex.homology 0 := (homologyZeroIso M (scalar 2)).inv twoKernel

/-- **The actual degree-one homology element.** Transport the original quotient
class of $1$ through the inverse canonical cokernel chart.

Source: derived here.
-/
def classOne : complex.homology 1 := (homologyOneIso M (scalar 2)).inv oneCokernel

lemma classZero_ne_zero : classZero ≠ 0 := by
  intro h
  have h' := congrArg (homologyZeroIso M (scalar 2)).hom h
  apply twoKernel_ne_zero
  simpa [classZero, ← ModuleCat.comp_apply] using h'

lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have h' := congrArg (homologyOneIso M (scalar 2)).hom h
  apply oneCokernel_ne_zero
  simpa [classOne, ← ModuleCat.comp_apply] using h'

lemma homology_zero_not_isZero : ¬ IsZero (complex.homology 0) := by
  intro h
  have hid := h.eq_of_src (𝟙 (complex.homology 0)) 0
  have hc := congrArg (fun f : complex.homology 0 ⟶ complex.homology 0 => f classZero) hid
  exact classZero_ne_zero (by simpa using hc)

lemma homology_one_not_isZero : ¬ IsZero (complex.homology 1) := by
  intro h
  have hid := h.eq_of_src (𝟙 (complex.homology 1)) 0
  have hc := congrArg (fun f : complex.homology 1 ⟶ complex.homology 1 => f classOne) hid
  exact classOne_ne_zero (by simpa using hc)

/-- **The same complex in integer degrees.** Extension by zero preserves both
original homology objects and their scalar actions.

Source: derived here.
-/
def integerComplex : CochainComplex (ModuleCat.{0} R) ℤ := cochain M (scalar 2)

lemma integerComplex_zero_term (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsZero (integerComplex.X n) := cochain_isZero M (scalar 2) n h0 h1

def integerAction (r : R) : integerComplex ⟶ integerComplex :=
  extendMap (action r) integerEmbedding

lemma integer_homology_two (i : Fin 2) :
    homologyMap (integerAction 2) (i.val : ℤ) = 0 := by
  apply (cancel_mono (cochainHomologyIso M (scalar 2) i).hom).1
  simpa [integerAction, cochainHomologyIso, homology_two] using
    extendHomologyIso_hom_naturality (action 2) integerEmbedding (show _ = _ from rfl)

lemma integer_homology_three (i : Fin 2) :
    homologyMap (integerAction 3) (i.val : ℤ) = 𝟙 _ := by
  apply (cancel_mono (cochainHomologyIso M (scalar 2) i).hom).1
  simpa [integerAction, cochainHomologyIso, homology_three] using
    extendHomologyIso_hom_naturality (action 3) integerEmbedding (show _ = _ from rfl)

-- Nonzero chain map, zero homology action, and actual two nonzero homology objects.
example : action 2 ≠ 0 := action_two_ne_zero
example : homologyMap (action 2) 0 = 0 := homology_two 0
example : homologyMap (action 2) 1 = 0 := homology_two 1
example : ¬ Mono (scalar 2) := scalar_two_not_mono
example : ¬ Epi (scalar 2) := scalar_two_not_epi
example : classZero ≠ 0 := classZero_ne_zero
example : classOne ≠ 0 := classOne_ne_zero
example : ¬ IsZero (complex.homology 0) := homology_zero_not_isZero
example : ¬ IsZero (complex.homology 1) := homology_one_not_isZero

-- Nonidentity chain involution, identity homology action, and literal finite support.
example : action 3 ≠ 𝟙 complex := action_three_ne_id
example : action 3 ≫ action 3 = 𝟙 complex := action_three_sq
example : homologyMap (action 3) 0 = 𝟙 _ := homology_three 0
example : homologyMap (action 3) 1 = 𝟙 _ := homology_three 1
example : IsZero (integerComplex.X (-1)) := integerComplex_zero_term (-1) (by decide) (by decide)
example : IsZero (integerComplex.X 2) := integerComplex_zero_term 2 (by decide) (by decide)
example : homologyMap (integerAction 2) 0 = 0 := integer_homology_two 0
example : homologyMap (integerAction 3) 1 = 𝟙 _ := integer_homology_three 1

end HomologicalComplex.TwoCell.ZModFour
