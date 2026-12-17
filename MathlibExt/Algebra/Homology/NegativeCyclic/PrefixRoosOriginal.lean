/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixTower
public import MathlibExt.Algebra.Homology.SequentialCochainShortExact
public import Mathlib.CategoryTheory.Adjunction.Limits
meta import Lean.Elab.Tactic.Omega

/-!
# The literal original negative-cyclic Roos sequence

The original completed product $N_p$ is the earned limit of its actual
finite-prefix tower $P_N$. The original prefix maps define its inclusion
into $\prod_NP_N$, and the original bonding maps define the difference
$\Delta(x)_N=x_N-\rho_Nx_{N+1}$.

Actual graded sections of the original prefix maps give a section of
each degree of $\Delta$. This proves the literal cochain short exact
sequence $0\to N_p\to\prod_NP_N\to\prod_NP_N\to0$, without an assumed
limit isomorphism or assumed epimorphic difference.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "T" => negativePrefixFunctor K ε p hc hs
local notation "c" => negativePrefixCone K ε p hc hs
local notation "lc" => negativePrefixConeIsLimit K ε p hc hs
local notation "N" => weightedProductComplex K ε hc hs p
local notation "s" => negativePrefixDegreeSection K ε p hc hs
local notation "sh" => negativePrefixDegreeSection_comp K ε p hc hs

/-- **Original product of actual finite negative-cyclic prefixes.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, let $P_N$ be the actual first-$N$-column quotient.
The original tower product is $\mathcal P=\prod_{N\ge0}P_N$ in cochain complexes.

Source: derived here. -/
def negativePrefixProduct : CochainComplex C ℤ :=
  sequentialProduct T

/-- **Literal original identity-minus-restriction difference.**

For the actual original prefix tower $(P_N,\rho_N)$ and product
$\mathcal P=\prod_NP_N$, the difference is
$\Delta:\mathcal P\to\mathcal P$, with $\pi_N\Delta=\pi_N-\rho_N\pi_{N+1}$.

Source: derived here. -/
def negativePrefixDifference : negativePrefixProduct K ε p hc hs ⟶
    negativePrefixProduct K ε p hc hs :=
  sequentialDifference T

/-- **Original coordinate formula of the literal difference.**

For the actual prefix product and original bonding map $\rho_N$,
the literal difference satisfies $\pi_N\Delta=\pi_N-\rho_N\pi_{N+1}$,
using the same original finite-prefix restrictions.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixDifference_π (n : ℕ) :
    negativePrefixDifference K ε p hc hs ≫ Pi.π (fun n => T.obj (op n)) n =
      Pi.π (fun n => T.obj (op n)) n -
        Pi.π (fun n => T.obj (op n)) (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op :=
  sequentialDifference_π T n

/-- **Original completed cochains included by their actual prefix maps.**

For the original completed product $N_p$ and its actual limiting prefix
cone $(N_p,p_N)$, the map $L:N_p\to\mathcal P$ has coordinates
$\pi_NL=p_N$, without a supplied comparison of limiting points.

Source: derived here. -/
def negativePrefixOriginalToProduct : N ⟶ negativePrefixProduct K ε p hc hs :=
  Pi.lift (fun n : ℕ => c.π.app (op n))

/-- **Original finite-prefix readout of the completed inclusion.**

For the actual original cone and product inclusion $L:N_p\to\mathcal P$,
the exact coordinate readout is $\pi_NL=p_N$ for every $N\ge0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixOriginalToProduct_π (n : ℕ) :
    negativePrefixOriginalToProduct K ε p hc hs ≫ Pi.π (fun n => T.obj (op n)) n =
      c.π.app (op n) :=
  Pi.lift_comp_π _ _

/-- **Original completed inclusion is killed by the literal difference.**

For the actual original prefix cone, its original inclusion and
identity-minus-restriction difference satisfy $\Delta L=0$.
This is exactly the original compatibility $\rho_Np_{N+1}=p_N$.

Source: derived here. -/
theorem negativePrefixOriginalToProduct_difference :
    negativePrefixOriginalToProduct K ε p hc hs ≫ negativePrefixDifference K ε p hc hs = 0 := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, negativePrefixDifference_π, Preadditive.comp_sub,
    negativePrefixOriginalToProduct_π, negativePrefixOriginalToProduct_π_assoc,
    CategoryTheory.Limits.zero_comp]
  rw [c.w (homOfLE (Nat.le_succ n)).op]
  simp

/-- **Actual original-point cochain Roos short complex.**

For the original completed negative-cyclic model, its actual prefix maps
and literal difference form $N_p\xrightarrow{L}\mathcal P\xrightarrow{\Delta}\mathcal P$.
Both maps are retained in their original product coordinates.

Source: derived here. -/
def negativePrefixOriginalRoos : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (negativePrefixOriginalToProduct K ε p hc hs)
    (negativePrefixDifference K ε p hc hs)
    (negativePrefixOriginalToProduct_difference K ε p hc hs)

/-- **Actual graded section of the original degreewise difference.**

For the original prefix tower and its earned graded bonding sections,
the native finite-recursion section of $\Delta^i:\mathcal P^i\to\mathcal P^i$
uses those same sections. No epimorphic-difference hypothesis is supplied.

Source: derived here. -/
def negativePrefixDifferenceDegreeSection (i : ℤ) :
    (negativePrefixProduct K ε p hc hs).X i ⟶ (negativePrefixProduct K ε p hc hs).X i :=
  let e := HomologicalComplex.sequentialProductDegreeIso T i
  e.hom ≫ sequentialRoosSection (HomologicalComplex.sequentialDegreeTower T i)
    (fun n => s n i) ≫ e.inv

/-- **Earned original section identity of the degreewise difference.**

For the actual prefix tower and its original graded sections, the
constructed section $r_i$ satisfies $\Delta^ir_i=1_{\mathcal P^i}$.
This proves surjectivity by an actual section, not by an outcome premise.

Source: derived here. -/
theorem negativePrefixDifferenceDegreeSection_comp (i : ℤ) :
    negativePrefixDifferenceDegreeSection K ε p hc hs i ≫
      (negativePrefixDifference K ε p hc hs).f i = 𝟙 _ := by
  let e := HomologicalComplex.sequentialProductDegreeIso T i
  have hd : (negativePrefixDifference K ε p hc hs).f i =
      e.hom ≫ sequentialDifference (HomologicalComplex.sequentialDegreeTower T i) ≫ e.inv := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact HomologicalComplex.sequentialProductDegreeIso_difference T i
  rw [negativePrefixDifferenceDegreeSection, hd]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    sequentialRoosSection_comp_difference _ _ (fun n => sh n i),
    Category.id_comp, Iso.hom_inv_id]

/-- **Earned epimorphy of the actual cochain difference.**

For the original negative-cyclic prefix tower, the literal cochain
difference $\Delta:\mathcal P\to\mathcal P$ is epic because the original
graded bonding sections give actual right inverses in every cochain degree.

Source: derived here. -/
theorem negativePrefixDifference_epi : Epi (negativePrefixDifference K ε p hc hs) :=
  HomologicalComplex.sequentialCochainDifference_epi T s sh

/-- **Earned chosen-limit comparison from the actual original prefix cone.**

For the original completed product $N_p$ and its actual limiting cone,
the unique limit comparison is $N_p\cong\lim_NP_N$.
It is constructed from the earned cone, not supplied as a hypothesis.

Source: derived here. -/
def negativePrefixOriginalChosenLimitIso :
    letI := negativePrefixHasLimit K ε p hc hs
    N ≅ limit T := by
  letI := negativePrefixHasLimit K ε p hc hs
  exact lc.conePointUniqueUpToIso (limit.isLimit T)

/-- **Exact literal original-point cochain Roos sequence.**

For the actual completed product $N_p$, its original prefix inclusion and
literal difference form a short exact sequence
$0\to N_p\xrightarrow{L}\mathcal P\xrightarrow{\Delta}\mathcal P\to0$.
Only Abelian structure and countable products are required here.

Source: derived here. -/
theorem negativePrefixOriginalRoos_shortExact :
    (negativePrefixOriginalRoos K ε p hc hs).ShortExact := by
  letI := negativePrefixHasLimit K ε p hc hs
  let e := negativePrefixOriginalChosenLimitIso K ε p hc hs
  have hL : e.hom ≫ sequentialLimitToProduct T =
      negativePrefixOriginalToProduct K ε p hc hs := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, sequentialLimitToProduct_π,
      negativePrefixOriginalToProduct_π]
    exact IsLimit.conePointUniqueUpToIso_hom_comp lc (limit.isLimit T) (op n)
  have hnative := HomologicalComplex.sequentialCochainRoos_shortExact T s sh
  let iso : sequentialLimitShortComplex T ≅ negativePrefixOriginalRoos K ε p hc hs :=
    ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
      (by
        change e.inv ≫ negativePrefixOriginalToProduct K ε p hc hs =
          sequentialLimitToProduct T ≫ 𝟙 _
        rw [← hL, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id])
      (by simp [negativePrefixOriginalRoos, negativePrefixDifference])
  exact ShortComplex.shortExact_of_iso iso hnative

end CochainComplex.NegativeCyclic
