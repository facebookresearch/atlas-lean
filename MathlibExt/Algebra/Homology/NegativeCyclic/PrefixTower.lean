/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixRows
public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixIndex
public import MathlibExt.Algebra.Homology.CountableProductPrefixLimit

/-!
# The actual finite coefficient tower and its completed limit

The original negative-cyclic product supplies the diagonal and earlier-row
maps of the existing finite-prefix construction. Restrict its reversed
integer index to natural prefix lengths. The natural-stage inclusion is
initial, so the original product complex remains the limiting cone point.

Each adjacent prefix restriction has a degreewise section obtained by zero
extension into the original product and projection to the next prefix.
These sections are graded maps; the cochain maps are the original prefix
restrictions and projections.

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

local notation "NC" => weightedProductComplex K ε hc hs p
local notation "X" => weightedFamily K p
local notation "χ" => negativeCyclicPrefixChart K ε p hc hs
local notation "b" => negativePrefixInternal K p
local notation "a" => negativePrefixEntry K ε p
local notation "hr" => negativeCyclicPrefixRow_chart K ε p hc hs

/-- **Original reversed-integer prefix diagram.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

For $z\in\mathbb Z$, let $z_+=\max(z,0)$ be its nonnegative part, regarded as a natural number.
The original diagram on $\mathbb Z^{\mathrm{od}}$ is $z\mapsto P_{z_+}$ with prefix
restrictions.

Source: derived here. -/
def negativePrefixOrdinalFunctor : OrderDual ℤ ⥤ CochainComplex C ℤ :=
  HomologicalComplex.countableProductPrefixFunctor NC X χ b a hr

/-- **Original natural-length prefix tower.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The actual natural-number tower is $N\mapsto P_N$ on $\mathbb N^{\mathrm{op}}$, with bonding
maps $\rho_N$.

Source: derived here. -/
def negativePrefixFunctor : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  negativePrefixIndex ⋙ negativePrefixOrdinalFunctor K ε p hc hs

/-- **Original finite-prefix complex.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The object at $N$ is exactly $P_N$, the original quotient retaining columns $0,\ldots,N-1$.

Source: derived here. -/
theorem negativePrefixFunctor_obj (N : ℕ) :
    (negativePrefixFunctor K ε p hc hs).obj (op N) =
      HomologicalComplex.countableProductPrefix NC X χ b a hr N :=
  rfl

/-- **Original adjacent prefix restriction.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The tower arrow $N+1\to N$ is exactly $\rho_N:P_{N+1}\to P_N$, the original finite-prefix
restriction.

Source: derived here. -/
theorem negativePrefixFunctor_map_succ (N : ℕ) :
    (negativePrefixFunctor K ε p hc hs).map (homOfLE (Nat.le_succ N)).op =
      HomologicalComplex.countableProductPrefixRestriction NC X χ b a hr
        N (N + 1) (Nat.le_succ N) :=
  rfl

/-- **Original negative-cyclic prefix cone.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The original cone has point $N_p$ and legs $p_N:N_p\to P_N$, satisfying $\rho_Np_{N+1}=p_N$.

Source: derived here. -/
def negativePrefixCone : Cone (negativePrefixFunctor K ε p hc hs) :=
  (HomologicalComplex.countableProductPrefixCone NC X χ b a hr).whisker negativePrefixIndex

/-- **Original cochain cone point.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The original cone point is exactly $N_p$, with the original internal-plus-mixed differential.

Source: derived here. -/
theorem negativePrefixCone_pt : (negativePrefixCone K ε p hc hs).pt = NC :=
  rfl

/-- **Original cochain projection at each natural prefix.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The cone leg at $N$ is exactly $p_N:N_p\to P_N$, retaining the first $N$ original columns.

Source: derived here. -/
theorem negativePrefixCone_π (N : ℕ) :
    (negativePrefixCone K ε p hc hs).π.app (op N) =
      HomologicalComplex.countableProductPrefixProjection NC X χ b a hr N :=
  rfl

/-- **Earned limiting property of the original completed product.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The cone $(N_p,p_N)$ is limiting. Every compatible finite-prefix family lifts uniquely to the
original countable product coordinates.

Source: derived here. -/
def negativePrefixConeIsLimit : IsLimit (negativePrefixCone K ε p hc hs) :=
  (Functor.Initial.isLimitWhiskerEquiv negativePrefixIndex
    (HomologicalComplex.countableProductPrefixCone NC X χ b a hr)).symm
      (HomologicalComplex.countableProductPrefixConeIsLimit NC X χ b a hr)

/-- **Limit existence from the original negative-cyclic cone.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The actual tower $(P_N,\rho_N)$ has a limit witnessed by the earned original cone $(N_p,p_N)$.

Source: derived here. -/
def negativePrefixHasLimit : HasLimit (negativePrefixFunctor K ε p hc hs) :=
  HasLimit.mk ⟨negativePrefixCone K ε p hc hs, negativePrefixConeIsLimit K ε p hc hs⟩

/-- **Chosen limit comparison with the original completed product.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The unique original comparison gives $\theta:\lim_NP_N\cong N_p$, from the chosen tower limit to
the completed cochain complex.

Source: derived here. -/
def negativePrefixLimitIso :
    letI := negativePrefixHasLimit K ε p hc hs
    limit (negativePrefixFunctor K ε p hc hs) ≅ NC :=
  letI := negativePrefixHasLimit K ε p hc hs
  IsLimit.conePointUniqueUpToIso (limit.isLimit (negativePrefixFunctor K ε p hc hs))
    (negativePrefixConeIsLimit K ε p hc hs)

/-- **Degreewise zero-extension section of an adjacent prefix.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

In degree $i$, the actual graded section is $s_N^i:P_N^i\to P_{N+1}^i$, extending the prefix by
zero in its new column.

Source: derived here. -/
def negativePrefixDegreeSection (N : ℕ) (i : ℤ) :
    ((negativePrefixFunctor K ε p hc hs).obj (op N)).X i ⟶
      ((negativePrefixFunctor K ε p hc hs).obj (op (N + 1))).X i :=
  HomologicalComplex.productPrefixSection NC X χ N i ≫
    (HomologicalComplex.countableProductPrefixProjection NC X χ b a hr (N + 1)).f i

/-- **Actual split-epi bonding equation in each degree.**

Let $C$ be Abelian with countable products and let original closed square-zero mixed cochains
define $N_p^i=\prod_{n\ge0}K_{p+n}^{i-2n}$. Let $P_N$ retain columns $0,\ldots,N-1$, let
$p_N:N_p\to P_N$ be projection and let $\rho_N:P_{N+1}\to P_N$ be restriction.

The original graded section satisfies $\rho_N^is_N^i=1_{P_N^i}$. This asserts degreewise
splitting, not a cochain-map property.

Source: derived here. -/
theorem negativePrefixDegreeSection_comp (N : ℕ) (i : ℤ) :
    negativePrefixDegreeSection K ε p hc hs N i ≫
        ((negativePrefixFunctor K ε p hc hs).map (homOfLE (Nat.le_succ N)).op).f i = 𝟙 _ := by
  rw [negativePrefixFunctor_map_succ]
  dsimp only [negativePrefixDegreeSection]
  rw [Category.assoc, ← HomologicalComplex.comp_f,
    HomologicalComplex.countableProductPrefixProjection_restriction]
  simp only [HomologicalComplex.countableProductPrefixProjection_f,
    HomologicalComplex.productPrefixSection, HomologicalComplex.productPrefixProjection,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact Pi.finitePrefixSection_projection N (X i)

end CochainComplex.NegativeCyclic
