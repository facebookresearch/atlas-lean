/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixTower
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModels

/-!
# Milnor maps on the original negative-cyclic completion

The original completed negative-cyclic complex is the limit of its actual
finite coefficient prefixes. Their bonding maps have the computed
degreewise zero-extension sections. Exact countable products therefore give
the native Milnor short exact sequence

$$
0\longrightarrow\varprojlim{}^1 H^{n-1}(P_N)
\longrightarrow H^n(\mathsf{NC}(p))
\longrightarrow\varprojlim H^n(P_N)\longrightarrow0.
$$

The middle term is the original completed complex, and the right map has
exactly its original finite-prefix homology projections. The derived-limit
term is retained; its vanishing is not an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "T" => negativePrefixFunctor K ε p hc hs
local notation "c" => negativePrefixCone K ε p hc hs
local notation "lc" => negativePrefixConeIsLimit K ε p hc hs
local notation "s" => negativePrefixDegreeSection K ε p hc hs
local notation "sh" => negativePrefixDegreeSection_comp K ε p hc hs
local notation "NC" => weightedProductComplex K ε hc hs p

local instance negativeMilnorObjectTowerHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- **Native Milnor sequence of the original completed complex.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

The original-point Milnor short complex is $\lim^1_NH^{n-1}(P_N)\longrightarrow
H^n(N_p)\longrightarrow\lim_NH^n(P_N)$.

Source: derived here. -/
def negativeCyclicMilnor (n : ℤ) : ShortComplex C :=
  letI := negativePrefixHasLimit K ε p hc hs
  HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc n

/-- **Exactness of the original negative-cyclic Milnor sequence.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

The actual sequence is short exact: $0\to\lim^1_NH^{n-1}(P_N)\to H^n(N_p)\to\lim_NH^n(P_N)\to0$.
No vanishing of its left term is assumed.

Source: derived here. -/
theorem negativeCyclicMilnor_shortExact (n : ℤ) :
    (negativeCyclicMilnor K ε p hc hs n).ShortExact := by
  letI := negativePrefixHasLimit K ε p hc hs
  exact HomologicalComplex.sequentialCochainMilnorOriginal_shortExact T s sh c lc n

/-- **Actual middle homology object.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

The middle term of the actual Milnor short complex is exactly $H^n(N_p)$, retaining the original
completed product model.

Source: derived here. -/
theorem negativeCyclicMilnor_X₂ (n : ℤ) :
    (negativeCyclicMilnor K ε p hc hs n).X₂ = NC.homology n :=
  rfl

/-- **Original homology tower of finite coefficient prefixes.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

The actual homology tower is $N\mapsto H^n(P_N)$, with original bonding maps $H^n(\rho_N)$.

Source: derived here. -/
abbrev negativePrefixHomologyTower (n : ℤ) : ℕᵒᵖ ⥤ C :=
  HomologicalComplex.sequentialCochainHomologyTower T n

/-- **Original finite-prefix readout of the Milnor right map.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

For the right map $g_n:H^n(N_p)\to\lim_NH^n(P_N)$ and the limit projection
$\operatorname{ev}_N$, $\operatorname{ev}_Ng_n=H^n(p_N)$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeCyclicMilnor_g_π (n : ℤ) (N : ℕ) :
    (negativeCyclicMilnor K ε p hc hs n).g ≫
        limit.π (negativePrefixHomologyTower K ε p hc hs n) (op N) =
      HomologicalComplex.homologyMap
        ((negativePrefixCone K ε p hc hs).π.app (op N)) n := by
  letI := negativePrefixHasLimit K ε p hc hs
  exact HomologicalComplex.sequentialCochainMilnorOriginal_g_π T s sh c lc n N

/-- **Finite coefficient projection formula for the right map.**

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define $N_p$ and its first-$N$-column quotient $P_N$. The original cone $(N_p,p_N)$ is limiting
and the bonding maps have graded sections. Here $\lim^1$ denotes the countable Roos cokernel.
Write $\rho_N:P_{N+1}\to P_N$ for the original bonding map.

The right map has the finite-prefix readout $\operatorname{ev}_Ng_n=H^n(p_N)$ for the original
quotient $p_N:N_p\to P_N$.

Source: derived here. -/
theorem negativeCyclicMilnor_g_prefix (n : ℤ) (N : ℕ) :
    (negativeCyclicMilnor K ε p hc hs n).g ≫
        limit.π (negativePrefixHomologyTower K ε p hc hs n) (op N) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.countableProductPrefixProjection NC (weightedFamily K p)
          (negativeCyclicPrefixChart K ε p hc hs) (negativePrefixInternal K p)
          (negativePrefixEntry K ε p) (negativeCyclicPrefixRow_chart K ε p hc hs) N) n := by
  simpa only [negativePrefixCone_π] using negativeCyclicMilnor_g_π K ε p hc hs n N

end CochainComplex.NegativeCyclic
