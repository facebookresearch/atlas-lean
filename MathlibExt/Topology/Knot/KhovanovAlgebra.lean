/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Khovanov's graded rank-two Frobenius algebra

The algebra $A_R = R[X]/(X^2)$ over a commutative ring $R$, with basis $v_+ = 1$ and $v_- = X$
of quantum degrees $+1$ and $-1$, and the unit, counit, multiplication and comultiplication that
Khovanov homology assigns to the elementary cobordisms. For $R = \mathbb{Z}$ this is Khovanov's
algebra $A$; for a general $R$ it is the algebra Khovanov's construction uses over $R$. Gradings
are families of submodules indexed by `ℤ` (homogeneous components), with the degree shift, the
grading of a tensor product, the graded rank and homogeneous maps of a given degree.

* `ZGrading.shift 𝒱 k`: the degree shift $M\{k\}$, $(M\{k\})_j = M_{j - k}$.
* `ZGrading.IsHomogeneousOfDegree 𝒱 𝒲 d f`: `f` raises degrees by `d`.
* `ZGrading.tensor 𝒱 𝒲`: the grading of a tensor product, $\deg(v \otimes w) = \deg v + \deg w$.
* `ZGrading.base R`: the ring `R` concentrated in degree `0`.
* `ZGrading.rank 𝒱`: the graded rank $\sum_j \operatorname{rank}(M_j)\, q^j$.
* `KhovanovAlgebra R`, `KhovanovAlgebra.X`, `KhovanovAlgebra.grading`, `KhovanovAlgebra.unit`,
  `KhovanovAlgebra.counit`, `KhovanovAlgebra.mul`, `KhovanovAlgebra.comul`: the algebra and its
  structure.

The identities these maps satisfy and their degrees are stated in
`WantedExt.Topology.KhovanovAlgebraWanted`.
-/

@[expose] public section

open Polynomial TensorProduct

noncomputable section

namespace MathlibExt.Topology.Knot.Khovanov

namespace ZGrading

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **Degree shift.** For a family $(M_j)_{j \in \mathbb{Z}}$ of submodules of an $R$-module $M$,
the homogeneous components of a $\mathbb{Z}$-grading of $M$, and an integer $k$, the shifted
grading $M\{k\}$ has components $(M\{k\})_j = M_{j - k}$, so that shifting by $k$ raises the degree
of every homogeneous element by $k$ (`ZGrading.mem_shift_add_iff`).

Source: D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom.
Topol. 2 (2002), 337-370, arXiv:math/0201043v3, Definition 3.2 ("$W\{l\}_m := W_{m-l}$"). M.
Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), 359-426,
arXiv:math/9908171v2, §2.1, uses the opposite convention $N\{n\}_i = N_{i+n}$. -/
def shift (𝒱 : ℤ → Submodule R M) (k : ℤ) : ℤ → Submodule R M :=
  fun j ↦ 𝒱 (j - k)

/-- **Shifting raises degrees.** Shifting a grading by $k$ raises the degree of every homogeneous
element by $k$: an element $x$ lies in $M_j$ exactly when it lies in $(M\{k\})_{j + k}$.

Source: derived here. -/
theorem mem_shift_add_iff (𝒱 : ℤ → Submodule R M) (k j : ℤ) (x : M) :
    x ∈ shift 𝒱 k (j + k) ↔ x ∈ 𝒱 j := by
  simp [shift]

/-- **Homogeneous maps of a given degree.** For $\mathbb{Z}$-gradings $(V_j)$ of $V$ and $(W_j)$
of $W$, given by families of submodules, a linear map $f : V \to W$ is homogeneous of degree $d$
when $f(V_j) \subseteq W_{j + d}$ for every $j \in \mathbb{Z}$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §2.2 ("a map $f$ between two graded $R$-modules $V = \oplus V_n$
and $W = \oplus W_n$ has degree $k$ if $f(x) \in W_{n+k}$ whenever $x \in V_n$"). -/
def IsHomogeneousOfDegree (𝒱 : ℤ → Submodule R M) (𝒲 : ℤ → Submodule R N) (d : ℤ)
    (f : M →ₗ[R] N) : Prop :=
  ∀ j : ℤ, ∀ x ∈ 𝒱 j, f x ∈ 𝒲 (j + d)

/-- **Grading of a tensor product.** For $\mathbb{Z}$-gradings $(V_i)$ of $V$ and $(W_k)$ of $W$,
the degree-$j$ component of $V \otimes_R W$ is the submodule spanned by the tensors
$v \otimes w$ with $v \in V_i$, $w \in W_k$ and $i + k = j$, so that
$\deg(v \otimes w) = \deg v + \deg w$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §2.2, (17). -/
def tensor (𝒱 : ℤ → Submodule R M) (𝒲 : ℤ → Submodule R N) : ℤ → Submodule R (M ⊗[R] N) :=
  fun j ↦ ⨆ (p : ℤ × ℤ) (_ : p.1 + p.2 = j), Submodule.map₂ (TensorProduct.mk R M N) (𝒱 p.1) (𝒲 p.2)

variable (R) in
/-- **The ground ring in degree zero.** The grading of $R$, as a module over itself, whose
degree-$0$ component is $R$ and whose other components are zero.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1 (the base ring $\mathbb{Z}$, of which the unit and counit of
$A$ are graded maps) and (7) ($\deg(1) = 0$). -/
def base : ℤ → Submodule R R :=
  fun j ↦ if j = 0 then ⊤ else ⊥

/-- **Graded rank.** For a $\mathbb{Z}$-grading $(M_j)$ of an $R$-module, the Laurent polynomial
$\sum_j \operatorname{rank}_R(M_j)\, q^j$, where $\operatorname{rank}_R$ is `Module.finrank` and
the sum is a finite sum (`finsum`). It is the graded dimension when every component is free of
finite rank and only finitely many are nonzero; `Module.finrank` is `0` on a component that is not
of finite rank, and the sum is `0` when infinitely many terms are nonzero.

Source: D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom.
Topol. 2 (2002), 337-370, arXiv:math/0201043v3, Definition 3.1 (graded dimension
$\operatorname{qdim} W := \sum_m q^m \dim W_m$, for graded vector spaces). -/
def rank (𝒱 : ℤ → Submodule R M) : LaurentPolynomial ℤ :=
  ∑ᶠ j : ℤ, (Module.finrank R (𝒱 j) : ℤ) • LaurentPolynomial.T j

end ZGrading

variable (R : Type*) [CommRing R]

/-- **Khovanov's algebra over a commutative ring.** For a commutative ring $R$, the commutative
$R$-algebra $A_R = R[X]/(X^2)$ (`AdjoinRoot (X ^ 2)`), with $v_+ = 1$ and $v_- = X$ (that they
form a basis is `KhovanovAlgebra.isGraded`). For $R = \mathbb{Z}$ it is Khovanov's algebra
$A = \mathbb{Z}[X]/(X^2)$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §2.2, (11)-(12), and §7.1, (149) (the algebra over $\mathbb{Z}$
spanned by $1$ and $X$ with $X^2 = 0$); D. Bar-Natan, *On Khovanov's categorification of the
Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, arXiv:math/0201043v3, §3.1 ($V$ with
basis $v_\pm$). -/
abbrev KhovanovAlgebra : Type _ :=
  AdjoinRoot (X ^ 2 : R[X])

namespace KhovanovAlgebra

/-- The generator $v_- = X$ of $A_R = R[X]/(X^2)$, the class of $X$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1, (149). -/
def X : KhovanovAlgebra R :=
  AdjoinRoot.root _

/-- The coefficient of $X^i$ of an element of $A_R = R[X]/(X^2)$ in the basis $1, X$: the
coefficient of $X^i$ in the remainder of a representative modulo $X^2$.

Source: derived here. -/
def coeff (i : ℕ) : KhovanovAlgebra R →ₗ[R] R :=
  Polynomial.lcoeff R i ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow 2)

/-- **Quantum grading.** The $\mathbb{Z}$-grading of $A_R$ with $v_+ = 1$ in quantum degree $+1$
and $v_- = X$ in quantum degree $-1$: its degree-$1$ component is $R \cdot 1$, its degree-$(-1)$
component is $R \cdot X$, and its other components are zero.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §2.2, (11), and §7.1 (generators $1$ and $X$ in degrees $1$ and
$-1$); D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom.
Topol. 2 (2002), 337-370, arXiv:math/0201043v3, §3.1 ("$v_\pm$ whose degrees are $\pm 1$"). -/
def grading : ℤ → Submodule R (KhovanovAlgebra R) :=
  fun j ↦ if j = 1 then Submodule.span R {1} else if j = -1 then Submodule.span R {X R} else ⊥

/-- **Unit.** The $R$-linear map $\iota : R \to A_R$, $\iota(1) = 1$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1, (151). -/
def unit : R →ₗ[R] KhovanovAlgebra R :=
  Algebra.linearMap R (KhovanovAlgebra R)

/-- **Counit.** The $R$-linear map $\varepsilon : A_R \to R$ with $\varepsilon(1) = 0$ and
$\varepsilon(X) = 1$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1, (151); D. Bar-Natan, *On Khovanov's categorification of the
Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, arXiv:math/0201043v3, Remark 3.4
("$\epsilon(v_+) = 0$, $\epsilon(v_-) = 1$"). -/
def counit : KhovanovAlgebra R →ₗ[R] R :=
  coeff R 1

/-- **Multiplication (merge).** The $R$-linear map $m : A_R \otimes_R A_R \to A_R$,
$m(a \otimes b) = ab$: $m(1 \otimes 1) = 1$, $m(1 \otimes X) = m(X \otimes 1) = X$ and
$m(X \otimes X) = 0$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1, (149); D. Bar-Natan, *On Khovanov's categorification of the
Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, arXiv:math/0201043v3, §3.2, (4). -/
def mul : KhovanovAlgebra R ⊗[R] KhovanovAlgebra R →ₗ[R] KhovanovAlgebra R :=
  LinearMap.mul' R (KhovanovAlgebra R)

/-- **Comultiplication (split).** The $R$-linear map $\Delta : A_R \to A_R \otimes_R A_R$ with
$\Delta(1) = 1 \otimes X + X \otimes 1$ and $\Delta(X) = X \otimes X$.

Source: M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000),
359-426, arXiv:math/9908171v2, §7.1, (150); D. Bar-Natan, *On Khovanov's categorification of the
Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, arXiv:math/0201043v3, §3.2, (5). -/
def comul : KhovanovAlgebra R →ₗ[R] KhovanovAlgebra R ⊗[R] KhovanovAlgebra R :=
  (coeff R 0).smulRight (1 ⊗ₜ X R + X R ⊗ₜ 1) + (coeff R 1).smulRight (X R ⊗ₜ X R)

-- `X ^ 2 = 0` in `A_R`.
@[simp]
theorem X_sq : X R ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : R[X])
  rwa [Polynomial.eval₂_X_pow] at h

theorem coeff_one_zero : coeff R 0 1 = 1 := by
  nontriviality R
  have h : (1 : R[X]) %ₘ (Polynomial.X ^ 2) = 1 :=
    (Polynomial.modByMonic_eq_self_iff (monic_X_pow 2)).2 (by
      rw [degree_one, degree_X_pow]; exact_mod_cast (by norm_num : (0 : ℕ) < 2))
  simp only [coeff, LinearMap.coe_comp, Function.comp_apply]
  rw [show (1 : KhovanovAlgebra R) = AdjoinRoot.mk _ 1 from (map_one _).symm,
    AdjoinRoot.modByMonicHom_mk, h, Polynomial.lcoeff_apply, Polynomial.coeff_one]
  simp

theorem coeff_one_one : coeff R 1 1 = 0 := by
  nontriviality R
  have h : (1 : R[X]) %ₘ (Polynomial.X ^ 2) = 1 :=
    (Polynomial.modByMonic_eq_self_iff (monic_X_pow 2)).2 (by
      rw [degree_one, degree_X_pow]; exact_mod_cast (by norm_num : (0 : ℕ) < 2))
  simp only [coeff, LinearMap.coe_comp, Function.comp_apply]
  rw [show (1 : KhovanovAlgebra R) = AdjoinRoot.mk _ 1 from (map_one _).symm,
    AdjoinRoot.modByMonicHom_mk, h, Polynomial.lcoeff_apply, Polynomial.coeff_one]
  simp

theorem coeff_X_zero : coeff R 0 (X R) = 0 := by
  nontriviality R
  have h : (Polynomial.X : R[X]) %ₘ (Polynomial.X ^ 2) = Polynomial.X :=
    (Polynomial.modByMonic_eq_self_iff (monic_X_pow 2)).2 (by
      rw [degree_X, degree_X_pow]; exact_mod_cast (by norm_num : (1 : ℕ) < 2))
  simp [coeff, X, ← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk, h]

theorem coeff_X_one : coeff R 1 (X R) = 1 := by
  nontriviality R
  have h : (Polynomial.X : R[X]) %ₘ (Polynomial.X ^ 2) = Polynomial.X :=
    (Polynomial.modByMonic_eq_self_iff (monic_X_pow 2)).2 (by
      rw [degree_X, degree_X_pow]; exact_mod_cast (by norm_num : (1 : ℕ) < 2))
  simp [coeff, X, ← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk, h]

@[simp]
theorem unit_apply (r : R) : unit R r = algebraMap R (KhovanovAlgebra R) r :=
  rfl

@[simp]
theorem counit_one : counit R 1 = 0 :=
  coeff_one_one R

@[simp]
theorem counit_X : counit R (X R) = 1 :=
  coeff_X_one R

@[simp]
theorem mul_tmul (a b : KhovanovAlgebra R) : mul R (a ⊗ₜ b) = a * b :=
  LinearMap.mul'_apply

@[simp]
theorem comul_one : comul R 1 = 1 ⊗ₜ X R + X R ⊗ₜ 1 := by
  simp [comul, coeff_one_zero, coeff_one_one]

@[simp]
theorem comul_X : comul R (X R) = X R ⊗ₜ X R := by
  simp [comul, coeff_X_zero, coeff_X_one]

end KhovanovAlgebra

end MathlibExt.Topology.Knot.Khovanov
