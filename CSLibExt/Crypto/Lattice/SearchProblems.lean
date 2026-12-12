/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
import MathlibExt.Algebra.Module.ZLattice.SuccessiveMinimaBound

/-!
# Shortest vector, independent vectors and guaranteed distance decoding problems

The approximate search problems $\mathrm{SVP}_\gamma$, $\mathrm{SIVP}_\gamma$,
$\mathrm{GIVP}^{\phi}_\gamma$, $\mathrm{GDD}^{\phi}_\gamma$ and $\mathrm{IncGDD}^{\phi}_{\gamma,g}$
on a lattice given by a basis, each stated as the relation between an input and its acceptable
outputs.

As in `Cslib.Crypto.Lattice.gapSVPAndSIVP`, a lattice is given by a basis
`b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))` of $\mathbb{R}^n$ with the Euclidean norm:
it is the full-rank lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$, written
`Submodule.span ℤ (Set.range b)`. Its first minimum $\lambda_1(L)$ is `ZLattice.firstMinimum L`
and its $n$-th successive minimum $\lambda_n(L)$ is `ZLattice.lastMinimum L`. A lattice function
$\phi$ is any function `Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ`, evaluated at $L$.

* `SVP`: a nonzero vector of $L$ of norm at most $\gamma\lambda_1(L)$;
  `svp_iff_forall_norm_le_mul_norm` restates it as $\|v\| \le \gamma\|w\|$ for every nonzero
  $w \in L$.
* `GIVP`: $n$ linearly independent vectors of $L$, each of norm at most $\gamma\phi(L)$.
* `SIVP`: `GIVP` for $\phi = \lambda_n$.
* `GDD`: for a target $t \in \mathbb{R}^n$, a vector of $L$ within distance $\gamma\phi(L)$ of
  $t$.
* `IncGDDInput`, `IncGDD`: given a basis, a target $t$, $n$ linearly independent vectors
  $S = (s_1, \dots, s_n)$ of $L$ and a real number $r > \gamma\phi(L)$, a vector $s$ of $L$ with
  $\|s - t\| \le \|S\|/g + r$, where $\|S\| = \max_i \|s_i\|$.

`SVP`, `GIVP`, `SIVP`, `GDD` and `IncGDD` take the condition $\gamma \ge 1$ on the approximation
factor, and `IncGDD` also $g > 0$, as hypothesis arguments that none of their conditions involves;
as in `gapSVPAndSIVP`, such an argument is named with a leading underscore when the definition does
not pass it on. For $n = 0$, $\|S\|$ is $0$, and so are $\lambda_1(L)$ and $\lambda_n(L)$ by the
conventions of `ZLattice.firstMinimum` and `ZLattice.lastMinimum`.

## References

* D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
  Measures", SIAM Journal on Computing 37(1), 2007. The section and definition numbers cited here
  are those of the authors' version of December 14, 2005.
* D. Micciancio and S. Goldwasser, "Complexity of Lattice Problems: A Cryptographic
  Perspective", Springer, 2002, Chapter 1.
-/

@[expose] public section

namespace Cslib.Crypto.Lattice

/-- **Shortest vector problem** $\mathrm{SVP}_\gamma$. Let $\gamma \ge 1$ be a real number and let
$b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice
$L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$ (`Submodule.span ℤ (Set.range b)`). A vector
$v \in \mathbb{R}^n$ is an acceptable output of $\mathrm{SVP}_\gamma$ on the input $b$,
`SVP γ hγ b v`, exactly when
$$v \in L, \qquad v \ne 0, \qquad \|v\| \le \gamma\,\lambda_1(L),$$
where $\lambda_1(L)$ is `ZLattice.firstMinimum L`, the infimum of the norms of the nonzero vectors
of $L$. For $n = 0$ no vector is an acceptable output. The hypothesis $\gamma \ge 1$ only restricts
the definition to the approximation factors the problem is posed for: the conditions above do not
involve it.

Sources:
- D. Micciancio and S. Goldwasser, "Complexity of Lattice Problems: A Cryptographic
  Perspective", Springer, 2002, Chapter 1, Definition 1.3, and (1.17) for $\lambda_1$.
- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
  Measures", SIAM Journal on Computing 37(1), 2007, §2, for full-rank lattices and $\lambda_1$
  (numbered as in the authors' version of December 14, 2005). -/
def SVP {n : ℕ} (γ : ℝ) (_hγ : 1 ≤ γ) (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  v ∈ Submodule.span ℤ (Set.range b) ∧ v ≠ 0 ∧
    ‖v‖ ≤ γ * ZLattice.firstMinimum (Submodule.span ℤ (Set.range b))

/-- **Acceptable outputs of SVP, compared with every nonzero lattice vector.** Let $\gamma \ge 1$
be a real number and let $b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm, generating the
lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$ (`Submodule.span ℤ (Set.range b)`). Then a
vector $v \in \mathbb{R}^n$ is an acceptable output of $\mathrm{SVP}_\gamma$ on the input $b$ if
and only if $v \in L$, $v \ne 0$ and
$$\|v\| \le \gamma\,\|w\| \quad \text{for every nonzero } w \in L.$$

Source: derived here, for the form of approximate SVP in D. Micciancio and S. Goldwasser,
"Complexity of Lattice Problems: A Cryptographic Perspective", Springer, 2002, Chapter 1,
Definition 1.3. -/
theorem svp_iff_forall_norm_le_mul_norm {n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ)
    {b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)} :
    SVP γ hγ b v ↔ v ∈ Submodule.span ℤ (Set.range b) ∧ v ≠ 0 ∧
      ∀ w ∈ Submodule.span ℤ (Set.range b), w ≠ 0 → ‖v‖ ≤ γ * ‖w‖ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  refine ⟨fun ⟨hv, hv0, hle⟩ => ⟨hv, hv0, fun w hw hw0 => hle.trans ?_⟩,
    fun ⟨hv, hv0, hle⟩ => ⟨hv, hv0, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (ZLattice.firstMinimum_le_norm hw hw0) hγ0.le
  · rw [← div_le_iff₀' hγ0, ZLattice.firstMinimum]
    refine le_csInf ⟨‖v‖, v, ⟨hv, hv0⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
    exact (div_le_iff₀' hγ0).2 (hle w hw hw0)

/-- **Generalized independent vectors problem** $\mathrm{GIVP}^{\phi}_\gamma$. Let
$\gamma \ge 1$ be a real number, let $\phi$ be a lattice function, here any real-valued function
on the $\mathbb{Z}$-submodules of $\mathbb{R}^n$, and let $b$ be a basis of $\mathbb{R}^n$, with
the Euclidean norm, generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$
(`Submodule.span ℤ (Set.range b)`). A family $s = (s_1, \dots, s_n)$ of vectors of
$\mathbb{R}^n$ is an acceptable output of $\mathrm{GIVP}^{\phi}_\gamma$ on the input $b$,
`GIVP γ hγ φ b s`, exactly when $s_1, \dots, s_n$ are linearly independent over $\mathbb{R}$ and,
for every $i$,
$$s_i \in L, \qquad \|s_i\| \le \gamma\,\phi(L).$$
For $n = 0$ the empty family is an acceptable output. The hypothesis $\gamma \ge 1$ only restricts
the definition to the approximation factors the problem is posed for: the conditions above do not
involve it.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007, Definition 2.6 (numbered as in the authors'
version of December 14, 2005). -/
def GIVP {n : ℕ} (γ : ℝ) (_hγ : 1 ≤ γ) (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ s ∧ ∀ i, s i ∈ Submodule.span ℤ (Set.range b) ∧
    ‖s i‖ ≤ γ * φ (Submodule.span ℤ (Set.range b))

/-- **Shortest independent vectors problem** $\mathrm{SIVP}_\gamma$, the generalized independent
vectors problem `GIVP` for the lattice function $\phi = \lambda_n$. Let $\gamma \ge 1$ be a real
number and let $b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice
$L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$ (`Submodule.span ℤ (Set.range b)`). A family
$s = (s_1, \dots, s_n)$ of vectors of $\mathbb{R}^n$ is an acceptable output of
$\mathrm{SIVP}_\gamma$ on the input $b$, `SIVP γ hγ b s`, exactly when $s_1, \dots, s_n$ are
linearly independent over $\mathbb{R}$ and, for every $i$,
$$s_i \in L, \qquad \|s_i\| \le \gamma\,\lambda_n(L),$$
where $\lambda_n(L)$ is `ZLattice.lastMinimum L`, the infimum of the real numbers $r > 0$ such
that $L$ contains $n$ linearly independent vectors of norm at most $r$. For $n = 0$ the empty
family is an acceptable output. The hypothesis $\gamma \ge 1$ only restricts the definition to the
approximation factors the problem is posed for: the conditions above do not involve it.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007, Definition 2.5 and the remark after
Definition 2.6 (numbered as in the authors' version of December 14, 2005). -/
def SIVP {n : ℕ} (γ : ℝ) (hγ : 1 ≤ γ) (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  GIVP γ hγ ZLattice.lastMinimum b s

/-- **Guaranteed distance decoding problem** $\mathrm{GDD}^{\phi}_\gamma$. Let $\gamma \ge 1$ be
a real number, let $\phi$ be a lattice function, here any real-valued function on the
$\mathbb{Z}$-submodules of $\mathbb{R}^n$, and let $b$ be a basis of $\mathbb{R}^n$, with the
Euclidean norm, generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$
(`Submodule.span ℤ (Set.range b)`). A vector $v \in \mathbb{R}^n$ is an acceptable output of
$\mathrm{GDD}^{\phi}_\gamma$ on the input $b$ and the target $t \in \mathbb{R}^n$,
`GDD γ hγ φ b t v`, exactly when
$$v \in L, \qquad \operatorname{dist}(v, t) = \|v - t\| \le \gamma\,\phi(L).$$
The hypothesis $\gamma \ge 1$ only restricts the definition to the approximation factors the
problem is posed for: the conditions above do not involve it.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007, Definition 2.7 (numbered as in the authors'
version of December 14, 2005). -/
def GDD {n : ℕ} (γ : ℝ) (_hγ : 1 ≤ γ) (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (t v : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  v ∈ Submodule.span ℤ (Set.range b) ∧ dist v t ≤ γ * φ (Submodule.span ℤ (Set.range b))

/-- **Inputs of the incremental guaranteed distance decoding problem.** Let $\gamma$ be a real
number and let $\phi$ be a lattice function, here any real-valued function on the
$\mathbb{Z}$-submodules of $\mathbb{R}^n$. An input of $\mathrm{IncGDD}^{\phi}_{\gamma,g}$, for any
$g$, consists of

* `basis`: a basis $b$ of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice
  $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$ (`Submodule.span ℤ (Set.range basis)`);
* `target`: a target $t \in \mathbb{R}^n$;
* `vectors`: a family $S = (s_1, \dots, s_n)$ of vectors of $L$ (`vectors_mem`) that are
  linearly independent over $\mathbb{R}$ (`linearIndependent`);
* `radius`: a real number $r$ with $r > \gamma\,\phi(L)$ (`lt_radius`).

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007, Definition 5.6 (numbered as in the authors'
version of December 14, 2005). -/
structure IncGDDInput {n : ℕ} (γ : ℝ) (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) where
  basis : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  target : EuclideanSpace ℝ (Fin n)
  vectors : Fin n → EuclideanSpace ℝ (Fin n)
  linearIndependent : LinearIndependent ℝ vectors
  vectors_mem : ∀ i, vectors i ∈ Submodule.span ℤ (Set.range basis)
  radius : ℝ
  lt_radius : γ * φ (Submodule.span ℤ (Set.range basis)) < radius

/-- **Incremental guaranteed distance decoding problem** $\mathrm{IncGDD}^{\phi}_{\gamma,g}$. Let
$\gamma \ge 1$ and $g > 0$ be real numbers and let $\phi$ be a lattice function, here any
real-valued function on the $\mathbb{Z}$-submodules of $\mathbb{R}^n$. An input
`I : IncGDDInput γ φ` consists of a basis $b$ of $\mathbb{R}^n$, with the Euclidean norm,
generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$, a target
$t \in \mathbb{R}^n$, a family $S = (s_1, \dots, s_n)$ of linearly independent vectors of $L$ and
a real number $r > \gamma\,\phi(L)$. A vector $s \in \mathbb{R}^n$ is an acceptable output of
$\mathrm{IncGDD}^{\phi}_{\gamma,g}$ on the input $I$, `IncGDD γ hγ φ g hg I s`, exactly when
$$s \in L, \qquad \|s - t\| \le \frac{\|S\|}{g} + r,$$
where $\|S\| = \max_i \|s_i\|$ is the sup norm of the family $S$ (`‖I.vectors‖`, the norm of
`Fin n → EuclideanSpace ℝ (Fin n)`), which is $0$ for $n = 0$. The case $g = 8$ is written
$\mathrm{IncGDD}^{\phi}_\gamma$. The hypotheses $\gamma \ge 1$ and $g > 0$ only restrict the
definition to the parameters the problem is posed for: the conditions above do not involve them.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007, Definition 5.6 (numbered as in the authors'
version of December 14, 2005). -/
def IncGDD {n : ℕ} (γ : ℝ) (_hγ : 1 ≤ γ) (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ)
    (g : ℝ) (_hg : 0 < g) (I : IncGDDInput γ φ) (s : EuclideanSpace ℝ (Fin n)) : Prop :=
  s ∈ Submodule.span ℤ (Set.range I.basis) ∧ ‖s - I.target‖ ≤ ‖I.vectors‖ / g + I.radius

end Cslib.Crypto.Lattice

end
