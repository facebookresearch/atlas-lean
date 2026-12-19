# A regular singular point permits at most poles in the coefficient matrix

Let $a\in\mathbb C$ and let $A(z)$ be an $n\times n$ matrix of holomorphic functions on $0<|z-a|<r$. Suppose $a$ is a regular singular point of $w'=A(z)w$. Here regularity means that a fundamental matrix (an invertible matrix of solution columns), on a slit disc with a fixed logarithm, admits a factorization

$$W(z)=U(z)\exp\bigl(M\log(z-a)\bigr).$$

Here $M$ is a constant complex matrix and $U$ is single-valued and holomorphic on the punctured disc, with each entry removable or having a pole at $a$. Choose one integer $k\ge0$ clearing all its entrywise poles. Replacing $U$ by $(z-a)^kU$ and $M$ by $M-kI$ leaves $W$ unchanged and gives a prefactor holomorphic across $a$. Its value at $a$ need not be invertible.

Then every entry of $A$ has at most a pole at $a$. Equivalently, some nonnegative integer $N$ makes $(z-a)^N A(z)$ holomorphic at $a$. This does not require $N=1$.

## Depends on

- [Fundamental matrix at an isolated singularity](fundamental-matrix-at-an-isolated-singularity.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the system is differentiated in the complex variable.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): choose one branch on the slit disc; the matrix power is defined with that branch and the matrix exponential.
- [Multiplicity of a pole](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the pole order is tested entry by entry, with a removable entry allowed.

## Proof depends on

- [Determinant of the matrix exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-det-exp-eq-exp-trace.md): on the slit disc the matrix exponential has nonzero determinant and $W$ is invertible. Consequently the holomorphic choice of $\det U$ does not vanish identically on any neighborhood of $a$.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar matrix $-kI$ commutes with $M$, so on the chosen branch $\exp((M-kI)\log(z-a))=(z-a)^{-k}\exp(M\log(z-a))$. This is the shift in (4.94).
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the determinant and cofactors of $U$ are polynomials in its holomorphic entries. If $\det U(a)\ne0$, then $U^{-1}$ is holomorphic near $a$. If $\det U(a)=0$, it is $\det U$ that has a zero of finite order.
- [Local normal form, nonconstant case](../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md): at that zero, $\det U$ is a finite power of a local coordinate. The adjugate formula then gives at most poles for $U^{-1}$. Differentiating $W$ on the slit gives $A=U'U^{-1}+(z-a)^{-1}UMU^{-1}$. The right-hand side has single-valued meromorphic entries near $a$; equality extends across the slit on a sufficiently small punctured disc by continuity.
- [A holomorphic matrix power solves the Euler system](holomorphic-matrix-power-solves-the-euler-system.md)
- [The determinant bounds the poles of a holomorphic matrix inverse](determinant-bounds-poles-of-holomorphic-matrix-inverse.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=144), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.3, (4.90), (4.92), pp. 132–133, the regularity convention and shift (4.94), and Lemma 4.10 with its proof, p. 133. Pinned Mathlib: [inverse matrix via the adjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L170-L178), [finite analytic order and factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L77-L96), and [differentiation of a scalar times a fixed element inside the exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L381-L388).
