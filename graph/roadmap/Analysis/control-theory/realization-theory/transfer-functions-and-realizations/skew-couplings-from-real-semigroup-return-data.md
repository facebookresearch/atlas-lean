# Skew couplings from real semigroup return data

Let $G$ be a bounded generator on a nonzero **real** Hilbert space $H$. Write $G=S+A$, where $S=(G+G^*)/2\le0$ and $A=(G-G^*)/2$. Assume $S$ has finitely many distinct spectral values $s_1,\ldots,s_r$, with orthogonal eigenspace projections $P_1,\ldots,P_r$ summing to $I$. The multiplicities can be infinite. For every labeled real input $x$ observe the signed return

$$q_t(x)=\langle x,e^{tG}x\rangle,\qquad t\ge0.$$

This is neither the remaining squared norm nor the absolute value of a return. These data determine **exactly** $S$ and the $r$ positive operators

$$C_j=A^*P_j A=(P_jA)^*(P_j A).$$

That is, two generators in this class have identical records exactly when their symmetric parts agree and all their $C_j$ agree for the matching spectral levels. There are two finite ways to obtain these invariants:

1. Use the derivatives at zero of each return through order $r+1$, including its first derivative, which gives $S$ by real polarization.
2. Once $S$ is known, use the integrals $\int_0^\infty e^{-z t}q_t(x)\,dt$ for all $x$ at any $r$ distinct real numbers $z>0$.

These are sufficient counts, not claims of minimum sample size. The second route uses discounted time integrals, not point samples at $r$ times. Once polarized, the discounted records are operators $R(z)$ with the exact inverse formula

$$R(z)^{-1}=zI-S+\sum_{j=1}^r\frac{C_j}{z-s_j}.$$

**Realization test and ambiguities.** Given the recovered $S$ and $C_j$, require $S$ to have the stated properties and each $C_j$ to be bounded, self-adjoint and positive semidefinite. For each $j$ let $L_j=\overline{\operatorname{ran}C_j^{1/2}}$. Choose real isometries $U_j:L_j\to P_jH$ (not required to be onto), and set $B_j x=U_j(C_j^{1/2}x)$ as a vector of $H$. Require

$$\sum_{j=1}^r (B_j+B_j^*)=0.$$

The invariants are realizable precisely when such a choice exists. All compatible generators, and only those, are $S+\sum_j B_j$. The square roots are known; the isometries are independent Gram factorizations before the displayed linear skew constraint. In finite dimensions this is a feasibility test on matrices with orthonormal columns and linear equations. With simple damping levels there is the explicit sign and cycle test below. In particular the only ambiguities in that case are independent transpositions of the skew couplings on the connected components of the coupling graph, not necessarily one global transposition. Repeated levels can leave a continuous family, even in dimension four.

**Simple damping.** Suppose each $P_iH$ is one-dimensional and fix a unit eigenbasis $e_i$. Each $C_i$ must have rank at most one. In these coordinates factor it as $w_i w_i^\mathsf T$ with $w_i$ a real column (use $w_i=0$ for a zero row). Then row $i$ of $A$ must be $\epsilon_i w_i^\mathsf T$ with $\epsilon_i\in\{1,-1\}$. Write $w_{ij}$ for coordinate $j$ of $w_i$. Check $w_{ii}=0$ and $|w_{ij}|=|w_{ji}|$ for all $i,j$. Join $i,j$ if this common modulus is nonzero. On each edge the constraint is $\epsilon_i\epsilon_j=-w_{ji}/w_{ij}$. Compatible signs exist exactly when the product of those edge signs round every cycle is one. Components containing an edge have independent simultaneous sign reversals; isolated vertices give no extra generators.

**Repeated damping.** With a single damping eigenvalue on a fixed labeled four-dimensional space, a continuous family of distinct skew parts can have the same returns for all inputs and times.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the real adjoint and the symmetric part of a bounded operator.
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): existence of the positive square root.
- [Positive square roots are unique](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): uniqueness of that square root.

## Proof depends on

- [Laplace transform of the matrix exponential and of the state of a linear system](../laplace-transform-of-the-state-of-a-linear-system.md): the discounted exponential and its resolvent.
- [Splitting the exponential series](../../../ordinary-differential-equations/one-parameter-groups-of-matrices/exp-smul-eq-sum-add.md): derivatives of the return operators.
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): real Gram factors for the level operators.
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): isometric factors on the closures of their square-root ranges.

## Expansion

A good expansion links:

- inversion of the Cauchy system for Gram operators from distinct discounts;
- inversion of the Vandermonde system for Gram operators from return jets;
- Gram factorization by isometries on the closures of the square-root ranges;
- consistency of the edge signs around each cycle for simple damping levels.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=79), AMS Graduate Studies in Mathematics 157 (2014), §2.2, (2.16)–(2.17), printed p. 67, for the quadratic-form convention. The main result is derived here.
