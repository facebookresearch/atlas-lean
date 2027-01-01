# Which interlacing spectra come from a positive rank-one perturbation?

Let $A$ be a lower-semibounded self-adjoint operator with compact resolvent on an infinite-dimensional complex Hilbert space. Write its eigenvalues in nondecreasing order, with multiplicity, as $\lambda_1,\lambda_2,\ldots$. A nondecreasing real sequence $(\mu_n)_{n\ge1}$ is the complete eigenvalue list, with multiplicity, of

$$
 A_v=A+v\langle v,\cdot\rangle,\qquad D(A_v)=D(A),
$$

for some $v$ if and only if

$$
 \lambda_n\le \mu_n\le\lambda_{n+1}\quad(n\ge1),\qquad S:=\sum_{n\ge1}(\mu_n-\lambda_n)<\infty.
$$

The zero update is allowed; every realizing vector has $\|v\|^2=S$. No summability of the unperturbed resolvent is assumed.

For an explicit reconstruction, let $a_1<a_2<\cdots$ be the distinct base eigenvalues, $m_j$ their multiplicities, $P_j$ their orthogonal projections, $N_0=0$, $N_j=\sum_{i=1}^jm_i$, and $b_j=\mu_{N_j}$. Interlacing forces $m_j-1$ copies of $a_j$ in positions $N_{j-1}+1$ through $N_j-1$; the remaining entry satisfies $a_j\le b_j\le a_{j+1}$. For admissible data the function

$$
 D(z)=\prod_{j\ge1}\frac{b_j-z}{a_j-z}=1+\sum_{j\ge1}\frac{w_j}{a_j-z},\qquad z\notin\{a_1,a_2,\ldots\},
$$

has locally uniformly convergent product and sum. All realizing vectors, and only those, are obtained by choosing $P_jv$ arbitrarily in its eigenspace with squared norm

$$
 w_j=\lim_{z\to a_j}(a_j-z)D(z)=(b_j-a_j)\prod_{i\ne j}\frac{b_i-a_j}{a_i-a_j}.
$$

This formula includes zero weights and shared levels. In particular $w_j$ need not equal the individual ordered shift $b_j-a_j$.

## Depends on

- [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](spectrum-rank-one.md): inner products are linear in the second argument.
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): $P_j$ is the spectral projection onto the whole eigenspace at $a_j$.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Lower bound for a symmetric Hilbert-space operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Spectral theorem for compact normal operators](../compact-normal-hilbert-basis.md)

## Proof depends on

- [Eigenbasis expansion of the Rayleigh form](../../eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form-eq-expansion.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

A good expansion links:

- A page stating the eigenvalues and eigenspaces of $A+v\langle v,\cdot\rangle$ in terms of the zeros of $1+\sum_j\|P_jv\|^2/(a_j-z)$ and the levels $a_j$ with $P_jv=0$ or $P_jv\ne0$.
- A page stating that, for weights $c_j\ge0$ with $\sum_jc_j<\infty$, $1+\sum_jc_j/(a_j-x)$ has exactly one zero, a simple one, between each level with $c_j>0$ and the next such level (or $+\infty$), and no other zero.
- A page stating that, for admissible data, $\prod_j(b_j-z)/(a_j-z)$ converges locally uniformly to $1+\sum_jw_j/(a_j-z)$ with $w_j\ge0$ and $\sum_jw_j=\sum_j(b_j-a_j)$.
- A page stating that admissible data are determined by the function $\prod_j(b_j-z)/(a_j-z)$.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.4, Theorem 4.12, (4.41), and Corollary 4.13, printed p. 141, for the max–min principle and order monotonicity. Computing the resolvent of a self-adjoint rank-one perturbation is posed as an exercise in §6.1, Problem 6.4, printed p. 160. The main result is derived here.
