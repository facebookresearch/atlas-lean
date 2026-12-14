# Jacobian factorization threshold and next-generation reproduction numbers

**Setting.** Let the parameters $a = (a_1, \dots, a_k)$ range over a set $\Omega \subseteq \mathbb R^k$ of points with nonnegative coordinates, and fix $a \in \Omega$. Let $J$ be a square matrix of polynomials in $a_1, \dots, a_k$ with rational coefficients, indexed by finitely many disease compartments $\iota$ followed by finitely many non-disease compartments $\kappa$, and let $A$ be a matrix of such polynomials indexed by $\iota$ (the disease block). Write $q(a)$ for a polynomial or matrix $q$ evaluated at $a$. Suppose that, at $a$, $J(a)$ has the block form

$$J(a) = \begin{pmatrix} A(a) & 0 \\ C & D \end{pmatrix}$$

for real matrices $C$ and $D$, where every complex eigenvalue of $D$ has negative real part. Let $f:\mathbb R^{\iota \sqcup \kappa}\to\mathbb R^{\iota \sqcup \kappa}$ be a continuously differentiable vector field and $x^*$ an equilibrium, $f(x^*) = 0$, whose disease coordinates vanish, such that the derivative of $f$ at $x^*$ is $J(a)$.

**Factors.** Suppose that the characteristic polynomial of $J$, a polynomial in $\lambda$ whose coefficients are polynomials in the parameters, factors as $p_1 \cdots p_n$ with each $p_i$ irreducible, and that the leading coefficient of [$p_i(b)$](evaluate-factor.md) is positive at every $b \in \Omega$. A factor $p$ is a [Descartes factor](is-descartes-factor.md) if, at every $b \in \Omega$, $p(b)$ has positive degree, positive leading coefficient and nonnegative coefficients of $\lambda^d$ for $d \ge 1$, and its constant coefficient is negative at some point of $\Omega$; it has a [uniformly negative root](has-uniformly-negative-root.md) if at every $b \in \Omega$ it is $c\,(\lambda - r)$ for some $c > 0$ and $r < 0$. Let $S$ be the set of indices $i$ for which $p_i$ is a Descartes factor without a uniformly negative root, and suppose that $S$ is nonempty. For a polynomial $q = \sum_m q_m a^m$ in the parameters, let $q_+(a) = \sum_m \max(q_m, 0)\, a^m$ be the value at $a$ of its [positive terms](positive-terms.md), and $q_-(a) = (-q)_+(a)$ that of its negative terms, so that $q(a) = q_+(a) - q_-(a)$. With $c_0^{(i)}$ the constant coefficient of $p_i$, suppose that $c^{(i)}_{0,+}(a) > 0$ for every $i \in S$, and set

$$R_J^{(i)} = \frac{c^{(i)}_{0,-}(a)}{c^{(i)}_{0,+}(a)} \quad (i \in S), \qquad R_J = \max_{i \in S} R_J^{(i)}.$$

A pair $(F, V)$ of matrices of parameter polynomials indexed by $\iota$ is an [admissible decomposition](is-admissible.md) of $A$ if $F - V = A$, every coefficient of every entry of $F$ is nonnegative, and $V(b)$ is a nonsingular M-matrix (nonpositive off-diagonal entries, every complex eigenvalue with positive real part) at every $b \in \Omega$. Its reproduction number at $a$ is the [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) $R_0(F(a), V(a)) = \rho\big(F(a)\, V(a)^{-1}\big)$.

**Theorem.**

1. For every $i \in S$, $R_J^{(i)} > 1$ if and only if the constant coefficient of $p_i(a)$ is negative.
2. If $R_J > 1$, then $J(a)$ has a positive real eigenvalue, and $x^*$ is unstable: there is $\varepsilon > 0$ such that for every $\delta > 0$ some initial state $x_0$ with $\lVert x_0 - x^* \rVert < \delta$ (maximum norm), some $T \ge 0$ and some $x:\mathbb R\to\mathbb R^{\iota\sqcup\kappa}$ with $x(0) = x_0$ and $x'(t) = f(x(t))$ at every $t \in [0, T]$ have $\lVert x(T) - x^* \rVert \ge \varepsilon$.
3. If $R_J > 1$, then $R_0(F(a), V(a)) > 1$ for every admissible decomposition $(F, V)$ of $A$.
4. If $R_0(F(a), V(a)) \le 1$ for some admissible decomposition $(F, V)$ of $A$, then $R_J \le 1$.

## Remarks

[Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md) states the threshold property of the reproduction number of each admissible decomposition: $F - V$ has an eigenvalue with positive real part exactly when $\rho(FV^{-1}) > 1$.

## Sources

- Florin Avram, Rim Adenane, Lasko Basnarkov and Matthew D. Johnston, "Algorithmic Approach for a Unique Definition of the Next-Generation Matrix", *Mathematics* 12 (2023), 27, <https://doi.org/10.3390/math12010027>. Preprint version: arXiv:2311.16686 (2023), the definitions of admissible $(F,V)$ decompositions and Descartes multi-strain models, the DFE stability proposition, and the section on the Jacobian factorization threshold, <https://doi.org/10.48550/arXiv.2311.16686>.

The statement assumes the block form, the Hurwitz condition and positive denominators directly. It gives threshold implications, not a converse or a comparison between the numerical reproduction numbers away from the threshold.
