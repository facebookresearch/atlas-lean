# Hurwicz–Uzawa integrability theorem

Let $h : \Omega \to \mathbb{R}^n_{+}$ be a continuously differentiable demand function, with Slutsky matrix $S$ as in [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md), such that:

1. (budget balance) $p \cdot h(p,m) = m$ for all $(p,m) \in \Omega$;
2. (homogeneity) $h$ is homogeneous of degree zero;
3. (symmetry) $S(p,m)$ is symmetric for all $(p,m) \in \Omega$;
4. (negative semidefiniteness) $v^{\mathsf T} S(p,m)\, v \le 0$ for all $v \in \mathbb{R}^n$ and all $(p,m) \in \Omega$;
5. (bounded income effects) for every $\bar p \in \mathbb{R}^n_{++}$ there are a neighborhood $U$ of $\bar p$ and a constant $M$ such that

    $$\left\lvert \frac{\partial h_i}{\partial m}(p,m) \right\rvert \le M \qquad \text{for all } i, \text{ all } p \in U \text{ and all } m > 0.$$

Then there exists an upper semicontinuous, nondecreasing, quasiconcave utility function $u : \mathbb{R}^n_{+} \to \mathbb{R}$ such that, for every $(p,m) \in \Omega$, $h(p,m)$ is the unique maximizer of $u$ over $B(p,m)$; that is, $u$ rationalizes $h$.

## Remarks

The integrability problem, going back to Antonelli (1886), asks which demand functions arise from utility maximization. Hurwicz and Uzawa (1971) gave a global answer: symmetry and negative semidefiniteness of the Slutsky matrix, together with budget balance and a local bound on income effects, are sufficient. Mas-Colell, Whinston and Green (Section 3.H) follow their approach.

Condition 2 is not independent of the others: budget balance and symmetry of the Slutsky matrix already imply homogeneity of degree zero (Jehle and Reny, Theorem 2.5). Differentiating budget balance in $p_j$ and in $m$ gives $\sum_i p_i S_{ij} = 0$ for every $j$; symmetry turns this into $\sum_j S_{ij}\, p_j = 0$, which by budget balance reads $\sum_j p_j\, \partial h_i / \partial p_j + m\, \partial h_i / \partial m = 0$, Euler's identity for degree-zero homogeneity along each ray $\lambda \mapsto (\lambda p, \lambda m)$. The condition is listed because the proof uses it directly.

## Depends on

- [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A proof must establish the following steps.

1. (Income compensation function.) For a reference pair $(p^0, m^0) \in \Omega$, the system of partial differential equations

    $$\frac{\partial \mu}{\partial p_j}(p) = h_j\bigl(p, \mu(p)\bigr), \qquad j = 1, \dots, n, \qquad \mu(p^0) = m^0,$$

    has a unique solution $\mu(\cdot\,; p^0, m^0)$ defined on all of $\mathbb{R}^n_{++}$. Locally this is the Frobenius integrability theorem: differentiating $h_j\bigl(p, \mu(p)\bigr)$ in $p_k$ along a solution gives $S_{jk}\bigl(p, \mu(p)\bigr)$, so the mixed second derivatives of $\mu$ agree exactly when $S$ is symmetric, and symmetry makes the system completely integrable. Globally, restricting to a path $t \mapsto p(t)$ from $p^0$ turns the system into the ordinary differential equation

    $$\frac{d}{dt}\mu(p(t)) = h\bigl(p(t), \mu(p(t))\bigr) \cdot p'(t),$$

    whose solutions exist and are unique by the Picard–Lindelöf theorem because $h$ is continuously differentiable; symmetry makes the value at the endpoint independent of the path in the convex set $\mathbb{R}^n_{++}$, and the bound on income effects, a Lipschitz bound in $m$ that is uniform near each price, keeps solutions from escaping in finite time.

2. (Concavity.) The Hessian of $\mu(\cdot\,; p^0, m^0)$ at $p$ is $S\bigl(p, \mu(p)\bigr)$, so negative semidefiniteness makes $\mu(\cdot\,; p^0, m^0)$ concave; budget balance and homogeneity make it positively homogeneous of degree one.
3. (Ordering.) By uniqueness, solutions through different reference pairs never cross, so for a fixed normalizing price $\bar p$ they are ordered by their value at $\bar p$. Setting

    $$V(p^0, m^0) = \lbrace x \in \mathbb{R}^n_{+} : p \cdot x \ge \mu(p; p^0, m^0) \text{ for all } p \in \mathbb{R}^n_{++} \rbrace,$$

    the sets $V(p^0, m^0)$ are nested in the same order and are the upper contour sets of a utility function $u$. Each $V(p^0, m^0)$ is an intersection of closed half-spaces with positive normal vectors, hence closed, convex and closed under increasing any coordinate, so $u$ can be chosen upper semicontinuous, nondecreasing and quasiconcave.

4. (Rationalization.) Concavity and $\nabla \mu(p^0; p^0, m^0) = h(p^0, m^0)$ give $h(p^0, m^0) \in V(p^0, m^0)$, while any bundle strictly preferred to it lies in a set $V(p^1, m^1)$ whose function $\mu(\cdot\,; p^1, m^1)$ exceeds $m^0$ at $p^0$, so it costs more than $m^0$ at prices $p^0$. For uniqueness, let $x$ lie in the upper contour set $V(p^0, m^0)$ with $p^0 \cdot x \le m^0$. Then $p \cdot x \ge \mu(p; p^0, m^0)$ for every $p \in \mathbb{R}^n_{++}$ and $p^0 \cdot x = m^0 = \mu(p^0; p^0, m^0)$, so $\mu(p; p^0, m^0) \le \mu(p^0; p^0, m^0) + (p - p^0) \cdot x$ for every $p$: the bundle $x$ is a supergradient of the concave function $\mu(\cdot\,; p^0, m^0)$ at $p^0$. This function is differentiable at $p^0$ with gradient $h(p^0, m^0)$, and the only supergradient of a concave function at a point of differentiability is its gradient, so $x = h(p^0, m^0)$.

## Sources

- Leonid Hurwicz and Hirofumi Uzawa, "On the integrability of demand functions", Ch. 6 of J. S. Chipman, L. Hurwicz, M. K. Richter and H. F. Sonnenschein (eds.), *Preferences, Utility, and Demand*, Harcourt Brace Jovanovich, 1971, pp. 114–148, Theorem 2 (sufficient conditions for integrability with the income-effect bound and upper semicontinuous rationalization, as cited in Hosoya 2015, Section 4.1 and Footnote 3).
- Yuhki Hosoya, "The Relationship between Revealed Preference and the Slutsky Matrix", Discussion Paper, 2015, Section 4.1 and Footnote 3 (summarizing Hurwicz and Uzawa 1971 Theorem 2, including the income-Lipschitz condition and upper semicontinuity of the constructed preference relation).
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 3.H, pp. 75–80 (integrability of demand functions via recovering preferences from the expenditure function, Proposition 3.H.1).
- Geoffrey A. Jehle and Philip J. Reny, *Advanced Microeconomic Theory*, 3rd ed., Pearson, 2011, Section 2.2: Theorem 2.5 (budget balancedness and symmetry imply homogeneity, p. 85) and Theorem 2.6 (pp. 87–90, textbook $C^1$ integrability statement without the income-effect bound, sketching the Hurwicz–Uzawa duality proof).
