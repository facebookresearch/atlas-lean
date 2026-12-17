# Sign criterion for multistationarity of networks with toric steady states

**Setting.** Consider a mass-action reaction network $G$ with $s$ species, $m$ complexes and $r$ reactions, stoichiometric matrix $N$ and steady-state equations $\dot x = \Sigma\,\Psi(x)$. Assume that a partition $I_1,\dots,I_d$ of the complexes satisfies, for every choice of rate constants, condition (C1) of the binomial steady-state theorem (a basis of $\ker\Sigma$ with supports $I_1,\dots,I_d$), and let $A \in \mathbb{Z}^{w \times s}$ have linearly independent rows and kernel spanned by the differences $y_{j_2} - y_{j_1}$ within blocks. Let $Z \in \mathbb{Z}^{s \times q}$ be an integer matrix with $q > 0$ columns (typically with $\ker Z^t$ equal to the stoichiometric subspace). The network is *multistationary with respect to $\ker Z^t$* for a rate vector if there are two distinct positive steady states $x^1 \neq x^2$ with $x^1 - x^2 \in \ker Z^t$.

**Theorem.** Assume in addition that the flux cone $\ker N \cap \mathbb{R}^r_{\ge 0}$ is not contained in any coordinate hyperplane. Then some rate constant vector makes $G$ multistationary with respect to $\ker Z^t$ if and only if there is an orthant of $\mathbb{R}^s$ that both $\operatorname{im}(A^t)$ and $\ker(Z^t)$ meet nontrivially, i.e. there exist nonzero $\alpha \in \operatorname{im}(A^t)$ and $\sigma \in \ker(Z^t)$ with $\operatorname{sign}(\alpha) = \operatorname{sign}(\sigma)$.

Given such $\alpha, \sigma$, explicit witnesses are

$$x^1_i = \frac{\sigma_i}{e^{\alpha_i} - 1}\ (\alpha_i \neq 0), \qquad x^2 = x^1 \cdot e^{\alpha} \ (\text{coordinatewise}),$$

with arbitrary positive $x^1_i = x^2_i$ where $\alpha_i = 0$, and a rate vector $k = \operatorname{diag}(\phi(x^1))^{-1} M \lambda$, where $\phi(x)$ is the vector of reactant monomials, $M$ is a matrix whose columns generate the flux cone, and $\lambda$ is any nonnegative vector with $M\lambda$ strictly positive (one exists by the coordinate-hyperplane assumption). These witnesses satisfy $x^2 - x^1 = \sigma$. Conversely, every multistationarity witness $(k, x^1, x^2)$ arises in this way, from $\alpha = \ln x^2 - \ln x^1$, $\sigma = x^2 - x^1$ and some nonnegative $\lambda$ with $M\lambda$ strictly positive.

## Proof sketch

Two positive steady states on the same toric variety differ by $\ln x^2 - \ln x^1 = \alpha \in \operatorname{im}(A^t)$, and they are stoichiometrically compatible iff $\sigma = x^2 - x^1 \in \ker Z^t$. Since $x^2_i - x^1_i = x^1_i(e^{\alpha_i} - 1)$ has the sign of $\alpha_i$, the two vectors must share a sign pattern; conversely, any sign-compatible pair can be solved for positive $x^1$. A positive point is a steady state for some rate constants iff the vector of reaction fluxes lies in the relative interior of the flux cone, which the coordinate-hyperplane assumption guarantees, so rate constants realizing both steady states exist.

## Remarks

The source's claims beyond the statement above.

> "Consider a chemical reaction system that satisfies Conditions 3.1, 3.4, and 3.6. Let $A \in \mathbb{Z}^{w \times s}$ be a matrix of maximal rank $w$ such that $\ker(A)$ equals the span of all the differences $y_{j_2} - y_{j_1}$ for $j_1, j_2 \in I_j$, where $1 \le j \le d$. For $1 \le i \le s$, we let $A_i$ denote the $i$-th column of $A$. Let $\tilde x \in \mathbb{R}^s_{>0}$ be a positive steady state of the chemical reaction system. Then all positive solutions $x \in \mathbb{R}^s_{>0}$ to the binomial system (3.1) can be written as $x = (\tilde x_1 t^{A_1}, \tilde x_2 t^{A_2}, \ldots, \tilde x_s t^{A_s})$ (3.7) for some $t \in \mathbb{R}^w_{>0}$ (where we are using the standard notation for multinomial exponents)."

(arXiv:1102.1590v2, Theorem 3.11, p. 9.)

## Sources

- Mercedes Perez Millan, Alicia Dickenstein, Anne Shiu and Carsten Conradi, "Chemical Reaction Systems with Toric Steady States", Bulletin of Mathematical Biology 74(5) (2012), 1027–1065, <https://doi.org/10.1007/s11538-011-9685-x>; numbering as in arXiv:1102.1590: Proposition 5.2 and Theorem 5.5 (Section 5).
