# Minimum-state-variable solution with regime switching

In the setting of [the long-run Taylor principle in a Markov-switching Fisherian model](long-run-taylor-principle-in-a-markov-switching-fisherian-model.md), with $\alpha_1, \alpha_2 > 0$, transition matrix $P = (p_{ij})$ and $M$ as there, let the real rate follow
$r_t = \rho r_{t-1} + v_t$ with $|\rho| < 1$ and $v_t$ i.i.d., mean zero, bounded and independent of the regimes. In the source's state-contingent form (11), regime-$i$ inflation $\pi_{it}$ satisfies

$$\pi_t = ME_t\pi_{t+1} + \alpha^{-1}r_t,\qquad \pi_t = (\pi_{1t}, \pi_{2t}),\quad \alpha^{-1} = \operatorname{diag}(\alpha_1^{-1}, \alpha_2^{-1}),$$

with $E_t$ the expectation given information at $t$ excluding the current regime. Let

$$A = \begin{pmatrix}\alpha_1 - \rho p_{11} & -\rho p_{12}\\ -\rho p_{21} & \alpha_2 - \rho p_{22}\end{pmatrix},\qquad a^F_i = \frac{1}{\alpha_i - \rho p_{ii}} .$$

Suppose the long-run Taylor principle holds in the form $\rho(M) < 1$.

1. *Well-defined coefficients.* $\alpha_i > \rho p_{ii}$ for $i = 1, 2$, and $\det A > 0$.
2. *The solution* (equations (20)–(23)). Since $\det A \ne 0$, the undetermined-coefficient system $A(a_1, a_2)^\top = (1, 1)^\top$ has exactly one solution, and $\pi_{it} = a_ir_t$ is a bounded solution,
    where

    $$a_1 = a^F_1\frac{1 + \rho p_{12}a^F_2}{1 - \rho^2p_{12}p_{21}a^F_1a^F_2},\qquad a_2 = a^F_2\frac{1 + \rho p_{21}a^F_1}{1 - \rho^2p_{12}p_{21}a^F_1a^F_2} .$$

    By part 1 of the linked page it is the only bounded solution.

3. *Volatility across regimes.* $a_1 < a_2$ if and only if $\alpha_1 > \alpha_2$.
4. *Comparative statics.* If $0 < \rho < 1$ and $p_{12}, p_{21} > 0$, then $a_1$ and $a_2$ are strictly decreasing in both $\alpha_1$ and $\alpha_2$ and strictly increasing in $\rho$, and $a^F_i$
    is strictly increasing in $p_{ii}$ and strictly decreasing in $\alpha_i$, and, if $p_{ii} > 0$, strictly increasing in $\rho$.

*Proof.*

- *Part 1.* The nonnegative matrix $M$ has diagonal entries $p_{ii}/\alpha_i \le \rho(M) < 1$, so $p_{ii} < \alpha_i$, and hence $\rho p_{ii} < \alpha_i$ whatever the sign of $\rho$. Next, $A = \operatorname{diag}(\alpha_1, \alpha_2)(I - \rho M)$. The
    eigenvalues of $M$ are real, as on the linked page, with absolute value below $1$, so $\det(I - \rho M) = \prod_k(1 - \rho\lambda_k) > 0$, and $\det A > 0$.

- *Part 2.* Since $v$ is independent of the regimes, $E_t[r_{t+1}] = \rho r_t$, so for $\pi_{jt} = a_jr_t$, $E_t\pi_{j,t+1} = \rho a_jr_t$. The equation for regime $i$ then reads
    $\alpha_ia_i = \rho\sum_jp_{ij}a_j + 1$, which is $Aa = (1, 1)^\top$. Cramer's rule gives $a_1 = (\alpha_2 - \rho p_{22} + \rho p_{12})/\det A$ and likewise $a_2$, and dividing by $(\alpha_1 - \rho p_{11})(\alpha_2 - \rho p_{22})$ gives
    the displayed formulas. The process $r_t$ is bounded, so the solution is.

- *Part 3.* By Cramer's rule,

    $$(a_1 - a_2)\det A = (\alpha_2 - \alpha_1) + \rho(p_{12} + p_{11} - p_{22} - p_{21}),$$

    and the bracket vanishes since $p_{12} = 1 - p_{11}$ and $p_{21} = 1 - p_{22}$. As $\det A > 0$,
    $a_1 < a_2$ exactly when $\alpha_1 > \alpha_2$.

- *Part 4.* With $\rho > 0$, $(I - \rho M)^{-1} = \sum_{k\ge0}\rho^kM^k$ converges, and its terms for $k = 0$ and $k = 1$ already make it entrywise positive, as $M$ has positive
    off-diagonal entries. With $\Lambda = \operatorname{diag}(\alpha_1, \alpha_2)$, the inverse $A^{-1} = (I - \rho M)^{-1}\Lambda^{-1}$ is entrywise positive and $a = A^{-1}(1, 1)^\top > 0$. Since $A = \Lambda - \rho P$,
    differentiating $Aa = (1, 1)^\top$ gives

    $$\frac{\partial a}{\partial\rho} = A^{-1}Pa > 0,\qquad \frac{\partial a}{\partial\alpha_k} = -a_kA^{-1}e_k < 0$$

    entrywise, because $Pa > 0$ and $a_k > 0$. The statements for $a^F_i = 1/(\alpha_i - \rho p_{ii})$ are immediate. $\square$

The source derives these coefficients by the method of undetermined coefficients and states the sign properties in its Section I.C. Its further statements
that $a_1$ and $a_2$ are strictly decreasing in both $\alpha_1$ and $\alpha_2$ and strictly increasing in $\rho$, and that $a^F_i$ is strictly increasing in $p_{ii}$, are stated in part 4
for $0 < \rho < 1$ and $p_{12}, p_{21} > 0$: for $\rho < 0$ the dependence of $a_1$ on $\alpha_2$, and of $a^F_i$ on $p_{ii}$, has the opposite sign. The proofs are this page's own.

## Depends on

- [Long-run Taylor principle in a Markov-switching Fisherian model](long-run-taylor-principle-in-a-markov-switching-fisherian-model.md)

## Proof depends on

None.

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Section I, equations (2)–(11) (pp.610–611), and Section I.C, equations (15)–(24) and the paragraph after them (p.614).
