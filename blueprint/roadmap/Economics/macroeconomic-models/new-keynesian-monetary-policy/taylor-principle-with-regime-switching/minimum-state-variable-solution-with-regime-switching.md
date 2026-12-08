# Minimum-state-variable solution with regime switching

In the setting of [the long-run Taylor principle in a Markov-switching Fisherian model](long-run-taylor-principle-in-a-markov-switching-fisherian-model.md), with $\alpha_1, \alpha_2 > 0$, transition matrix $P = (p_{ij})$ and $M$ as there, let the real rate follow
$r_t = \rho r_{t-1} + v_t$ with $|\rho| < 1$ and $v_t$ i.i.d., mean zero, bounded and independent of the regimes. In the source's state-contingent form (11), regime-$i$ inflation $\pi_{it}$ satisfies

$$\pi_t = ME_t\pi_{t+1} + \alpha^{-1}r_t,\qquad \pi_t = (\pi_{1t}, \pi_{2t}),\quad \alpha^{-1} = \operatorname{diag}(\alpha_1^{-1}, \alpha_2^{-1}),$$

with $E_t$ the expectation given information at $t$ excluding the current regime. Let

$$A = \begin{pmatrix}\alpha_1 - \rho p_{11} & -\rho p_{12}\\ -\rho p_{21} & \alpha_2 - \rho p_{22}\end{pmatrix},\qquad a^F_i = \frac{1}{\alpha_i - \rho p_{ii}} .$$

Suppose the long-run Taylor principle holds (the spectral radius of $M$ is below $1$).

1. *Well-defined coefficients.* $\alpha_i > \rho p_{ii}$ for $i = 1, 2$, so $a^F_i \ge 0$.
2. *The solution* (equations (20)–(23)). The undetermined-coefficient system $A(a_1, a_2)^\top = (1, 1)^\top$ has the solution below, and $\pi_{it} = a_ir_t$ is a bounded solution,
    where

    $$a_1 = a^F_1\frac{1 + \rho p_{12}a^F_2}{1 - \rho^2p_{12}p_{21}a^F_1a^F_2},\qquad a_2 = a^F_2\frac{1 + \rho p_{21}a^F_1}{1 - \rho^2p_{12}p_{21}a^F_1a^F_2} .$$

    By part 1 of the linked page it is the only bounded solution.

3. *Volatility across regimes.* If $\alpha_1 > \alpha_2$, then $a_1 < a_2$.
4. *Comparative statics.* If $0 < \rho < 1$ and $p_{12}, p_{21} > 0$, then $a_1$ and $a_2$ are strictly decreasing in both $\alpha_1$ and $\alpha_2$ and strictly increasing in $\rho$, and $a^F_i$
    is strictly increasing in $p_{ii}$ and strictly decreasing in $\alpha_i$, and, if $p_{ii} > 0$, strictly increasing in $\rho$.

The source derives these coefficients by the method of undetermined coefficients and states the sign properties in its Section I.C. The page assumes $0 < \rho < 1$ and $p_{12}, p_{21} > 0$ in part 4, under which it states the source's further statements that $a_1$ and $a_2$ are strictly decreasing in both $\alpha_1$ and $\alpha_2$ and strictly increasing in $\rho$, and that $a^F_i$ is strictly increasing in $p_{ii}$.

## Depends on

- [Long-run Taylor principle in a Markov-switching Fisherian model](long-run-taylor-principle-in-a-markov-switching-fisherian-model.md)

## Proof depends on

None.

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Section I, equations (2)–(11) (pp.610–611), and Section I.C, equations (15)–(24) and the paragraph after them (p.614).
