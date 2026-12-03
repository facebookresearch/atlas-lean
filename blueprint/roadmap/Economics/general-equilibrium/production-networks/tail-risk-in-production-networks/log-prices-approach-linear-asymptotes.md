# Log prices approach linear asymptotes

In the [nested CES production network economy](nested-ces-production-network-economy.md), take the wage as numeraire, $W = 1$, and let $p(z) = (\log P_1, \dots, \log P_N)$ be the equilibrium log prices as a function of log productivities $z = (\log Z_i)_i \in \mathbb{R}^N$. For a direction $\theta \in \mathbb{R}^N$, let $\varphi(\theta)$ be the solution of the recursion in [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md).

**Theorem.** For every $\theta \in \mathbb{R}^N$ there is $\mu(\theta) \in \mathbb{R}^N$ such that

$$\lim_{t\to\infty}\bigl|p_i(\theta t) - \bigl(\mu_i(\theta) + \varphi_i(\theta)\,t\bigr)\bigr| = 0 \qquad (i = 1, \dots, N),$$

and $\theta \mapsto \mu(\theta)$ is continuous.

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)

## Proof sketch

A proof must:

- derive the log price system from marginal-cost pricing and the CES unit cost:

    $$p_i = -z_i + \frac{\alpha}{1-\sigma_i}\log\sum_jA_{i,j}e^{(1-\sigma_i)p_j}$$

    for $\sigma_i \ne 1$, and its Cobb–Douglas counterpart for $\sigma_i = 1$, and show that it has a unique solution for each $z$;

- show that $p(\theta t)/t \to \varphi(\theta)$, using that the log-sum-exp $\frac{1}{(1-\sigma_i)t}\log\sum_jA_{i,j}e^{(1-\sigma_i)t\,x_j}$ converges to $\max_{j \in S_i}x_j$ or $\min_{j \in S_i}x_j$ as $t \to \infty$, uniformly on bounded sets, together with the sup-norm contraction from [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md);
- identify the constant terms: once the maximizing or minimizing inputs are fixed, which happens for large $t$ outside ties, the remainder satisfies a contracting affine recursion, whose fixed point is $\mu(\theta)$. Ties between inputs need a separate argument, through the log of the number of tied inputs, and continuity of $\mu$ must be shown across directions where the active inputs change.

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 3.1, the polar representation (5) and Lemma 1, with equations (6)–(8) and its proof in Appendix A.1. Locators are to NBER Working Paper 30479 (September 2022), whose text was read, by PDF page; the published numbering was not checked. Pages 11–13 and 40–42.
