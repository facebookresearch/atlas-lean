# Stationary distribution of the reversible mutation–selection model for phase-variable genes

**Model.** A very large clonal bacterial population carries $\ell$ phase-variable genes, each in state $1$ or $2$ (for example ON/OFF), so a genotype is one of $2^\ell$ states, and the population is described by a distribution on the genotypes: a real vector indexed by the genotypes with nonnegative entries summing to one. Let $0 < p_i, q_i < 1$ for $i = 1, \dots, \ell$. Each gene $i$ switches independently per generation by the reversible mutation matrix

$$T_i = \begin{pmatrix} 1 - p_i & p_i\\ q_i & 1 - q_i\end{pmatrix},$$

and the [mutation matrix](../mutation-matrix.md) on the genotypes is $T = T_1\otimes\cdots\otimes T_\ell$. The [mutation model](../mutation-step.md) is $\pi(n) = \pi(n-1)T$. For a fitness vector $\gamma = (\gamma(y))_y$ indexed by the genotypes and $I_\gamma = \mathrm{diag}(\gamma)$, the [mutation–selection model](../selection-step.md) is

$$\pi_{\mathrm{sel}}(n) = \frac{\pi_{\mathrm{sel}}(n-1)\,T\,I_\gamma}{\gamma\cdot\pi_{\mathrm{sel}}(n-1)T}.$$

**Proposition.**

1. *Mutation only.* From every initial distribution $\pi(0)$, $\pi(n)$ converges as $n\to\infty$ to the product $\pi^\infty = \pi^\infty_1\otimes\cdots\otimes\pi^\infty_\ell$ of the single-gene laws $\pi^\infty_i = \big(q_i/(p_i+q_i),\ p_i/(p_i+q_i)\big)$, that is, $\pi^\infty(y) = \prod_i \pi^\infty_i(y_i)$.
2. *Mutation and selection.* Let $\gamma(y) > 0$ for every genotype $y$. The mutation–selection model has a stationary distribution $\pi^\infty_{\mathrm{sel}}$ with positive entries, it is the only stationary distribution, and $\pi_{\mathrm{sel}}(n)$ converges to it from every initial distribution.
3. *Multiplicative fitness.* Let $\gamma(y) = \prod_i \gamma_i(y_i)$ ($\gamma = \gamma_1\otimes\cdots\otimes\gamma_\ell$), where $\gamma_i = (\gamma_i^1, \gamma_i^2)$ gives the fitness $\gamma_i^1 > 0$ of gene $i$ in its first state and $\gamma_i^2 > 0$ in its second, and put $\Delta\gamma_i = \gamma_i^2 - \gamma_i^1$ and

    $$\pi^{\infty,1}_{\mathrm{sel},i} = \frac{2\gamma_i^1 q_i}{(1-q_i)\Delta\gamma_i + \gamma_i^1(p_i+q_i) + \sqrt{(\gamma_i^1p_i + \gamma_i^2q_i)^2 + 2(\gamma_i^1p_i - \gamma_i^2q_i)\Delta\gamma_i + (\Delta\gamma_i)^2}},$$

    and $\pi^{\infty,2}_{\mathrm{sel},i} = 1 - \pi^{\infty,1}_{\mathrm{sel},i}$. Then $0 < \pi^{\infty,1}_{\mathrm{sel},i} < 1$, and the product $\pi^\infty_{\mathrm{sel}} = \pi^\infty_{\mathrm{sel},1}\otimes\cdots\otimes\pi^\infty_{\mathrm{sel},\ell}$ of the single-gene laws $\pi^\infty_{\mathrm{sel},i} = (\pi^{\infty,1}_{\mathrm{sel},i}, \pi^{\infty,2}_{\mathrm{sel},i})$ is a distribution, stationary for the mutation–selection model, and the limit of $\pi_{\mathrm{sel}}(n)$ from every initial distribution.
4. *Equal fitness.* If $\gamma_i^1 = \gamma_i^2 > 0$, then $\pi^{\infty,1}_{\mathrm{sel},i} = q_i/(p_i+q_i)$, the mutation-only value.
5. *Negative fitness.* For $\gamma_i^1 = \gamma_i^2 = -1$ the denominator of $\pi^{\infty,1}_{\mathrm{sel},i}$ is $-(p_i+q_i) + \sqrt{(p_i+q_i)^2} = 0$.

## Sources

- C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in Bacteria: Modelling and Calibration", *Bulletin of Mathematical Biology* 81 (2019), 639–675, <https://doi.org/10.1007/s11538-018-0529-9>. Numbering as in the preprint arXiv:1803.01767v2, <https://arxiv.org/abs/1803.01767v2>: the definition of the mutation–selection model (p. 10, "all $\gamma^i \ge 1$"), Assumptions 2.2–2.3, Propositions 2.1–2.4 (limits of the mutation and mutation–selection models and the product-form stationary distribution) and Lemma A.1 (single gene); Assumptions 2.2 and 2.3 are on pp. 8 and 11, Propositions 2.1–2.3 on p. 12, Proposition 2.4 on p. 13, and Lemma A.1 with the proof of Proposition 2.4 in Appendix A, pp. 34–35. The source takes every $\gamma(y) \ge 1$, and every $\gamma_i^1, \gamma_i^2 \ge 1$ with $\min(\gamma_i^1, \gamma_i^2) = 1$; it states that the limit in item 2 exists for every initial distribution (Proposition 2.2), and proves that it does not depend on the initial distribution under the extra hypothesis that some number of steps of the model contracts the $\ell^1$ distance between distributions by a factor $c < 1$ (Proposition 2.3). In item 3 it shows that the product is stationary (Proposition 2.4), the single-gene first entry being the unique root in $(0, 1)$ of a quadratic equation (Lemma A.1). Uniqueness for every positive fitness vector in item 2, the limit in item 3, and items 4 and 5 are derived here.
