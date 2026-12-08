# Lineage extinction is almost sure exactly from the threshold on

For a probability law
$\mu$ of the cycle length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, the
Galton–Watson process with offspring law
$(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$ dies out with probability $1$
iff $m \ge m_*$. Its mean $2\,\mathcal L\mu(m)$ is below $1$ for $m > m_*$ (subcritical;
`extinctionThreshold_lt_iff`), equal to $1$ at $m = m_*$ (critical;
`meanOffspring_extinctionThreshold`), where extinction is still almost sure, and above $1$ for
$m < m_*$ (supercritical; `lt_extinctionThreshold_iff`), where the extinction probability is
less than $1$: it is the least fixed point in $[0, 1]$ of the generating function of the
offspring law (`isLeast_extinctionProb_binaryOffspring`).

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 2.2 and Section 3.1, Eqs. (3.3) and (3.4), <https://arxiv.org/abs/2003.09342>; the Galton–Watson extinction criterion, K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), ch. I, for the binary law (`extinctionProb_binaryOffspring_eq_one_iff`).
