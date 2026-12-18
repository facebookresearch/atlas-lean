# Rank-four haplotype moment equations for squared disequilibrium

In the neutral two-locus Wright–Fisher diffusion without mutation, fix a finite scaled recombination rate $\rho\ge 0$ and any initial state arising from four nonnegative haplotype frequencies summing to one. Let $p_t,q_t$ be the frequencies of one distinguished allele at each locus, $g_t$ the frequency of the haplotype carrying both, and $D_t=g_t-p_tq_t$. The three moments entering $\mathbb E[D_t^2]=u(t)-2v(t)+w(t)$ are $u(t)=\mathbb E[g_t^2]$, $v(t)=\mathbb E[p_tq_tg_t]$, and $w(t)=\mathbb E[p_t^2q_t^2]$. They satisfy, for $t>0$ and with right derivatives at $t=0$,

$$
\begin{aligned}
u'(t)&=-(1+\rho)u(t)+\rho v(t)+\mathbb E[g_t],\\
v'(t)&=u(t)-(3+\rho/2)v(t)+(\rho/2)w(t)+\mathbb E[p_tg_t+q_tg_t],\\
w'(t)&=4v(t)-6w(t)+\mathbb E[p_tq_t^2+p_t^2q_t].
\end{aligned}
$$

All expectations are under the law of the diffusion with the specified initial state.

## Depends on

- [Generator of the two-locus Wright–Fisher diffusion](../two-locus-generator.md)
- [Frequency of allele A as a polynomial](../freq-fst-poly.md)
- [Frequency of allele B as a polynomial](../freq-snd-poly.md)
- [Linkage disequilibrium polynomial](../diseq-poly.md)

## Proof depends on

- [Common recurrence for diffusion moments and ancestral lineage counts](two-locus-monomial-moment-recurrence.md)

## Sources

- S. Mano, Duality between the two-locus Wright–Fisher diffusion model and the ancestral process with recombination, J. Appl. Probab. 50 (2013), 256–271, arXiv:1201.5557v2, Section 4, equation (4.1) at rank $j=4$, p. 14.
