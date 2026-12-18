# Common recurrence for diffusion moments and ancestral lineage counts

Fix a finite scaled recombination rate $\rho\ge 0$. In the neutral two-locus Wright–Fisher diffusion without mutation, let $p_t$ and $q_t$ be the frequencies of one distinguished allele at each locus, let $D_t$ be linkage disequilibrium for those alleles, and let $g_t=p_tq_t+D_t$ be the frequency of the haplotype carrying both. Start at any fixed state arising from four nonnegative haplotype frequencies summing to one. For nonnegative integers $\ell,m,n$ with $s=\ell+m+n>0$, put $M_{\ell,m,n}(t)=\mathbb E[p_t^\ell q_t^m g_t^n]$, with $0^0=1$. The moment family satisfies the following system for $t>0$, with a right derivative at $t=0$:

$$
\begin{aligned}
\frac{d}{dt}M_{\ell,m,n}={}&-\frac{s(s-1)+n\rho}{2}M_{\ell,m,n}+\frac{n\rho}{2}M_{\ell+1,m+1,n-1}\\
&+\ell m M_{\ell-1,m-1,n+1}+\frac{\ell(\ell-1+2n)}{2}M_{\ell-1,m,n}\\
&+\frac{m(m-1+2n)}{2}M_{\ell,m-1,n}+\frac{n(n-1)}{2}M_{\ell,m,n-1}.
\end{aligned}
$$

Terms with zero coefficient are omitted, and $M_{\ell,m,n}(0)=p_0^\ell q_0^m g_0^n$. The operator on the right is the backward generator of the ancestral count chain: $\ell,m,n$ count lines carrying only the first locus, only the second locus, and both loci, respectively. Each unordered pair merges at rate $1$ and retains the union of its loci; each line carrying both loci splits at rate $\rho/2$ into one line for each locus, including when it is the only line.

## Depends on

- [Generator of the two-locus Wright–Fisher diffusion](../two-locus-generator.md)
- [Frequency of allele A as a polynomial](../freq-fst-poly.md)
- [Frequency of allele B as a polynomial](../freq-snd-poly.md)
- [Linkage disequilibrium polynomial](../diseq-poly.md)
- [Two-locus ancestral process for n sequences](../two-locus-ancestral-process-for-n-sequences.md)

## Proof depends on

None.

## Sources

- S. Mano, Duality between the two-locus Wright–Fisher diffusion model and the ancestral process with recombination, J. Appl. Probab. 50 (2013), 256–271, arXiv:1201.5557v2, Section 3, equations (3.1)–(3.2) and the proof of Lemma 3.1, pp. 10–12.
