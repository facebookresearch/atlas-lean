# Expected codon-usage entropy under uniform Dirichlet extensions

Fix a finite codon set $I$, the amino-acid partition $\alpha$ of $I$, a partition $\beta$ refining $\alpha$ (each $\beta$-atom lies in an $\alpha$-atom), and a strictly positive amino-acid distribution $q=(q_A)_{A\in\alpha}$. Model *a priori ignorance* of synonymous usage by a random codon distribution $P=(P_i)_{i\in I}$ extending $q$ such that, independently over $A\in\alpha$,

$$q_A^{-1}(P_i)_{i\in A}\sim\mathrm{Dirichlet}(1,\dots,1)\quad(|A|\text{ ones}),$$

that is, the within-amino-acid usage vector is uniform on the simplex of dimension $|A|-1$. Let $\xi_n=\sum_{j=1}^n j^{-1}$ be the $n$-th harmonic number and $N^\beta(A)$ the number of $\beta$-atoms in $A$.

For a finite probability vector $x$, write $H(x)=-\sum_j x_j\log x_j$ (natural logarithm, $0\log 0=0$). For each $B\in\beta$, set $r_B=\sum_{i\in B}P_i$. Write $h(\beta,P)=H(r)$ and $h_P(\beta\mid\alpha)=H(r)-H(q)$.

**Theorem.** The expected conditional entropy of $P$ restricted to $\beta$ is

$$\mathbb E\big[h_P(\beta\mid\alpha)\big]=\sum_{A\in\alpha}q_A\,\xi_{|A|}-\sum_{A\in\alpha}\frac{q_A}{|A|}\sum_{B\in\beta:\,B\subseteq A}|B|\,\xi_{|B|}.$$

**Corollary.** With $h(\alpha,q)=-\sum_A q_A\log q_A$ and the entropy deficit $\Delta^q(\beta,P)=\sum_A q_A\log N^\beta(A)-h_P(\beta\mid\alpha)$,

$$\mathbb E\big[h(\beta,P)\big]=h(\alpha,q)+\sum_{A}q_A\xi_{|A|}-\sum_{A}\frac{q_A}{|A|}\sum_{B\in\beta:\,B\subseteq A}|B|\xi_{|B|},$$

$$\mathbb E\big[\Delta^q(\beta,P)\big]=\sum_{A}q_A\log N^\beta(A)-\sum_{A}q_A\xi_{|A|}+\sum_{A}\frac{q_A}{|A|}\sum_{B\in\beta:\,B\subseteq A}|B|\xi_{|B|}.$$

For the discrete partition $\beta=\mathcal D$ (all $|B|=1$) this reduces to $\mathbb E[\Delta]=\sum_A q_A\big(\log|A|-\xi_{|A|}+1\big)$.

## Expansion

Statement prerequisites:

- [Entropy deficit of codon usage as a Kullback divergence](entropy-deficit-of-codon-usage-as-a-kullback-divergence.md)
- [Dirichlet distribution](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)

## Sources

- A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial chromosomes according to synonymous codon usage*, arXiv:1510.04180 (2015), Section 3, Theorem 2 and Corollary 3. <https://doi.org/10.48550/arXiv.1510.04180>
