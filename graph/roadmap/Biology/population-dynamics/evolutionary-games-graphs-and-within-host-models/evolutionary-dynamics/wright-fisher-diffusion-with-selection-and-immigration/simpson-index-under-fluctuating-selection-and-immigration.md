# Simpson index under fluctuating selection and immigration

A local community of $J$ individuals of $S+1$ species evolves by a Moran process with immigration from a metacommunity with species proportions $p_t=(p_t^1,\dots,p_t^{S+1})$; the immigration probability $m^J_t$ and the selective advantages $s^{i,J}_t$ form a random environment. Under the source's Assumption (A) (the metacommunity proportions $p$ are constant; $(m^J)$ and $(s^J)$ are independent autonomous Markov chains whose rescaled versions $Jm^J_{\lfloor tJ^2\rfloor}$ and $Js^J_{\lfloor tJ^2\rfloor}$ take values in finite sets, are bounded uniformly in $J$, and have rescaled transition probabilities $J^2P(x,x',J^{-2})$ converging to jump rates as $J\to\infty$, so that the limits $m_t$, $s_t$ are Markov jump processes), under weak selection and rare immigration, $Js^{i,J}_t\to s^i_t$ and $Jm^J_t\to m_t$, and with time sped up by $J^2$ the species proportions $X_t=(X^1_t,\dots,X^{S+1}_t)$ converge in law to the solution of

$$ dX^i_t=\Big[m_t(p^i_t-X^i_t)+X^i_t\Big(s^i_t-\sum_k s^k_tX^k_t\Big)\Big]dt+\big(\sigma(X_t)\,dB_t\big)_i,\qquad (\sigma\sigma^{\top})_{ij}=2x^i(\delta_{ij}-x^j). $$

**Proposition.** The Simpson index $\mathscr S_t=\sum_{i=1}^{S+1}(X^i_t)^2$ (the probability that two randomly chosen individuals belong to the same species) satisfies

$$ d\mathscr S_t=\Big[2(1-\mathscr S_t)-2\sum_i s^i_tX^i_t(\mathscr S_t-X^i_t)+2m_t\Big(\sum_i p^i_tX^i_t-\mathscr S_t\Big)\Big]dt+dM_t $$

with $M$ a martingale: the three drift terms are neutral drift towards monodominance, a selection term, and an immigration term pulling towards the metacommunity overlap $\sum_ip^iX^i$. For two species without immigration and with $|s_t|<2$ the drift of $\mathscr S_t$ is nonnegative (Comment 1); for $S+1$ species without immigration this holds when all $|s^i_t|<1/2$ (Proposition 19); in the two-species case with $m=0$ and $\|s\|_\infty<2$, $E[\mathscr S_t]$ is increasing.

For two species with a deterministic environment (equivalently, quenched: a fixed realization of $m_t$, $s_t$, $p_t$, with expectations taken over the demographic noise only), $X=X^1$ and $\mathscr S=X^2+(1-X)^2$, so $E\mathscr S_t=1-2M_1(t)+2M_2(t)$ with $M_j(t)=E[X_t^j]$, and Itô's formula gives the moment hierarchy

$$ \frac{d}{dt}M_j=j(j-1+m_tp_t)M_{j-1}+j(s_t-(j-1)-m_t)M_j-js_tM_{j+1},\qquad M_0=1. $$

Truncating at order $n$ (dropping the last selection term) gives a closed tridiagonal linear system with solution $\tilde M^n_t$ whose $j$-th coordinate converges, as $n\to\infty$, to $E[X^j_t]$ for each fixed $j$. On a time interval $[0,T]$ the error vector $\Delta^n_t(j)=s_t^{j-1}\big(E[X^j_t]-\tilde M^n_t(j)\big)/(j-1)!$ satisfies $\|\Delta^n_t\|_2\le C(T)\sqrt n\,\|s\|_\infty^{n-1}/(n-1)!$ for $t\le T$, with a constant $C(T)$ independent of $n$ that grows exponentially in $T$; this approximates the expected Simpson index forward in time at a controlled rate on bounded time intervals. (The source's Theorem 5 prints the bound $\sqrt n\,\|s\|_\infty^{n-1}/(n-1)!$ without a constant; its proof produces the constant, which carries a factor $t$ and the exponential of the integral over $[0,t]$ of the symmetrized truncated matrix. Without it the bound is false: for $n=2$, $m=0$, $s\equiv3$ and $X_0=\tfrac12$ the truncated first moment at $t=2$ is $(3e^2-1)/4\approx5.29$, while $E[X_2]\le1$, so the error exceeds $3\sqrt2\approx4.24$.)

## Depends on

- [Species frequency drift](../frequency-drift.md)
- [Instantaneous frequency covariance](../frequency-covariance.md)
- [Probability of a same-type pair](../../../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inv-inverse-simpson-eq-same-type-probabi.md)
- [Simpson drift](../simpson-drift.md)

## Proof depends on

- [Process-level diffusion approximation](../../../../../Probability/markov-chains/martingale-problems/diffusion-approximation-via-identified-limit-laws.md) for the Moran chain in a jump environment
- [Itô's formula for continuous semimartingales](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-continuous-semimartingales-bound.md) on the bounded frequency coordinates
- [Martingale property for progressive integrands](../../../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Simpson drift decomposition](../simpson-drift-eq.md)
- [Drift sign under bounded selection](../simpson-drift-nonneg.md)
- [Two-species Simpson polynomial](../simpson-two.md) and [two-species drift sign](../simpson-drift-two-nonneg.md)
- Moment truncation error bound on bounded time intervals, including uniform control of the symmetrized truncated matrices

## Expansion

Itô's formula for $(X^i)^2$ gives $2X^i\,dX^i+2X^i(1-X^i)\,dt$; summing over species, the quadratic-variation terms add to $2(1-\mathscr S)$, the selection terms to $2\sum_is^i(X^i)^2-2\mathscr S\sum_ks^kX^k$, and the immigration terms to $2m(\sum_ip^iX^i-\mathscr S)$. The moment equations are not closed because selection raises the degree by one; the truncation error is controlled by bounding the neglected term $ns\,E[X^n(1-X)]$, which is small for large $n$, propagated through the truncated system with uniformly bounded symmetrized eigenvalues.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Theorem 3 (diffusion approximation), Proposition 4 (Simpson index equation), Theorem 5 (moment truncation and error bound), Proposition 11 (monotonicity without immigration), Comment 1 and Proposition 19 (sign of the drift). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
