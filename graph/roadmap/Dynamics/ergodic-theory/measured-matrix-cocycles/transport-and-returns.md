# Transporting Lyapunov flags and changing the clock

A measured factor changes where a matrix is read; a change of basis changes its coordinates. Neither changes the number of time steps. Taking a product between visits to a section does change that number. In each case start with a probability-preserving base and a real invertible matrix cocycle whose one-step positive log norms, forward and inverse, are integrable.

## Expansion

- For a measurable factor $h:(X,\mu,T)\to(Y,\nu,S)$ with $h_*\mu=\nu$ and $h\circ T=S\circ h$ almost everywhere, the $n$-step product of $N\circ h$ is $N_n\circ h$ almost everywhere. Both log moments and the common full-measure set for all vectors pull back, so the rates and flag are $\lambda_i\circ h$ and $V_i\circ h$, with the same multiplicities.
- For measurable $C:X\to GL_d(\mathbb R)$ with both $\log^+\|C\|$ and $\log^+\|C^{-1}\|$ integrable, the change $M'(x)=C(Tx)M(x)C(x)^{-1}$ preserves both log-moment conditions. Identity, inversion and composition of the coordinate changes give an equivalence relation. The $n$-step products telescope to $C(T^nx)P_n(x)C(x)^{-1}$.
- For either sign and each $\varepsilon>0$, the probabilities that $\log^+\|C(T^nx)^{\pm1}\|>n\varepsilon$ are summable by stationarity and integrability. Thus both endpoint logs are $o(n)$ almost everywhere. Comparing vector norms in both directions gives unchanged rates and the transported flag $C(x)V_i(x)$, with unchanged multiplicities.
- Let $A$ have positive measure and use its normalized probability $\mu_A$, its first positive return time $r$, and its first-return map $I$. Recurrence gives finite successive returns almost everywhere in $A$. For $Q(x)=P_{r(x)}(x)$, submultiplicativity bounds each $\log^+\|Q(x)^{\pm1}\|$ by the excursion sum of the corresponding $\log^+\|M^{\pm1}\|$, using the operator norm and $\log^+t=\max(0,\log t)$. For nonnegative measurable $f$, the bound is $\int_A\sum_{j=0}^{r(x)-1}f(T^jx)\,d\mu(x)\le\int_X f\,d\mu$. To see the disjointness, truncate at $0\le j\le N$ and shift each term by $N-j$ using stationarity: its integrand is $f(T^Nx)$ on the event that the last visit to $A$ through time $N$ occurred at $N-j$. The bound gives both induced log moments, and taking $f=1$ also gives $r\in L^1(\mu_A)$.
- With $r_k(x)=\sum_{j=0}^{k-1}r(I^jx)$, the induced $k$-step product is $P_{r_k(x)}(x)$. Birkhoff on the return map gives $r_k/k\to b=\mathbb E_{\mu_A}[r\mid\mathcal I_I]$ almost everywhere, where $\mathcal I_I$ is the sigma-algebra of sets invariant modulo $\mu_A$-null sets and $1\le b<\infty$ almost everywhere. If $T$ is ergodic, $I$ is ergodic and Kac’s formula gives $b=1/\mu(A)$. Restricting each original vector limit to the times $r_k$ and multiplying by $r_k/k$ scales every rate at $x$ by $b(x)$ without changing the flag or multiplicities.
- On the uniform three-cycle with a singleton section and constant scalar matrix $2$, the first return from the section takes three steps and the induced exponent is $\log 8$. On the entire cycle the positive entrance times are $1,2,3$, so their ambient time average is $2$, not the return-map average $3$.

## Depends on


- [The forward growth filtration](lyapunov-flags.md)
- [Recurrence within a set of finite invariant measure](../ae-frequently-mem-of-mem.md)
- [The first-return map preserves the section probability](first-return-preserves-measure.md)

## Proof depends on


- [Sublinear endpoint growth](../kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md)
- [Pointwise conditional-expectation limit](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)
- [Kac’s formula for the mean first return](kac-first-return-mean.md)
- [First returns inherit ergodicity](first-return-inherits-ergodicity.md)
- [The induced product equals the product at the return time](product-at-successive-returns.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, §1.2, Theorem 1.2, pp. 33–34; Lemma 2.10, pp. 51–52; Exercises E.9–10 and solutions, pp. 65, 71; E.17(1–4) and solution, pp. 67–68, 74–76. The clock in part (4) is the sum of successive return lengths along $I$, as in part (3).
