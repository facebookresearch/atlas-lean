# Andrews-Moreira-Stock optimal two-sided invariant similar IV tests

In the Gaussian instrumental-variables model, tests invariant to rotations of the instruments depend only on three quadratic forms, similarity reduces to conditional size given one of them, and this yields a two-sided power envelope that the conditional likelihood ratio test nearly attains.

**Setting.** Use the model and the statistics $S,T,Q_S,Q_{ST},Q_T$ of the conditional likelihood ratio test, with $\Omega$ known, and write $\lambda=\mu'\mu$ for the concentration parameter. The orthogonal group acts by $(S,T)\mapsto(FS,FT)$ for orthogonal $F\in\mathbb R^{k\times k}$; a test $\phi$ is invariant if $\phi(FS,FT)=\phi(S,T)$ for all such $F$. The maximal invariant is the matrix $Q$ with entries $Q_S,Q_{ST},Q_T$, whose law depends on $(\beta,\lambda)$ only.

**Theorem (Andrews, Moreira and Stock 2006).** For $k\ge2$:

- Every invariant test is a function of $Q$.
- An invariant test $\phi(Q)$ is similar at level $\alpha$ for $H_0:\beta=\beta_0$ if and only if $E_{\beta_0}[\phi(Q)\mid Q_T=q_T]=\alpha$ for almost every $q_T$.
- For each alternative $(\beta^*,\lambda^*)$ the point-optimal invariant similar test rejects when the ratio of the density of $Q$ at $(\beta^*,\lambda^*)$ to the null density of $Q$ exceeds its conditional critical value given $Q_T$. Imposing two-sidedness, by invariance to $Q_{ST}\mapsto-Q_{ST}$ or by averaging over $(\beta^*,\lambda^*)$ and the alternative with the same law of $Q_T$ on the other side of $\beta_0$, yields the two-sided power envelope.

The Anderson–Rubin test ($Q_S$ against $\chi^2_k$), the score test ($Q_{ST}^2/Q_T$ against $\chi^2_1$) and the conditional likelihood ratio test belong to this class, and numerical evaluation shows the conditional likelihood ratio test is close to the two-sided envelope.

## Expansion

- Show that $Q$ is a maximal invariant under the orthogonal group and compute its density in terms of $(\beta,\lambda)$.
- Use completeness of $Q_T$ under the null to reduce similarity to conditional size $\alpha$ given $Q_T$.
- Apply the Neyman–Pearson lemma conditionally on $Q_T$ to obtain point-optimal invariant similar tests.
- Symmetrize over the two alternatives sharing the law of $Q_T$ to derive the two-sided envelope.

## Depends on

- [Moreira conditional likelihood ratio test](moreira-conditional-likelihood-ratio-test.md)

## Proof depends on

- [Moreira conditional likelihood ratio test](moreira-conditional-likelihood-ratio-test.md)

## Sources

- D. W. K. Andrews, M. J. Moreira, J. H. Stock (2006). [Optimal Two-Sided Invariant Similar Tests for Instrumental Variables Regression](https://doi.org/10.1111/j.1468-0262.2006.00680.x). *Econometrica* 74, 715-752.
