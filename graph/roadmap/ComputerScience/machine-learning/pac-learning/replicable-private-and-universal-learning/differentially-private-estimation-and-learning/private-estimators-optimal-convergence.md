# Differentially private estimators with optimal convergence rates

For a broad class of asymptotically normal statistics, sample-and-aggregate gives $\varepsilon$-differentially private estimators with the same normal limit as the non-private estimator, so privacy costs nothing in asymptotic efficiency.

Let $X_1, \dots, X_n$ be i.i.d. from $P_\theta$, $\theta \in \Theta \subseteq \mathbb{R}^p$, and let $T$ be an estimator taking values in a known bounded set and satisfying the source's approximate-normality conditions at the block size used: for $k = n^{\gamma}$ with a fixed $\gamma \in (0,1)$, the estimator on $k$ observations is asymptotically $N(\theta, \Sigma(\theta)/k)$ with bias $o(n^{-1/2})$ (not merely $o(k^{-1/2})$) and with concentration of its fluctuations at scale $k^{-1/2}$ strong enough (for example sub-Gaussian) to make a Winsorization at radius of order $\sqrt{\log n/k}$ negligible.

**Theorem (Smith).** Under these conditions, for every fixed $\varepsilon > 0$ there is an $\varepsilon$-differentially private estimator $T^{\mathrm{priv}}$ — split the sample into $n/k$ blocks of size $k$, apply $T$ to each block, privately estimate a Winsorization interval, and release the Winsorized mean of the block estimates plus Laplace noise of scale proportional to its sensitivity — such that

$$
\sqrt n\big( T^{\mathrm{priv}}(X_1, \dots, X_n) - \theta \big) \xrightarrow{d} N\big(0, \Sigma(\theta)\big),
$$

the same limit as $\sqrt n(T - \theta)$ for the full-sample estimator; for maximum likelihood estimators in regular parametric families satisfying the conditions, the private estimator is asymptotically efficient.

## Expansion

The average of the $n/k$ block estimates has variance $\Sigma/n$ up to $o(1/n)$ and, by the bias condition, bias $o(n^{-1/2})$; asymptotic normality follows from a Lyapunov argument. One observation changes one block estimate, so with a Winsorization interval of width of order $\sqrt{\log n/k}$ the sensitivity of the Winsorized mean is of order $\sqrt{k\log n}/n$, and the Laplace noise is $o(n^{-1/2})$ because $k\log n = o(n)$; the concentration condition makes the Winsorization and the private interval estimation asymptotically harmless. A block-level bias of order $1/(\sqrt k\log k)$ would violate the bias condition and is excluded. A good expansion adds pages for sample-and-aggregate, private Winsorization and the bias-variance accounting.

## Depends on

- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)
- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Smooth sensitivity and sample-and-aggregate](smooth-sensitivity-framework.md)

## Sources

- Adam Smith, *Privacy-preserving statistical estimation with optimal convergence rates*, Proceedings of the 43rd ACM Symposium on Theory of Computing (STOC 2011) (2011), main theorem and Section 3 (sample-and-aggregate with Winsorized mean). <https://doi.org/10.1145/1993636.1993743>
