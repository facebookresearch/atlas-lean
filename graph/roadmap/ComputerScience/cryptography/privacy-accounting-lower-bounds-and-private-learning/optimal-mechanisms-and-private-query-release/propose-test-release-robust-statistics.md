# Differential privacy and robust statistics: propose-test-release

Dwork and Lei introduced propose-test-release: privately test whether a dataset is far from any dataset on which a statistic is sensitive, and add small noise only if the test passes.

**Theorem (Dwork–Lei, 2009).** Let $\mathcal{X}$ be a row domain, $f : \mathcal{X}^n \to \mathbb{R}$ a function, $b > 0$ a proposed sensitivity bound, $\varepsilon > 0$ and $0 < \delta < 1$. Call $x \in \mathcal{X}^n$ bad if its local sensitivity $\max\{\lvert f(x) - f(x') \rvert : x' \text{ neighbours } x\}$ exceeds $b$, and let $d_b(x) \in \{0, 1, 2, \dots\} \cup \{\infty\}$ be the Hamming distance from $x$ to the nearest bad dataset, with $d_b(x) = \infty$ if no dataset is bad. The mechanism computes $\hat d = d_b(x) + Z$ with $Z \sim \mathrm{Lap}(1/\varepsilon)$ (with $\hat d = \infty$ if $d_b(x) = \infty$), outputs $\bot$ if $\hat d \le \ln(1/\delta)/\varepsilon$, and otherwise outputs $f(x) + \mathrm{Lap}(b/\varepsilon)$. This mechanism is $(2\varepsilon, \delta)$-differentially private with respect to changing one row. Moreover, if $d_b(x) > \ln(1/\delta)/\varepsilon + t$ then it outputs a value (rather than $\bot$) with probability at least $1 - \frac{1}{2} e^{-\varepsilon t}$.

## Expansion

The function $d_b$ changes by at most $1$ between neighbours (including the value $\infty$, which is shared by all datasets when no bad dataset exists), so the test is $\varepsilon$-differentially private. Consider neighbours $x, x'$ and an event $S$. If both are bad, each passes the test with probability at most $\Pr[Z > \ln(1/\delta)/\varepsilon] = \delta/2$, so outside the $\bot$ outcome, whose probabilities are within $e^{\varepsilon}$, everything is absorbed in the additive $\delta$. If at least one of them, say $x$, is good, then $\lvert f(x) - f(x') \rvert \le LS_f(x) \le b$ because $x'$ is a neighbour of $x$; the release step is then $\varepsilon$-differentially private across this edge, and composition with the test gives the factor $e^{2\varepsilon}$. It suffices that one endpoint is good for the change across the edge to be at most $b$; edges between two bad datasets are handled entirely by the test. The paper applies this framework to robust estimators of scale, location and regression coefficients under distributional assumptions; those accuracy statements are separate results and are not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Local sensitivity, Hamming distance to the set of bad datasets, and the convention for the case with no bad dataset.
- Laplace mechanism, Laplace tail bounds, and basic composition with an additive $\delta$.
- Case analysis on edges with at least one good endpoint.

## Depends on

- [The Laplace mechanism is differentially private](../../laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- C. Dwork and J. Lei, "Differential privacy and robust statistics", Proc. 41st ACM STOC (2009), 371–380, [https://doi.org/10.1145/1536414.1536466](https://doi.org/10.1145/1536414.1536466) (the generic propose-test-release theorem; the robust estimators are separate results).
