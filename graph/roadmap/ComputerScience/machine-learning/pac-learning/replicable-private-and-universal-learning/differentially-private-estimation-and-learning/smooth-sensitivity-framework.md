# Smooth sensitivity and sample-and-aggregate

Calibrating noise to a smooth upper bound on local sensitivity, rather than to worst-case global sensitivity, gives $(\varepsilon,\delta)$-differential privacy with far less noise for statistics such as the median.

For a function $f : \mathcal{D}^n \to \mathbb{R}$ on databases with Hamming distance $d$, the local sensitivity is $LS_f(x) = \sup_{y : d(x,y) = 1}|f(x) - f(y)|$. For $\beta > 0$, a function $S : \mathcal{D}^n \to [0, \infty)$ is a $\beta$-smooth upper bound on $LS_f$ if $S(x) \ge LS_f(x)$ for all $x$ and $S(x) \le e^\beta S(y)$ whenever $d(x,y) = 1$; when finite, the smallest such bound is the smooth sensitivity $S^{*}_{f,\beta}(x) = \sup_{y}LS_f(y)e^{-\beta d(x, y)}$. For $\alpha > 0$, a noise density $h$ is $(\alpha, \beta)$-admissible if for all $|\Delta| \le \alpha$, $|\lambda| \le \beta$ and measurable $A$, $\Pr_{Z \sim h}[Z \in A] \le e^{\varepsilon/2}\Pr[Z \in A + \Delta] + \delta'$ and $\Pr[Z \in A] \le e^{\varepsilon/2}\Pr[Z \in e^\lambda A] + \delta'$, where $\delta' = \delta/(1 + e^{\varepsilon/2})$, so that the two comparisons together lose at most $\delta$.

**Theorem (Nissim-Raskhodnikova-Smith).** (i) If $h$ is $(\alpha,\beta)$-admissible and $S$ is a finite measurable $\beta$-smooth upper bound on $LS_f$, then $x \mapsto f(x) + \frac{S(x)}{\alpha}Z$ with $Z \sim h$ is $(\varepsilon, \delta)$-differentially private (when $S(x) = 0$ smoothness forces $S \equiv 0$ on the connected component of $x$, where $f$ is constant). (ii) For $\varepsilon, \delta \in (0,1)$, the Laplace density $\frac12e^{-|z|}$ is admissible with $\alpha = \varepsilon/2$ and $\beta = \varepsilon/(2\ln(1/\delta'))$. (iii) For $\gamma > 1$, the density proportional to $1/(1 + |z|^\gamma)$ is $\big(\frac{\varepsilon}{2(\gamma+1)}, \frac{\varepsilon}{2(\gamma+1)}\big)$-admissible with $\delta = 0$, giving pure $\varepsilon$-differential privacy. (iv) For the median of $n$ values in a bounded interval $[0, \Lambda]$, the smooth sensitivity is computable in $O(n\log n)$ time and is typically much smaller than the global sensitivity $\Lambda$.

## Expansion

Privacy follows from two properties of the noise distribution: a sliding property (shifting $Z$ by at most $\alpha$ changes probabilities by $e^{\varepsilon/2}$ up to $\delta'$) handles the change of $f$ between neighbors, and a dilation property (scaling by $e^{\beta}$) handles the change of $S$; together they give $(\varepsilon, \delta)$-privacy for Laplace noise with the stated parameters. The smoothness condition ensures $S(x) \le e^\beta S(y)$ for neighbors; where $S > 0$ the ratio of the two scales therefore lies in $[e^{-\beta}, e^\beta]$, and where $S = 0$ no noise is added and $f$ does not change. A good expansion adds pages for local and smooth sensitivity, admissible noise distributions, and the median computation.

## Depends on

- [Approximate differential privacy for discrete mechanisms](../../../../cryptography/approximate-differential-privacy/is-approx-dp.md)
- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Approximate differential privacy for discrete mechanisms](../../../../cryptography/approximate-differential-privacy/is-approx-dp.md)
- [Group privacy along a chain](../../../../cryptography/differential-privacy/group.md)

## Sources

- Kobbi Nissim, Sofya Raskhodnikova, Adam Smith, *Smooth sensitivity and sampling in private data analysis*, Proceedings of the 39th ACM Symposium on Theory of Computing (STOC 2007) (2007), Theorem 2.6, Lemma 2.9 and Sections 2-4 (smooth sensitivity, admissible noise and sample-and-aggregate). <https://doi.org/10.1145/1250790.1250803>
