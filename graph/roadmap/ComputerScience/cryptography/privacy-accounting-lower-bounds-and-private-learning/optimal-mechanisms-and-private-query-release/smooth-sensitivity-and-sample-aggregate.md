# Smooth sensitivity and the sample-and-aggregate framework

Nissim, Raskhodnikova and Smith calibrated noise to a smooth upper bound on local sensitivity, releasing statistics such as the median with much less noise on typical inputs, and built the sample-and-aggregate framework on top of it.

**Theorem (Nissim–Raskhodnikova–Smith, 2007).** Let $\mathcal{D}$ be a row domain, $n \ge 1$, and $f : \mathcal{D}^n \to \mathbb{R}^d$ such that its local sensitivity $LS_f(x) = \sup_{y : d(x,y) = 1} \lVert f(x) - f(y) \rVert$ (with value $0$ if $x$ has no neighbour) is finite for every $x$, where $d$ is Hamming distance. For $\beta > 0$, a function $S : \mathcal{D}^n \to [0, \infty)$ is a $\beta$-smooth upper bound on $LS_f$ if $S(x) \ge LS_f(x)$ for all $x$ and $S(x) \le e^{\beta} S(y)$ whenever $d(x, y) = 1$. Since $\mathcal{D}^n$ is connected under Hamming distance, such an $S$ is either identically zero (which forces $f$ to be constant) or strictly positive everywhere.

(a) If the $\beta$-smooth sensitivity $S^*_{f,\beta}(x) = \sup_{y \in \mathcal{D}^n} LS_f(y)\, e^{-\beta d(x,y)}$ is finite (for instance when $f$ has finite global sensitivity), it is a $\beta$-smooth upper bound on $LS_f$ and it is pointwise below every other $\beta$-smooth upper bound.

(b) Let $\varepsilon > 0$, $\delta \in [0,1)$ and $\alpha > 0$. Call a probability distribution $h$ on $\mathbb{R}^d$ $(\alpha, \beta)$-admissible if for all $\lVert \Delta \rVert \le \alpha$, all $\lvert \lambda \rvert \le \beta$ and all measurable $T \subseteq \mathbb{R}^d$, $\Pr_{Z \sim h}[Z \in T] \le e^{\varepsilon/2} \Pr_{Z \sim h}[Z \in T + \Delta] + \delta/2$ and $\Pr_{Z \sim h}[Z \in T] \le e^{\varepsilon/2} \Pr_{Z \sim h}[Z \in e^{\lambda} T] + \delta/2$. Let $h$ be $(\alpha, \beta)$-admissible and let $S$ be a finite $\beta$-smooth upper bound on $LS_f$. If $S$ is strictly positive, the mechanism $x \mapsto f(x) + \frac{S(x)}{\alpha} Z$ with $Z \sim h$ is $(\varepsilon, \delta')$-differentially private with $\delta' = (1 + e^{\varepsilon/2})\,\delta/2$; in particular it is $(\varepsilon, 0)$-differentially private when $\delta = 0$. If instead the per-operation additive slack in both admissibility inequalities is $\delta/(1 + e^{\varepsilon/2})$ (with the same exponent $\varepsilon/2$), the mechanism is $(\varepsilon, \delta)$-differentially private. If $S \equiv 0$, releasing $f(x)$ exactly is $(0, 0)$-differentially private.

(c) For $d = 1$ and $\gamma > 1$, the density proportional to $1/(1 + \lvert z \rvert^\gamma)$ is $\bigl(\varepsilon/(2(\gamma+1)),\ \varepsilon/(2(\gamma+1))\bigr)$-admissible with $\delta = 0$. A larger dilation parameter such as $\beta = \varepsilon/\gamma$ fails: for $\gamma = 3$ the ratio of the masses of $[u, \infty)$ and $[e^{\beta}u, \infty)$ tends to $e^{(\gamma - 1)\beta} = e^{2\varepsilon/3} > e^{\varepsilon/2}$ as $u \to \infty$.

(d) For the median of $n$ values in a bounded interval $[0, \Lambda]$, sorted as $x_1 \le \dots \le x_n$ with $n$ odd, $m = (n+1)/2$, and the conventions $x_i = 0$ for $i \le 0$ and $x_i = \Lambda$ for $i > n$,

$$
S^*_{\mathrm{med}, \beta}(x) = \max_{k = 0, \dots, n}\ e^{-k \beta} \max_{t = 0, \dots, k+1} (x_{m+t} - x_{m+t-k-1}).
$$

## Expansion

Smoothness of $S^*$ follows from the triangle inequality for Hamming distance, and minimality from unrolling the smoothness condition along a shortest path from $x$ to $y$. The local supremum need not be attained: for $n = 1$ and $f(x) = x$ on $(0, 1)$, $LS_f(1/2) = 1/2$ is a supremum over neighbours that is not a maximum.

For (b), let $x, y$ be neighbours and $T$ measurable. The output at $x$ lies in $T$ exactly when $Z \in A = \alpha(T - f(x))/S(x)$, and at $y$ exactly when $Z \in \alpha(T - f(y))/S(y) = e^{\lambda}(A + \Delta)$, where $\Delta = \alpha(f(x) - f(y))/S(x)$ has norm at most $\alpha$ (since $S(x) \ge LS_f(x)$) and $e^{\lambda} = S(x)/S(y)$ has $\lvert\lambda\rvert \le \beta$ by smoothness. Apply the sliding inequality to $A$ and then the dilation inequality to $A + \Delta$: $\Pr[Z \in A] \le e^{\varepsilon/2}\bigl(e^{\varepsilon/2}\Pr[Z \in e^{\lambda}(A + \Delta)] + \delta/2\bigr) + \delta/2$, which gives the factor $e^{\varepsilon}$ and the additive term $(1 + e^{\varepsilon/2})\delta/2$. The additive terms do not simply add up to $\delta$, because the first is multiplied by $e^{\varepsilon/2}$. With per-operation slack $\delta/(1+e^{\varepsilon/2})$ the same chaining gives total slack exactly $\delta$. For (c), write $h(z) \propto 1/(1 + |z|^\gamma)$. A shift by $|\Delta| \le \alpha$ changes $\log h$ by at most $\gamma|\Delta|$, since $|\tfrac{d}{dz}\log(1 + |z|^\gamma)| \le \gamma$ for $\gamma > 1$. A dilation by $e^{\lambda}$, including its Jacobian factor $e^{\lambda}$, changes the density by a factor between $e^{-(\gamma+1)|\lambda|}$ and $e^{(\gamma+1)|\lambda|}$. Both are at most $e^{\varepsilon/2}$ when $\alpha, |\lambda| \le \varepsilon/(2(\gamma+1))$. Strict positivity of $S$ is needed for the rescaling. Finiteness of $S$ is needed for the noise scale to be defined; on an unbounded real domain the identity statistic at $n = 1$ has infinite local sensitivity and the mechanism is not defined. The sample-and-aggregate framework applies these results to an aggregation of evaluations of $f$ on random disjoint subsamples, with accuracy guarantees that depend on how well subsamples approximate $f(x)$; that framework is a separate result.

Key unstated prerequisites needed before this node is ready for formalization:

- Local sensitivity as a supremum, nonnegative $\beta$-smooth upper bounds, the dichotomy between identically zero and strictly positive bounds, and the smooth sensitivity with the finiteness convention.
- Admissible noise distributions with sliding and dilation properties, and the chaining of the two inequalities with its additive error.
- Computation of smooth sensitivity for the median from order statistics.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- K. Nissim, S. Raskhodnikova and A. Smith, "Smooth sensitivity and sampling in private data analysis", Proc. 39th ACM STOC (2007), 75–84, [https://doi.org/10.1145/1250790.1250803](https://doi.org/10.1145/1250790.1250803) (Definitions 2.1–2.4, Lemma 2.3, Lemma 2.5, Example 2 and Claim 3.3 (median); sample and aggregate is §4).
- K. Nissim, S. Raskhodnikova and A. Smith, "Smooth sensitivity and sampling in private data analysis", full version draft v1, [NRS07 full draft v1](https://cs-people.bu.edu/ads22/pubs/NRS07/NRS07-full-draft-v1.pdf) (Lemma 2.7: the density proportional to $1/(1+|z|^\gamma)$ is $(\varepsilon/[2(\gamma+1)], \varepsilon/[2(\gamma+1)])$-admissible in one dimension).
