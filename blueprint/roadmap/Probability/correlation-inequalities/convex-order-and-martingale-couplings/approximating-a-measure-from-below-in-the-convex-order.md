# Approximating a measure from below in the convex order

In the notation of the page on [convex order for finite measures](convex-order-of-finite-measures.md), let $\gamma \in \mathcal M$. There are finitely supported measures $\gamma^{(n)}$ with $\gamma^{(n)} \preceq_C \gamma^{(n+1)} \preceq_C \gamma$ for every $n$ such that $\int f\,d\gamma^{(n)} \to \int f\,d\gamma$ for every continuous $f$ with $|f(x)| \le a|x| + b$; in particular $\gamma^{(n)} \to \gamma$ weakly and $\int |x|\,d\gamma^{(n)} \to \int |x|\,d\gamma$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Elementary relations in the convex order](elementary-relations-in-the-convex-order.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof

For a partition $\mathcal J$ of $\mathbb R$ into finitely many intervals, let $\gamma_{\mathcal J} = \sum_{J \in \mathcal J} \delta_J$, where $\delta_J$ is the atom with the mass and barycenter of $\gamma|_J$ (omitted if $\gamma(J) = 0$). By the atom criterion and additivity in the elementary relations, $\gamma_{\mathcal J} \preceq_C \gamma$, and $\gamma_{\mathcal J} \preceq_C \gamma_{\mathcal J'}$ when $\mathcal J'$ refines $\mathcal J$. Let $\mathcal J_n$ consist of $]-\infty, -n[$, $[n, \infty[$ and the intervals $[i 2^{-n}, (i + 1) 2^{-n}[$ for $-n 2^n \le i < n 2^n$, and put $\gamma^{(n)} = \gamma_{\mathcal J_n}$; $\mathcal J_{n+1}$ refines $\mathcal J_n$.

Let $f$ be continuous with $|f(x)| \le a|x| + b$, and $\varepsilon > 0$. Choose an integer $N$ with $\int_{|x| \ge N} (a|x| + b)\,d\gamma \le \varepsilon$ and $\omega > 0$ such that $|f(x) - f(y)| \le \varepsilon$ for $x, y \in [-N, N]$ with $|x - y| \le \omega$. For $n \ge N$ with $2^{-n} \le \omega$, the cells of $\mathcal J_n$ inside $[-N, N[$ have width at most $\omega$, so each contributes at most $\varepsilon\, \gamma(J)$ to $|\int_{[-N, N[} f\,d\gamma - \int_{[-N, N[} f\,d\gamma^{(n)}|$, which is at most $\varepsilon \gamma(\mathbb R)$. The remaining cells lie in $\{|x| \ge N\}$, and on them $\gamma^{(n)}$ is convex-smaller than $\gamma$, so the convex function $a|x| + b$ gives

$$\int_{|x| \ge N} |f|\,d\gamma^{(n)} \le \int_{|x| \ge N} (a|x| + b)\,d\gamma \le \varepsilon.$$

 Hence

$$|\int f\,d\gamma - \int f\,d\gamma^{(n)}| \le \varepsilon (\gamma(\mathbb R) + 2)$$

for all large $n$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.3, Lemma 2.9 and its proof. This page uses the cells $]-\infty, -n[$ and $[n, \infty[$, which together with the dyadic cells partition $\mathbb R$.
