# Continuous periodic majorants approximate the upper Darboux circle mean

**Lemma (Lebl, §7.4.1, proof of Theorem 7.4.3, p. 189).** Let $p\in\mathbb C$, let $r>0$, and write $S=\{z\in\mathbb C:|z-p|=r\}$. Let $v:S\to[-\infty,\infty)$ be upper semicontinuous, and let $A$ be the normalized upper Darboux integral of $\theta\mapsto v(p+re^{i\theta})$ on $[-\pi,\pi]$. For every real $T>A$, there is a continuous $g:S\to\mathbb R$ such that $g(z)\ge v(z)$ for all $z\in S$ and

$$\frac{1}{2\pi}\int_{-\pi}^{\pi}g(p+re^{i\theta})\,d\theta<T.$$

The angular function $\theta\mapsto g(p+re^{i\theta})$ is continuous and $2\pi$-periodic. If $A$ is finite, take $T=A+\varepsilon$ for any $\varepsilon>0$; if $A=-\infty$, every real threshold $T$ is allowed.

## Depends on

- [Upper Darboux integral for bounded-above interval data](upper-darboux-integral.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.4.1, p. 189, the discussion immediately before the proof of Theorem 7.4.3 and the choice of continuous boundary majorant at the start of that proof.
