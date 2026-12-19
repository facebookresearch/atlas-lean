# Removal of a holomorphic singularity under a logarithmic lower bound on the real part

**Lemma (Lebl, proof of Theorem 7.3.2).** Let $p\in\mathbb C$, let $r>0$, and let $\psi$ be holomorphic on $\{z\in\mathbb C:0<|z-p|<r\}$. If a real number $a$ satisfies

$$-a\log|z-p|\le\operatorname{Re}\psi(z)$$

for all $z\ne p$ sufficiently close to $p$, then $\psi$ extends holomorphically across $p$ and $a\le0$.

## Depends on

- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)
- [The exponential of a holomorphic function at an isolated singularity](exponential-at-an-isolated-singularity.md)

## Proof

Choose an integer $k\le a$. For $0<|z-p|<1$ sufficiently close to $p$, the lower bound gives $-k\log|z-p|\le\operatorname{Re}\psi(z)$, so

$$\left|(z-p)^{-k}e^{-\psi(z)}\right|\le1.$$

By the removable singularity theorem the product extends holomorphically across $p$. Multiplying the extension by $(z-p)^k$ shows that $e^{-\psi}$ has at most a pole at $p$. The exponential dichotomy rules out a pole and then implies that $-\psi$, and thus $\psi$, extends holomorphically across $p$.

The real part of the extension is bounded above near $p$, so the original inequality bounds $-a\log|z-p|$ from above there. Since $\log|z-p|$ tends to $-\infty$ as $z\to p$, this forces $a\le0$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §7.3.1, final paragraph of the proof of Theorem 7.3.2, p. 185](https://www.jirka.org/ca/ca.pdf#page=185), from the choice of the integer $k$ through the sign of the logarithmic coefficient.
