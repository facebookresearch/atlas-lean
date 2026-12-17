# Kac’s formula for the mean first return

Let $T:X\to X$ preserve the probability measure $\mu$, and let $A\subseteq X$ be measurable with $\mu(A)>0$. Let $r(x)$ be the first strictly positive time at which $T^n x$ belongs to $A$, with $r(x)=+\infty$ if there is no such time. For the normalized restriction $\mu_A=\mu|_A/\mu(A)$, the restriction of $r$ to $A$ is integrable, and

$$
\int_A r\,d\mu_A=\frac{\mu(\{x\in X:r(x)<\infty\})}{\mu(A)}.
$$

In particular, the mean is $1/\mu(A)$ if almost every point of $X$ enters $A$ at a positive time.

## Depends on

None.

## Proof depends on

- [Poincaré recurrence theorem](../ae-frequently-mem-of-mem.md)

## Sources

- Frédéric Paulin, Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables, Université Paris-Saclay master’s course, preliminary 2026–27 version, §1.2, Theorem 1.2, pp. 33–34; https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf
