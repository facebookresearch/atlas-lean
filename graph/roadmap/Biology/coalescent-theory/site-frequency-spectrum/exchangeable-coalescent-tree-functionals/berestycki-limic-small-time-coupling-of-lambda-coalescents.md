# Berestycki-Berestycki-Limic small-time coupling of Lambda-coalescents with continuous-state branching processes

A small-time coupling of a $\Lambda$-coalescent with the continuous-state branching process of mechanism $\psi$ gives a probabilistic proof that coming down from infinity is equivalent to Grey's condition, with the speed $v(t)$.

Let $\Lambda$ be a finite measure on $[0,1]$ with $\Lambda(\{0\}) = \Lambda(\{1\}) = 0$, let $\psi(q) = \int_0^1(e^{-qx} - 1 + qx)\,x^{-2}\Lambda(dx)$, and let $v(t) = \inf\{z \gt 0 : \int_z^\infty dq/\psi(q) \lt t\} \in (0,\infty]$ with $\inf\emptyset = \infty$; under Grey's condition $v(t)$ is finite and solves $\int_{v(t)}^\infty dq/\psi(q) = t$. Let $N^\Lambda(t)$ be the number of blocks at time $t$ of the standard $\Lambda$-coalescent.

**Theorem (Berestycki, Berestycki and Limic, 2014).** The $\Lambda$-coalescent comes down from infinity if and only if $\int_1^\infty dq/\psi(q) \lt \infty$. Moreover, if this condition holds, then for every $\varepsilon \in (0,1)$,

$$
\lim_{t \to 0} P\Bigl(\frac{1}{(1+\varepsilon)^2}\,v\Bigl(\frac{1+\varepsilon}{1-\varepsilon}\,t\Bigr) \le N^\Lambda(t) \le \frac{1}{(1-\varepsilon)^2}\,v\Bigl(\frac{1-\varepsilon}{1+\varepsilon}\,t\Bigr)\Bigr) = 1.
$$

In particular $N^\Lambda(t)/v(t) \to 1$ in probability whenever $v$ is regularly varying at $0$. The coupling realises, through the lookdown construction, the genealogy of the continuous-state branching process with mechanism $\psi$ and the $\Lambda$-coalescent from point processes that are close at small times.

## Depends on

- [Grey's condition](../../multiple-merger-coalescents/speed-of-coming-down-from-infinity/grey-condition.md)
- [The speed of coming down from infinity](../../multiple-merger-coalescents/speed-of-coming-down-from-infinity/speed.md)

## Proof depends on

- [Infinite lookdown, de Finetti limit and the Λ-Fleming–Viot process](../../coalescents/infinite-lookdown-de-finetti-limit-and-lambda-fl.md)
- [Lévy–Itô decomposition](../../../../Probability/infinite-divisibility-regular-variation/levy-ito-decomposition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The lookdown construction driven by a general point process with $\sum_{t_i \le t}p_i^2 \lt \infty$.
2. The lookdown representations of the $\Lambda$-Fleming-Viot process and of the ratio process of the $\psi$-branching process, and their time-change coupling.
3. Monotone comparison of the number of types, the equality in law of the type count with $N^\Lambda(t)$ at fixed times, and the resulting two-sided bounds.

## Sources

- [Berestycki, Berestycki and Limic, *A small-time coupling between Lambda-coalescents and branching processes*, The Annals of Applied Probability (2014)](https://doi.org/10.1214/12-aap911)
