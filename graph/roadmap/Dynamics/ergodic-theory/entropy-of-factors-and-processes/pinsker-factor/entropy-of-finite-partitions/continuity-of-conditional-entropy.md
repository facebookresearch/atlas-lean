# Continuity of the conditional entropy of partitions

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\alpha$ a finite measurable partition of $X$. For every $\eta > 0$ there is $\epsilon > 0$ with the following property: if $\beta$ is a finite measurable partition of $X$ such that for every $A \in \alpha$ there is $B \in \beta$ with $\mu(A \,\Delta\, B) \le \epsilon$, then the [conditional entropy](conditional-entropy-of-partitions.md) of $\alpha$ given $\beta$ satisfies

$$H_\mu(\alpha \mid \beta) \le \eta.$$

Here $A \,\Delta\, B = (A \setminus B) \cup (B \setminus A)$ is the symmetric difference.

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)

## Proof depends on

- [Conditioning on a finer partition does not increase entropy](conditioning-on-a-finer-partition.md)
- [The function $x \mapsto x \log x$ is strictly decreasing on the interval from $0$ to $1/e$](mul-log-strict-anti-on.md)
- [The function $x \mapsto x \log x$ is strictly increasing on the half-line from $1/e$](mul-log-strict-mono-on.md)
- [The function $t \mapsto -t \log t$ is continuous](continuity-of-neg-mul-log.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=123), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (7), "Continuité de l’entropie des partitions", p. 123, with its proof on pp. 125–126.
