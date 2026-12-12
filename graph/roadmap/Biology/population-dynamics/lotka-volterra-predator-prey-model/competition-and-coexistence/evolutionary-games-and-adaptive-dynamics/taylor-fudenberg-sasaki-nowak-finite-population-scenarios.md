# Taylor-Fudenberg-Sasaki-Nowak classification of selection scenarios in finite populations

In the frequency-dependent Moran process, selection can favour invasion or replacement, and a strategy can be evolutionarily stable for finite population size, under conditions that differ from the replicator dynamics.

Let a population of size $N \ge 3$ play a $2 \times 2$ game with nonnegative payoffs $a = u(A,A)$, $b = u(A,B)$, $c = u(B,A)$, $d = u(B,B)$; with $i$ players of type $A$, fitnesses are $f_i = 1 - w + w\frac{a(i-1) + b(N-i)}{N-1}$ and $g_i = 1 - w + w\frac{ci + d(N-i-1)}{N-1}$, which are positive for $w \in [0, 1)$, and the Moran process selects reproducers proportionally to fitness. Let $\rho_A(w)$ be the fixation probability of a single $A$ mutant.

**Theorem (Taylor, Fudenberg, Sasaki and Nowak, 2004).** Since $\rho_A(0) = 1/N$ and $\rho_A'(0) > 0$ exactly when $\sum_{i=1}^{N-1}(N - i)(\pi_A(i) - \pi_B(i)) > 0$, selection favours $A$ replacing $B$ for all sufficiently small $w > 0$ ($\rho_A(w) > 1/N$) if

$$
a(N - 2) + b(2N - 1) > c(N + 1) + d(2N - 4),
$$

and disfavours it if the reverse strict inequality holds (the case of equality requires higher-order analysis). Selection opposes $A$ invading $B$ (a single $A$ has lower fitness than residents) iff $b(N - 1) < c + d(N - 2)$. $B$ is an evolutionarily stable strategy for population size $N$ when it resists both invasion and replacement by $A$. Combining the criteria for both strategies yields eight selection scenarios, which can differ from the infinite-population replicator classification.

## Depends on

None.

## Proof depends on

- [Fixation probabilities of the Moran process](../../../../../Biology/population-genetics/moran-model/fixation-prob-from-eq-moran-fixation.md)
- [One-third rule under weak selection](../../../../../Biology/population-genetics/moran-model/one-third-rule-under-weak-selection.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The frequency-dependent Moran process for 2 × 2 games and its fixation probabilities.
2. First-order expansion in w of the fixation probability and the weighted sum of payoff differences.
3. Evolutionary stability for finite N and the eight selection scenarios.

## Sources

- [C. Taylor, D. Fudenberg, A. Sasaki and M. A. Nowak, *Evolutionary game dynamics in finite populations*, Bull. Math. Biol. 66 (2004), 1621-1644](https://doi.org/10.1016/j.bulm.2004.03.004)
