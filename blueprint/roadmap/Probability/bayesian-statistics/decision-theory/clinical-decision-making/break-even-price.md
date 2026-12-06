# The break-even price of a finite signal

An observer may either commit to an action now or pay a fixed fee to see a signal and then choose an action. The break-even fee is the reduction in optimal loss before fees, not the chance that the signal is correct.

**Theorem.** Let $S,Y,D$ be finite nonempty sets of states, signals and actions. Let $w_{sy}\ge0$ sum to one over all pairs, and let $L:S\times D\to\mathbb R$ be a finite loss. Write $h_y(a)=\sum_s w_{sy}L(s,a)$. Both options have the same law, actions and losses. A buyer can use any policy $Y\to D$, including a constant policy; buying changes nothing else and adds a fixed $c\ge0$ once in the same loss units, regardless of the sign or action. Define the gross saving

$$
V=\min_{a\in D}\sum_y h_y(a)-\sum_y\min_{a\in D}h_y(a).
$$

Buying is optimal exactly when $c\le V$ and skipping exactly when $c\ge V$. At equality both acquisition choices are optimal, regardless of ties among terminal actions.

## Proof and exercise

A best policy after purchase picks a minimizer in each column; this attains the sum of the minima because the choices are unrestricted. The fee adds $c$ to that sum. Subtract it from the minimum loss of a fixed action and the gain from buying is $V-c$. A zero-mass column has identically zero cost and needs no division. Nonnegativity of $V$ follows by using the best fixed action in every column.

**Exercise.** In a joint table with positive column $(4,3)/20$ and negative column $(12,1)/20$ (states 0, 1), suppose the only nonzero losses are $L(0,A)=1$, $L(1,B)=2$. The informed policy pays for four false positives and one false negative, whereas always B pays for four false negatives. Thus $V=(8-6)/20=1/10$. Dropping the option to skip makes the paid risk strictly worse than committing whenever $c>1/10$.

Compare the [forced purchase of perfect information in a fair binary example](../../../../Economics/choice-and-utility/expected-value-of-perfect-information/costly-information-can-have-negative-value.md). It uses a different loss and a different break-even price, and is not the optional imperfect-signal rule above.

## Depends on

- [Expected value of imperfect information](../value-of-information-for-finite-decisions/evii.md)

## Proof depends on

- [Expected value of imperfect information](../value-of-information-for-finite-decisions/evii.md)
- [Value of information is nonnegative](../value-of-information-for-finite-decisions/evii-nonneg.md)

## Sources

- Poole and Mackworth, *Artificial Intelligence: Foundations of Computational Agents*, 2nd ed. (2017), [§9.4, Examples 9.22–9.24 and the price bound](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S4.html). The fixed additive price and two acquisition options give the equality case by comparing their values.
