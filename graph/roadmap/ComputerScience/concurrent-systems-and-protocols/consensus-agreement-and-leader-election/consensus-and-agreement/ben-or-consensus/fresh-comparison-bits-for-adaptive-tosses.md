# Fresh comparison bits for adaptively scheduled tosses

Consider a procedure in discrete steps with fixed initial data. At each step, as a deterministic function of the history so far, it either makes no toss or selects a previously unused index $i$ from a countable set $I$ and a bit $b$. Its next state depends only on the history, this choice and the toss result, if any.

Let $(C_i)_{i\in I}$ be independent fair bits. At a selected index return $b$ if $C_i=1$ and $1-b$ otherwise. Then the history has the same law as when each requested toss uses a fresh independent fair coin. In particular the event that all $C_i$ on a fixed finite set $J\subseteq I$ equal one has probability $2^{-|J|}$ and ensures agreement with the selected bit at every request in $J$, whether or not all its indices are used.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- A countable product of fair two-point measures supplies the independent coordinates. Probabilities of finite coordinate specifications multiply.
- Events prescribing a finite initial history determine the law on the sigma-field they generate.

## Expansion

Check the information available before each toss in the source. Describe each feasible finite history by the coordinate values it fixes, without conditioning on the final set of requested indices.

## Sources

- M. K. Aguilera and S. Toueg, *The correctness proof of Ben-Or’s randomized consensus algorithm*, Distributed Computing 25 (2012), for the protocol setting.
