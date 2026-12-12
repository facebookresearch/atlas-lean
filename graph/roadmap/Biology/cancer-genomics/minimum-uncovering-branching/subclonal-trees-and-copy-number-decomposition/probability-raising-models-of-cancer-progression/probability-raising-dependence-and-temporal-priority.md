# Frequency ordering by probability-raising ratios

Let $A$ and $B$ be measurable events under a probability measure. Write

$$
x=P(A),\qquad y=P(B),\qquad t=P(A\cap B).
$$

Assume that

$$
t<x,\qquad t<y,\qquad xy<t.
$$

The first two inequalities say that each event has positive mass outside the other; together with positive dependence $xy<t$, they force both marginals to lie strictly between zero and one. Define the finite probability-raising ratios

$$
R_{A\to B}=\frac{P(B\mid A)}{P(B\mid A^c)},
\qquad
R_{B\to A}=\frac{P(A\mid B)}{P(A\mid B^c)}.
$$

Then

$$
R_{B\to A}<R_{A\to B}
\quad\Longleftrightarrow\quad
y<x.
$$

Thus, on this nondegenerate positively dependent domain, the direction with the larger probability-raising ratio is exactly the direction from the more frequent event to the less frequent one. This theorem orders marginal frequencies; it does not assert occurrence times or a causal relation.

## Remarks

The source's claims beyond the statement above.

- The [probability-raising ratio](../../../../../Probability/foundations/conditioning-on-an-event/raising-ratio.md) is the quotient used in the displayed comparison. The strict outside-mass assumptions exclude totalized division by zero.
- Proposition 1 says that probability raising is equivalent to positive dependence. For a conditioning event whose probability is strictly between zero and one, the equivalence holds without an interior-support assumption on the other event.
- Proposition 2 says probability raising is mutual. When both measurable events have probabilities strictly between zero and one, probability raising is symmetric, including containment cases.
- Proposition 3 states that, given probability raising, one event “raises the probability of [the other] more … if and only if [it] is observed more frequently.” The source then says: “if we measure the timing of an event by the rate of its occurrence … this notion of PR subsumes the same notion of temporal priority induced by a tree.” This frequency-as-time interpretation is not part of the theorem above.
- The source defines a prima facie cause by combining probability raising with greater frequency and notes that probability raising alone does not exclude spurious causes or common ancestors.

## Sources

- L. Olde Loohuis, G. Caravagna, A. Graudenzi, D. Ramazzotti, G. Mauri, M. Antoniotti and B. Mishra, *Inferring tree causal models of cancer progression with probability raising*, PLoS ONE 9(10) (2014) e108358, Definitions 2–3, Propositions 1–3 and File S1, pp. 19–20, <https://doi.org/10.1371/journal.pone.0108358>, PMCID PMC4191986.
