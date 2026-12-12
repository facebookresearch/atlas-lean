# Frequency ordering by probability-raising ratios

Let $A$ and $B$ be measurable events under a probability measure. Write

$$
x=P(A),\qquad y=P(B),\qquad t=P(A\cap B).
$$

Assume that

$$
t<x,\qquad t<y,\qquad xy<t.
$$

The first two inequalities say that each event has positive mass outside the other and force both marginals to lie strictly between zero and one. The third inequality says that the events are positively dependent. Define the finite [probability-raising ratios](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditioning-on-an-event/raising-ratio.md)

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

**Dependence and reciprocity.** Two weaker facts need only $0<x<1$ and $0<y<1$, not the bounds $t<x$ and $t<y$, so they also cover an event contained in the other:

- $P(B\mid A)>P(B\mid A^c)$ if and only if $t>xy$: one event raises the probability of the other exactly when the two are positively dependent.
- $P(B\mid A)>P(B\mid A^c)$ if and only if $P(A\mid B)>P(A\mid B^c)$: probability raising is mutual.

For equal events with $0<x<1$ each raises the probability of the other, but the denominators of both ratios above vanish, so the comparison of ratios is not available there.

## Remarks

The source's claims beyond the statements above. Olde Loohuis et al. state dependence, reciprocity and the comparison of the two ratios as Propositions 1, 2 and 3. They then read frequency as a stand-in for time, so that the more frequent of two positively dependent events counts as the earlier one, as in a progression tree; this reading is an interpretation and not part of the theorem. On it they base a definition (Definition 3): an event that raises the probability of another and is the more frequent of the two is a prima facie cause of it. Such a cause need not be a genuine one: it can also be spurious (discussion after Definition 2).

## Sources

- L. Olde Loohuis, G. Caravagna, A. Graudenzi, D. Ramazzotti, G. Mauri, M. Antoniotti and B. Mishra, *Inferring tree causal models of cancer progression with probability raising*, PLoS ONE 9(10) (2014) e108358, Definitions 2–3, Propositions 1–3 and File S1, pp. 19–20, <https://doi.org/10.1371/journal.pone.0108358>, PMCID PMC4191986.
