# Frequency ordering by probability-raising ratios

Let $A$ and $B$ be measurable events under a probability measure. Write

$$
x=P(A),\qquad y=P(B),\qquad t=P(A\cap B).
$$

Assume that

$$
t<x,\qquad t<y,\qquad xy<t.
$$

The first two inequalities say that each event has positive mass outside the other and force both marginals to lie strictly between zero and one. The third inequality says that the events are positively dependent. Define the finite [probability-raising ratios](../../../../../Probability/foundations/conditioning-on-an-event/raising-ratio.md)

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

- “Whenever the PR holds between two events $i$ and $j$, then the events are statistically dependent in a positive sense.” (Proposition 1.)
- “That is, if $i$ raises the probability of observing $j$, then $j$ raises the probability of observing $i$ too.” (Proposition 2.)
- Proposition 3 states: “given that the PR holds between two events, $i$ raises the probability of $j$ more than $j$ raises the probability of $i$, if and only if $i$ is observed more frequently than $j$.” The source then says: “if we measure the timing of an event by the rate of its occurrence … this notion of PR subsumes the same notion of temporal priority induced by a tree.” This frequency-as-time interpretation is not part of the theorem above.
- “We state that $i$ is a prima facie cause of $j$ if $i$ is a probability raiser of $j$, and it occurs more frequently.” (Definition 3.) “In fact a prima facie cause is either genuine or spurious.” (After Definition 2.)

## Sources

- L. Olde Loohuis, G. Caravagna, A. Graudenzi, D. Ramazzotti, G. Mauri, M. Antoniotti and B. Mishra, *Inferring tree causal models of cancer progression with probability raising*, PLoS ONE 9(10) (2014) e108358, Definitions 2–3, Propositions 1–3 and File S1, pp. 19–20, <https://doi.org/10.1371/journal.pone.0108358>, PMCID PMC4191986.
