# Strong consistency for minimum volume estimation

For a probability law $P$, reference measure $\mu$ and mass $0<\alpha<1$ with finite optimal volume $\mu^*_\alpha$, define the error of a measurable set $G$ by

$$
\mathcal E(G)=(\mu(G)-\mu^*_\alpha)_++(\alpha-P(G))_+,
\qquad t_+=\max\{t,0\}.
$$

A rule producing $\widehat G_n$ from the first $n$ independent observations of law $P$ is strongly consistent for $P$ if $\mathcal E(\widehat G_n)\to0$ almost surely. Strong universal consistency requires this for every data law $P$.

## Depends on

- [Minimum volume at a prescribed mass](minimum-volume-set.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §3, Definition 8 and preceding display, p. 673.
