# Closed form of the footloose-entrepreneur real-wage ratio

In the [footloose-entrepreneur model](footloose-entrepreneur-model.md) with $\theta_{FE} < 1$, write $(\phi, x, \theta) = (\phi, x_{FE}, \theta_{FE})$ for its natural parameters. Put $F = (x + \phi^2)/(1 + x)$ and, for $s \in (0, 1)$,

$$A = s\phi + (1 - s)F, \quad B = (1 - s)\phi + sF, \quad C = s + (1 - s)\phi, \quad E = s\phi + (1 - s),$$

$$Q(s) = \ln\frac{A}{B} + \theta\ln\frac{C}{E}.$$

**Theorem.** $Q'(s) = N(s)/(ABCE)$ with $N = \theta(1 - \phi^2)AB - (F^2 - \phi^2)CE$, a polynomial of degree at most two in $s$.

## Depends on

- [Footloose-entrepreneur model](footloose-entrepreneur-model.md)
- [The natural state space of the core–periphery model](natural-state-space.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 3 (the footloose-entrepreneur model, its system (31) and the reduction (35) to (26), pp. 217–219) and Lemma 4 with its proof in Appendix 1, pp. 232–233: the explicit solution (57), with the source's collection $F$, and the derivative (58), whose "numerator ... is a second-order polynomial in $\lambda$". $Q$ is the logarithm of the explicit solution (57). Read in the published version.
