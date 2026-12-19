# Sequential Monte Carlo samplers

Fix an integer $p\ge 1$. On a common measurable space $E$ with a σ-finite reference measure $dx$, take nonnegative measurable densities $\gamma_s$ with $0<Z_s=\int_E\gamma_s(x)\,dx<\infty$ and targets $\pi_s=\gamma_s/Z_s$ for $1\le s\le p$. Use a proposal density $\eta_1$ at time one. For $2\le s\le p$ take forward and backward Markov kernels with densities $K_s(x,y)$ and $L_{s-1}(y,x)$ respectively. Each is jointly measurable and gives a probability density in its second argument for each first argument.

Write $x_{1:s}=(x_1,\ldots,x_s)$. The target density on the product space $E^s$ and the importance weights are

$$
P_s(x_{1:s})=\pi_s(x_s)\prod_{j=1}^{s-1} L_j(x_{j+1},x_j),\qquad
w_1(x)=\frac{\gamma_1(x)}{\eta_1(x)},\qquad
w_s(x,y)=\frac{\gamma_s(y)L_{s-1}(y,x)}{\gamma_{s-1}(x)K_s(x,y)}\quad(s\ge 2).
$$

The empty product is one. Here $w_s$ for $s\ge2$ is the incremental weight. For each ratio, require the numerator to vanish almost everywhere where the denominator vanishes. Evaluate the ratio only where the denominator is positive. As in the source, whose normalized weights are positive, take $w_1$ positive and finite $\eta_1$-almost surely, and $w_s$ positive and finite almost surely under the pair density $\pi_{s-1}(x)K_s(x,y)$ for $s\ge2$.

For the sampler with multinomial resampling at every iteration, fix an integer $N\ge1$. Draw $X_1^1,\ldots,X_1^N$ independently from $\eta_1$ and put $a_1^i=w_1(X_1^i)$. At each step set $W_s^i=a_s^i/\sum_{j=1}^N a_s^j$. To pass from time $s-1$ to $s$ for $2\le s\le p$:

- Given the weighted paths, draw $N$ independent indices $A_i$ with probabilities $W_{s-1}^j$ for index $j$. Give the copied paths equal weight.
- Given these copies, draw the new endpoints $X_s^i$ independently from $K_s(X_{s-1}^{A_i},\cdot)$. Set $X_{1:s}^i=(X_{1:s-1}^{A_i},X_s^i)$ and $a_s^i=w_s(X_{s-1}^{A_i},X_s^i)$.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)

## Proof depends on

None.

## Sources

- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §§1, 2.1–2.2, pp. 411–414, (4); §3.1, pp. 416–418, (10)–(12) and Algorithm 3.1.1; §3.4, pp. 422–423, the case with multinomial resampling at each iteration.
- N. Chopin, [*Central limit theorem for sequential Monte Carlo methods and its application to Bayesian inference*](https://arxiv.org/pdf/math/0508594v1), Ann. Statist. 32 (2004), no. 6, 2385–2411, published article read in its IMS electronic reprint arXiv:math/0508594v1 (reprint pagination), §2.1, pp. 4–5, independent draws in multinomial selection and correction by the target to proposal density ratio.
