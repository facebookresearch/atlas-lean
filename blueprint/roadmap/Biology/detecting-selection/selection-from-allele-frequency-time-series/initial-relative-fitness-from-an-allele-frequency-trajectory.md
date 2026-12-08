# Initial relative fitness from an allele-frequency trajectory

**Definition.** Lang et al. define the initial relative fitness of a mutation from its frequency trajectory: they "estimated $s_{\mathrm{up}}$: the fitness of clones containing a given mutation relative to the mean fitness of the population when we first detected the mutation. For each mutation, we identified $t_1$ and $t_2$, the first consecutive time points such that the frequency of the mutation at $t_1$ was greater than zero and the frequency at $t_2$ was greater than 0.1. We then calculated"

$$s_{\mathrm{up}} = \frac{1}{t_2 - t_1}\left(\ln\frac{f(t_2)}{1-f(t_2)} - \ln\frac{f(t_1)}{1-f(t_1)}\right),$$

"where $f(t)$ is the frequency of the mutation at time $t$" (Methods, "Analysis of trajectories"). The page assumes $f(t_1)<1$ and $f(t_2)<1$.

**Interpretation.** In the source's words, "This quantity estimates the combined effects of the focal mutation and the background it occurred on. For instance, a mutation conferring a 3% fitness advantage on a neutral background will have the same value of $s_{\mathrm{up}}$ as a neutral mutation occurring on a background that is 3% fitter than the population average." (Methods, "Analysis of trajectories"). The main text calls $s_{\mathrm{up}}$ the "initial relative fitness" and says: "It measures the combined fitness effect of a mutation together with the genetic background in which it arose, relative to the average of all other genetic backgrounds currently in the population." (Fig. 2c paragraph).

## Sources

- G. I. Lang, D. P. Rice, M. J. Hickman, E. Sodergren, G. M. Weinstock, D. Botstein, M. M. Desai, "Pervasive genetic hitchhiking and clonal interference in forty evolving yeast populations", *Nature* 500 (2013), 571–574, <https://doi.org/10.1038/nature12344>: Methods ("Analysis of trajectories") and main text (Fig. 2c paragraph). Quotations are those of the published version.
