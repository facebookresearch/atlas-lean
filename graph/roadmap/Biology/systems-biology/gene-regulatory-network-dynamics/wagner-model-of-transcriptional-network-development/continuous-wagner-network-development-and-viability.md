# Continuous Wagner network development and viability

**Model.** A network of $N$ transcription factors is an $N\times N$ real matrix $W = (w_{ij})$ (no entry bound $w_{ij} \in [-1, 1]$ is needed for the proposition below), where $w_{ij}$ is the effect of the product of gene $j$ on the production of gene $i$ (positive for activation, negative for repression). An individual has initial expression vector $S(0)\in[-1,1]^N$ and develops by

$$s_i(t+1) = f\Big(\sum_{j=1}^{N} w_{ij}\,s_j(t)\Big),\qquad f(x) = \frac{2}{1+e^{-a x}} - 1 = \tanh\!\Big(\frac{a x}{2}\Big),$$

with gain $a > 0$.

**Viability.** With the normalized squared distance $D(X,Y) = \sum_{i=1}^{N}(X_i-Y_i)^2/(4N) \in [0,1]$ on $[-1,1]^N$, let

$$\varphi(S_t) = \frac{1}{\tau}\sum_{u=t-\tau}^{t} D\big(S(u),\bar S_t\big),$$

where $\bar S_t$ is the mean of the last $\tau$ expression vectors. The individual is viable if $\varphi(S_t) < \sigma$ for some $t \le L_{\max}$. The defaults are $\tau = 10$, $\sigma = 10^{-4}$, $L_{\max} = 100$.

**Proposition.** $f$ is odd, strictly increasing and maps $\mathbb R$ onto $(-1,1)$ with $|f'(x)| \le a/2$. Consequently, if $\tfrac a2\|W\|_2 < 1$, the developmental map $S \mapsto f(WS)$ is a contraction of $[-1,1]^N$ in the Euclidean norm, so every developmental trajectory converges to the unique fixed point $S^{*} = 0$, and, for each fixed positive window length and positive tolerance, the individual passes the variation test for every sufficiently large horizon; nontrivial stable expression patterns require $\tfrac a2\|W\|_2 \ge 1$.

## Remarks

Background from the source that the linked statement does not cover:

- Large $a$ recovers Wagner's discrete model with $f(x) = \operatorname{sgn}(x)$, while moderate $a$ (for example $a = 1.5$) gives graded expression levels.
- A viable individual's final state is an (approximate) fixed point $S^{*} = f(WS^{*})$, and the number of steps taken is the developmental path length.
- Diploid mating: the offspring of networks $W$ and $W'$ has network $(W + W')/2$, the elementwise average.

## Sources

- M. O. Carneiro, C. H. Taubes and D. L. Hartl, "Model transcriptional networks with continuously varying expression levels", BMC Evolutionary Biology 11 (2011), 363, Background and Methods, Eqs. (1)–(3), and Results and Discussion, <https://doi.org/10.1186/1471-2148-11-363>, PMCID PMC3270072.
