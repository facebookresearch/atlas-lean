# Risk of a major outbreak from binomially many imported cases

**Setting.** A source region has accumulated $C \in \mathbb{N}$ infected individuals. Each of them, independently, ends up mixing into the population of a destination country with probability $\theta \in [0,1]$. The number of imported cases is therefore

$$X \sim \mathrm{Bin}(C, \theta).$$

Each imported case starts a Galton–Watson branching process, independently of the other cases and of the number $X$ of imported cases, whose offspring law is negative binomial with mean $R_{\mathrm{loc}} > 0$ (the local reproduction number) and dispersion $k > 0$, with probability generating function

$$g(s) = \Big(1 + \frac{R_{\mathrm{loc}}}{k}(1 - s)\Big)^{-k}, \qquad s \in [0,1].$$

Let $z \in [0,1]$ be the extinction probability of one such branch, i.e. the least root of $z = g(z)$ in $[0,1]$; $z < 1$ exactly when $R_{\mathrm{loc}} > 1$.

The statement below uses only the extinction events of the branches. It holds for every random variable $X$ with law $\mathrm{Bin}(C, \theta)$ and all events $E_0, E_1, \dots$ of probability $z$ on the same probability space, if $X$ and these events are jointly independent. Here $E_j$ stands for the extinction of branch $j$, and a major outbreak is the event that $E_j$ fails for some $j < X$.

**Statement.** A major outbreak means that at least one of the $X$ branches does not die out. For each $i$ with $\Pr(X = i) > 0$, conditional on $X = i$, all $i$ branches die out with probability $z^i$ and a major outbreak has probability $1 - z^i$. The unconditional risk is

$$\mathrm{Risk}(C, \theta, R_{\mathrm{loc}}) = \mathbb{E}\big[1 - z^{X}\big] = 1 - \big(1 - \theta(1 - z)\big)^{C}.$$

Consequences:

- $\mathrm{Risk} = 0$ whenever $R_{\mathrm{loc}} \le 1$ (then $z = 1$), and also when $\theta = 0$ or $C = 0$.
- For $R_{\mathrm{loc}} > 1$ the risk is strictly increasing in $C$ when $\theta > 0$, strictly increasing in $\theta$ when $C \ge 1$, and tends to $1$ as $C \to \infty$ with $\theta > 0$ fixed.
- For fixed $C$, the risk depends on $\theta$, $R_{\mathrm{loc}}$ and $k$ only through the per-case escape probability $\theta(1 - z)$.
- If $C \to \infty$ and $\theta(1 - z) \to 0$ with $C\theta(1 - z) \to L \ge 0$, the risk tends to $1 - e^{-L}$, its difference from $1 - e^{-C\theta(1 - z)}$ tends to $0$, and replacing $(C, \theta)$ by $(2C, \theta/2)$ changes the risk by an amount tending to $0$.
- $z$ is nonincreasing in $R_{\mathrm{loc}}$ and nondecreasing as $k > 0$ decreases, and the risk is nondecreasing in $R_{\mathrm{loc}}$ and in $k$.

## Expansion

Statement prerequisites:

- [Negative-binomial offspring distribution](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/nb-offspring.md)
- [Negative-binomial extinction probability is the least fixed point](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/is-least-extinction-prob-nb-offspring.md)
- [Superspreading raises the extinction probability](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/extinction-prob-nb-offspring-antitone.md)

The closed form for the risk is one minus the probability generating function of the binomial law evaluated at $z$. Indeed, the probability of no major outbreak is $\mathbb{E}[z^X] = \sum_{i=0}^{C} \binom{C}{i} \theta^i (1-\theta)^{C-i} z^i = (1 - \theta + \theta z)^C$. Independence of branches gives $\Pr(\text{all } i \text{ branches go extinct}) = z^i$. Monotonicity in $C$ and $\theta$ is immediate because $0 \le 1 - \theta(1 - z) \le 1$. The limit for small escape probabilities uses $\log(1 - x) \sim -x$ as $x \to 0$. Lowering $R_{\mathrm{loc}}$, which can only raise $z$, and lowering $\theta$ are two separate levers acting on the same escape probability $\theta(1 - z)$.

## Remarks

The source's claims beyond the statement above. In the study of Boldog et al. (2020), $\theta$ is the *connectivity* of the destination country: the baseline probability of travelling to that destination, multiplied by the fractions not stopped by travel reduction, exit screening and entry screening (Section 2.3). The offspring dispersion is taken as $k = 0.64$ (Section 2.4). The study then maps the risk over $(\theta, R_{\mathrm{loc}})$ and finds that poorly connected countries with high $R_{\mathrm{loc}}$ gain most from reducing importations, well-connected countries with low $R_{\mathrm{loc}}$ gain most from reducing $R_{\mathrm{loc}}$, and countries in between gain most from doing both (Sections 3.3 and 4). This comparison describes that study; it is not a general consequence of the formula.

## Sources

- P. Boldog, T. Tekeli, Z. Vizi, A. Dénes, F. A. Bartha, G. Röst, "Risk assessment of novel coronavirus COVID-19 outbreaks outside China", Journal of Clinical Medicine (2020), Sections 2.3–2.5 (connectivity, binomial importation, Galton–Watson risk $\mathrm{Risk}_x = E[1 - z^X]$), 3.3 and 4 (comparison of countries), <https://doi.org/10.3390/jcm9020571> (PMC7073711).
