# Weak-selection speed of the biased voter model on stacked lattices

**Model.** Stratified epithelium is modeled by the lattice $\mathbb Z^2 \times \mathbb Z_w$: $w \ge 1$ stacked copies of $\mathbb Z^2$, the vertical coordinate taken modulo $w$. Each site has $4$ neighbours if $w = 1$, $5$ if $w = 2$ and $6$ if $w > 2$. Every site carries a normal (type-0) or premalignant mutant (type-1) cell. Type-1 cells divide at rate $1 + \beta$ and type-0 cells at rate $1$ ($\beta > 0$ is the selective advantage); at a division one daughter stays and the other replaces a uniformly chosen neighbour. Let $\xi^0_t$ be the set of mutant sites at time $t$, started from a single mutant at the origin; the process is any process of sets of sites with these rates, given by the martingale problem of its generator.

An *asymptotic shape* for $w$ and $\beta$ is a convex set $X \subseteq \mathbb R^2$, invariant under the symmetries of $\mathbb Z^2$ that fix the origin ($(a, b) \mapsto (-a, b)$, $(a, -b)$, $(-b, a)$), such that for every $\varepsilon \in (0, 1)$, almost surely on the event that $\xi^0_t \ne \emptyset$ for all $t \ge 0$, for all large $t$ every site whose horizontal coordinates lie in $(1 - \varepsilon)tX$ is a mutant site and the horizontal coordinates of every mutant site lie in $(1 + \varepsilon)tX$.

**Theorem.** Let $w \ge 1$, and for every $\beta > 0$ let $X(\beta)$ be an asymptotic shape for $w$ and $\beta$ whose projection on the first horizontal axis is $[-c_w(\beta), c_w(\beta)]$. Then, as $\beta \to 0^+$,

$$c_w(\beta) \sim \frac{p_w\sqrt{\pi w\,\beta}}{\sqrt{\log(1/\beta)}} = \frac{a_w}{\sqrt{h(\beta)}}, \qquad a_w = p_w\sqrt{\pi w}, \quad h(\beta) = \frac{1}{\beta}\log\frac1\beta,$$

where $p_w$ is $1$ for $w = 1$, $4/5$ for $w = 2$ and $2/3$ for $w > 2$, the probability that a dividing cell replaces a neighbour in its own layer. Thus clone expansion speed in a thicker epithelium grows like $\sqrt w$, with a logarithmic correction $\sqrt{\log(1/\beta)}$ to the $\sqrt\beta$ scaling.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- Starting from a single mutant at the origin, the mutant clone survives with probability $\beta/(1+\beta)$, and an asymptotic shape exists whose projection on the first horizontal axis is a closed interval $[-c, c]$ ([survival probability and shape theorem](../../survival-and-shape.md)).

The source also applies the speed to a two-step model of cancer initiation: "We use our main result to study cancer initiation under a two-step mutational model of cancer, which includes computing the distributions of the time of cancer initiation and the size of the premalignant clone giving rise to cancer." (Abstract.)

## Sources

- Jasmine Foo, Einar Bjarki Gunnarsson, Kevin Leder and Kathleen Storey, "Spread of premalignant mutant clones and cancer initiation in multilayered tissue", arXiv:2007.03366 (2020), Theorem 1 (with the shape theorem and the definitions of $c_w(\beta)$ and $p_w$), <https://doi.org/10.48550/arXiv.2007.03366>.
