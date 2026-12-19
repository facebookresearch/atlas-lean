# Equal sojourn times of semidominant beneficial and deleterious fixations

Consider the
diffusion approximation of a diploid, randomly mating Wright–Fisher population of effective size
$N_e > 1/2$, and a new autosomal semidominant mutation whose genotypes with zero, one and two
copies have relative fitnesses $1$, $1 + s/2$, $1 + s$. In units of $2N_e$ generations its
frequency follows the diffusion on $[0, 1]$ with drift $N_e s\,x(1-x)$ and variance $x(1-x)$,
started from a single copy, at $p = 1/(2N_e)$. Let $t_s(x) = G_s(p, x)\,u_s(x)/u_s(p)$ be its
sojourn density conditioned on fixation, where $S_s(q) = \int_0^q e^{-2N_e s y}\,dy$,
$u_s(q) = S_s(q)/S_s(1)$ is the fixation probability and

$$G_s(p, x) =
  \frac{2\,S_s(\min\{p, x\})\,\bigl(S_s(1) - S_s(\max\{p, x\})\bigr)}
    {S_s(1)\,x(1-x)\,e^{-2N_e s x}}$$

is the Green's function. Then $t_s(x) = t_{-s}(x)$ for every $x \in (0, 1)$, and the mean times
to fixation $\int_0^1 t_s(x)\,dx$ and $\int_0^1 t_{-s}(x)\,dx$ are equal.

## Sources

- P. Johri, B. Charlesworth, E. K. Howell, M. Lynch and J. D. Jensen, "Revisiting the notion of deleterious sweeps", Genetics 219(3) (2021) iyab094, read in the version on PubMed Central (PMC9101445): the symmetry of the sojourn times (Methods, section "Reduction in diversity due to a single sweep"), citing T. Maruyama and M. Kimura, Evolution 28 (1974) 161–163, and the equality of the times to fixation (Abstract).
