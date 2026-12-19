# Conditional sojourn-time symmetry of beneficial and deleterious fixations

Fix a real effective population size $N_e > 1/2$ and a real parameter $s$. In the semidominant Wright–Fisher diffusion model, in units of $2N_e$ generations, use [drift](../../../selection-duality-and-general-one-dimensional-di/dominance-drift.md) $N_e s\,x(1-x)$ and variance $x(1-x)$ on $[0,1]$, with starting frequency $p = 1/(2N_e)$ (one copy in the population interpretation). The coefficient $s$ corresponds to relative fitnesses $1$, $1+s/2$, $1+s$ when these are admissible. Let $t_{s}(x) = G_s(p, x)\,u_s(x)/u_s(p)$ be its [sojourn density conditioned on fixation](../../../selection-duality-and-general-one-dimensional-di/conditional-green.md), where $S_s(q) = \int_0^q e^{-2N_e s y}\,dy$, $u_s(q) = S_s(q)/S_s(1)$ is the fixation probability and

$$G_s(p, x) = \frac{2\,S_s(\min\{p, x\})\,\bigl(S_s(1) - S_s(\max\{p, x\})\bigr)}{S_s(1)\,x(1-x)\,e^{-2N_e s x}}$$

is the Green's function on $(0,1)$; set $t_s(0)=t_s(1)=0$ in the integrals. Then for every $x\in(0,1)$

$$t_{s}(x)=t_{-s}(x),$$

and the mean times to fixation $\int_0^1 t_s(x)\,dx$ and $\int_0^1 t_{-s}(x)\,dx$ are equal.

## Sources

- P. Johri, B. Charlesworth, E. K. Howell et al., "Revisiting the notion of deleterious sweeps", Genetics 219(3) (2021) iyab094, Abstract (equal times to fixation), Introduction (result of Maruyama and Kimura 1974) and Methods (the symmetry of the sojourn times, section "Reduction in diversity due to a single sweep"; simulations of semidominant mutations, $h = 0.5$), <https://doi.org/10.1093/genetics/iyab094>, PMCID PMC9101445.
- T. Maruyama, M. Kimura, "A note on the speed of gene frequency changes in reverse directions in a finite population", Evolution 28 (1974) 161–163, <https://doi.org/10.1111/j.1558-5646.1974.tb00736.x>.

The equality above is for the analytic Green-function densities and their integrals, for every real $s$ at semidominance; it does not assert equality in law of the conditioned trajectories.
