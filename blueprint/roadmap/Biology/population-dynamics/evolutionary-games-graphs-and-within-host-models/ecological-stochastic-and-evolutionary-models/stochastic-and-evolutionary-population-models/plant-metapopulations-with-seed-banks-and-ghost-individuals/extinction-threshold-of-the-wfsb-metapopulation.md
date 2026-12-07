# Extinction threshold of the WFSB metapopulation

This page asks how often local extinctions may strike before the real (non-ghost) plants of the Wright-Fisher seed-bank (WFSB) metapopulation on a line of patches must die out, and how the answer depends on how long seeds stay viable in the seed bank.

**Model ($k$-parent WFSB metapopulation, parameters $(M,H,g,c,p)$).** Patches $i\in\mathbb{Z}$ lie on a line, each with $M$ seed-bank compartments holding one seed, either a ghost (type $0$) or real (type $1$), together with its age. Each generation:

1. In every patch exactly $\lfloor gM\rfloor$ uniformly chosen seeds germinate; real seeds produce real plants only if they are at most $H$ generations old (maximal dormancy $H$), otherwise ghost plants.
2. Each patch independently suffers an extinction event with probability $p$, turning all its juvenile plants into ghosts.
3. Each emptied compartment receives a new seed: $k\ge2$ potential parents are sampled with replacement, each from the same patch with probability $1-2c$ and from each neighbouring patch with probability $c$ ($c\in(0,1/2)$); the seed is real if at least one sampled parent is real (strong selection against ghosts), and ghost otherwise.
4. Remaining seeds stay dormant and age by one.

A real seed is *viable* when it is at most $H$ generations old. Here $M$ is the number of seeds per patch, $g$ the germination probability, $c$ the potential colonization probability and $p$ the patch extinction probability.

**BOA process.** The *best occupancy achievable* (BOA) process with parameters $(H,p)$ is the stochastic patch occupancy model in which a non-extinct patch holding a seed of age at most $H$ recolonizes itself and both neighbours with fresh seeds, while other patches just age; each patch goes extinct independently with probability $p$ in each generation. Its *critical parameter* is its survival threshold in $p$: the value that separates the extinction probabilities for which the BOA process started from finitely many occupied patches survives with positive probability (below it) from those for which it dies out (above it).

**Theorem.** For every $H\in\mathbb{N}$ there is $p_{\mathrm{crit}}(H)\in(0,1)$ such that for all $M$, $k\ge2$, $g\in(0,1)$, $c\in(0,1/2)$ and all initial conditions with finitely many real seeds, if $p>p_{\mathrm{crit}}(H)$ then the probability that no patch holds a viable real seed at generation $n$ tends to $1$ as $n\to\infty$: the real population goes extinct. $p_{\mathrm{crit}}(H)$ is the critical parameter of the BOA process (an oriented-percolation-type survival threshold), and it increases with $H$, so a longer-lived seed bank tolerates more frequent extinctions.

## Expansion

The BOA process is the best case for the real type: given the extinction pattern, a patch can hold viable real seeds only if a chain of non-extinct patches within dormancy windows connects it to an initially occupied patch, which is exactly an oriented percolation cluster in space-time with "memory" $H$. Coupling the metapopulation to the BOA process on the same extinction variables gives the domination, so extinction of the BOA process (for $p$ above its critical value) forces extinction of real plants for any patch size and selection strength.

## Sources

- Apolline Louvet, "Extinction threshold and large population limit of a plant metapopulation model with recurrent extinction events and a seed bank component", Theoretical Population Biology 145 (2022), 22–37, <https://doi.org/10.1016/j.tpb.2022.02.003>; numbering as in arXiv:2107.13359: Section 1.2, extinction-threshold theorem and the biological interpretation that follows it.
