# BOA process dominates the occupancy process

This page compares two occupancy records of the Wright-Fisher seed-bank (WFSB) metapopulation on a line of patches: which patches actually hold viable real seeds, and the best occupancy that local extinction events would allow, when both records are driven by the same extinction events.

**Model ($k$-parent WFSB metapopulation, parameters $(M,H,g,c,p)$).** Patches $i\in\mathbb{Z}$ lie on a line, each with $M$ seed-bank compartments holding one seed, either a ghost (type $0$) or real (type $1$), together with its age. Each generation:

1. In every patch exactly $\lfloor gM\rfloor$ uniformly chosen seeds germinate; real seeds produce real plants only if they are at most $H$ generations old (maximal dormancy $H$), otherwise ghost plants.
2. Each patch independently suffers an extinction event with probability $p$, turning all its juvenile plants into ghosts.
3. Each emptied compartment receives a new seed: $k\ge2$ potential parents are sampled with replacement, each from the same patch with probability $1-2c$ and from each neighbouring patch with probability $c$ ($c\in(0,1/2)$); the seed is real if at least one sampled parent is real (strong selection against ghosts), and ghost otherwise.
4. Remaining seeds stay dormant and age by one.

A real seed is *viable* when it is at most $H$ generations old.

**Occupancy and BOA processes.** The associated *occupancy process* $(O^n,h^n)_{n\in\mathbb{N}}$ records, for each patch $i$ and generation $n$, whether it holds a viable real seed ($O^n_i=1$, otherwise $O^n_i=0$) and the age $h^n_i$ of its youngest one. The *best occupancy achievable* (BOA) process $(O^{\infty,n},h^{\infty,n})_{n\in\mathbb{N}}$ with parameters $(H,p)$ is the stochastic patch occupancy model in which a non-extinct patch holding a seed of age at most $H$ recolonizes itself and both neighbours with fresh seeds, while other patches just age. The BOA process associated to a WFSB process starts from the occupancy state of its initial condition and uses the same extinction events in each patch and generation. The occupancy process is *dominated* by the BOA process, patch by patch, at generation $n$ when $O^n_i\le O^{\infty,n}_i$ for every patch $i$: every patch holding viable real seeds is occupied in the BOA process.

**Proposition.** Driven by the same extinction events, the $k$-parent occupancy process is dominated by the BOA process at all times, patch by patch.

## Expansion

The BOA process is the best case for the real type: given the extinction pattern, a patch can hold viable real seeds only if a chain of non-extinct patches within dormancy windows connects it to an initially occupied patch, which is exactly an oriented percolation cluster in space-time with "memory" $H$. Coupling the metapopulation to the BOA process on the same extinction variables gives the domination.

## Sources

- Apolline Louvet, "Extinction threshold and large population limit of a plant metapopulation model with recurrent extinction events and a seed bank component", Theoretical Population Biology 145 (2022), 22–37, <https://doi.org/10.1016/j.tpb.2022.02.003>; numbering as in arXiv:2107.13359: Section 1.2.1 (BOA process and $k$-parent occupancy process), coupling property.
