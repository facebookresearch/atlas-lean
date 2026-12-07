# SPOM limit of the WFSB occupancy process

This page asks when the individual-based Wright-Fisher seed-bank (WFSB) metapopulation, seen only through which patches hold viable real seeds, behaves like a stochastic patch occupancy model (SPOM), as the number of seeds per patch and the number of potential parents both grow.

**Model ($k$-parent WFSB metapopulation, parameters $(M,H,g,c,p)$).** Patches $i\in\mathbb{Z}$ lie on a line, each with $M$ seed-bank compartments holding one seed, either a ghost (type $0$) or real (type $1$), together with its age. The state is $(\xi,h)$, where $\xi_{i,j}\in\{0,1\}$ is the type and $h_{i,j}$ the age of the seed in compartment $j\in\{1,\dots,M\}$ of patch $i$. Each generation:

1. In every patch exactly $\lfloor gM\rfloor$ uniformly chosen seeds germinate; real seeds produce real plants only if they are at most $H$ generations old (maximal dormancy $H$), otherwise ghost plants.
2. Each patch independently suffers an extinction event with probability $p$, turning all its juvenile plants into ghosts.
3. Each emptied compartment receives a new seed: $k\ge2$ potential parents are sampled with replacement, each from the same patch with probability $1-2c$ and from each neighbouring patch with probability $c$ ($c\in(0,1/2)$); the seed is real if at least one sampled parent is real (strong selection against ghosts), and ghost otherwise.
4. Remaining seeds stay dormant and age by one.

A real seed is *viable* when it is at most $H$ generations old.

**Occupancy and BOA processes.** The associated *occupancy process* $(O^n,h^n)_{n\in\mathbb{N}}$ records, for each patch $i$ and generation $n$, whether it holds a viable real seed ($O^n_i=1$, otherwise $O^n_i=0$) and the age $h^n_i$ of its youngest one. The *best occupancy achievable* (BOA) process $(O^{\infty,n},h^{\infty,n})_{n\in\mathbb{N}}$ with parameters $(H,p)$ is the stochastic patch occupancy model in which a non-extinct patch holding a seed of age at most $H$ recolonizes itself and both neighbours with fresh seeds, while other patches just age; it is driven by the same extinction events as the WFSB process. The two processes *agree* on patch $i$ at generation $n$ when $O^n_i=O^{\infty,n}_i$ and $h^n_i=h^{\infty,n}_i$.

**Initial conditions.** A BOA initial state $(O^\infty,h^\infty)$ gives, for each patch $i$, whether it is occupied ($O^\infty_i=1$) and the age $h^\infty_i$ of its youngest real seed, with $h^\infty_i=0$ when $O^\infty_i=0$; each occupied patch $i$ also gets a proportion $g_i\in(0,1]$. For $M\ge2$, a WFSB initial state $(\xi^{(M)},h^{(M)})$ satisfies, for all $i$ and $j$:

- (A) if $O^\infty_i=0$ then $\xi^{(M)}_{i,j}=0$: unoccupied patches hold no real seed;
- (B) if $O^\infty_i=1$ and $h^{(M)}_{i,j}<h^\infty_i$ then $\xi^{(M)}_{i,j}=0$: in occupied patch $i$ no real seed is younger than $h^\infty_i$;
- (C) if $O^\infty_i=1$ then $M^{-1}\sum_{j=1}^{M}\xi^{(M)}_{i,j}\,\mathbf{1}\{h^{(M)}_{i,j}=h^\infty_i\}=M^{-1}\lfloor g_iM\rfloor$: a fraction exactly $\lfloor g_iM\rfloor/M$ of its compartments hold real seeds of age $h^\infty_i$.

The BOA process starts from $(O^\infty,h^\infty)$; $\alpha$ is a real exponent and $N$ a number of generations.

**Theorem.** Fix a BOA initial state with finitely many occupied patches, youngest-seed ages $h^\infty_i$, and proportions $g_i\in(0,1]$ for the occupied patches. For each $M$ start the WFSB process so that (A), (B) and (C) hold. If $k=\lceil M^\alpha\rceil$ with $\alpha>1$, then for every finite horizon $N$ the probability that the occupancy process and the BOA process agree on all patches up to generation $N$ tends to $1$ as $M\to\infty$.

## Expansion

When $k\gg M$, a single real plant among $M$ is sampled as a parent with overwhelming probability and the germination and sampling deviations from the BOA dynamics become negligible, so the individual-based model follows the BOA dynamics.

## Sources

- Apolline Louvet, "Extinction threshold and large population limit of a plant metapopulation model with recurrent extinction events and a seed bank component", Theoretical Population Biology 145 (2022), 22–37, <https://doi.org/10.1016/j.tpb.2022.02.003>; numbering as in arXiv:2107.13359: Section 1.2, convergence theorem of the $\lceil M^{\alpha}\rceil$-parent occupancy process to the BOA process.
