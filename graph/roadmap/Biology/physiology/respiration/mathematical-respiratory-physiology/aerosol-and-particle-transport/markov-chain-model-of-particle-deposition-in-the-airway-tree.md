# Markov chain model of particle deposition in the airway tree

Let the conducting airways form a finite rooted binary tree whose root segment is the trachea and in which each
non-terminal segment has two daughter segments. For each segment $k$ let $p_{s,k}, p_{i,k}, p_{d,k} \in [0, 1]$ be the
probabilities that a particle passing through the segment is captured by gravitational sedimentation, by inertial
impaction and by diffusion, treated as independent, so that the segment's escape probability is

$$p_{e,k} = (1 - p_{s,k})\,(1 - p_{i,k})\,(1 - p_{d,k}).$$

For each non-terminal segment $k$ with daughters $k_1, k_2$ let $\phi_{k_1}, \phi_{k_2} \ge 0$ with
$\phi_{k_1} + \phi_{k_2} = 1$ be the fractions of the flow through $k$ that enter each daughter. The **Markov chain** has
one state for each segment and two absorbing states, *captured* and *escaped* (the alveolar space), with
transition probabilities

- from a non-terminal segment $k$: to each daughter $k_j$ with probability $p_{e,k}\, \phi_{k_j}$, and to *captured*
  with probability $1 - p_{e,k}$;
- from a terminal segment $k$: to *escaped* with probability $p_{e,k}$, and to *captured* with probability $1 - p_{e,k}$;
- from *captured* and from *escaped*: to itself with probability $1$.

A particle starts in the root segment. In the source, the deposition probabilities are computed from classical
tube-flow formulas for sedimentation, impaction and diffusion, and the flow fractions either from the downstream
Poiseuille resistances of the two daughter subtrees (flow divided in inverse proportion to their input resistances) or
from computational fluid dynamics.

## Expansion

Statement prerequisites:

- [Finite-state Markov chain with a given transition matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md), for the finite chain specified by these transition probabilities and the initial state

## Sources

- A. H. Sonnenberg, J. Herrmann, M. W. Grinstaff and B. Suki, "A Markov chain model of particle deposition in the lung", *Scientific Reports* 10(1) (2020), 13573, <https://doi.org/10.1038/s41598-020-70171-2>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC7419522/>), Methods: the Markov chain formulation (states corresponding to airway segments, connected according to the bifurcation topology), "Adjacency matrix for realistic geometries" (Equation (7) for the escape probability under independence; partition of the escape probability between the daughters by the fractional flow, from downstream Poiseuille input resistances of the daughter subtrees or from CFD; capture and terminal escape states that are absorbing; terminal segments transitioning to the escape state with the probability of Equation (7)), with Equations (2)–(6) for the deposition probabilities. The Methods also describe states as segments in which a particle may be suspended or deposited; the transition matrix of the source collects captured particles in one capture state, which is the form stated here.
