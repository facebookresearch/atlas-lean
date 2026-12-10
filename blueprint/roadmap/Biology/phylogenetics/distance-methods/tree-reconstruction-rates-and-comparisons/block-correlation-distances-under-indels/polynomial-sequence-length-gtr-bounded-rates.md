# Polynomial sequence length: GTR bounded rates

This page asks how long the root sequence must be to recover the tree topology without an alignment. Substitutions follow a four-state reversible model with insertions and deletions, on an ultrametric tree whose substitution rates may vary across edges.

**Setting.** Sequences evolve on an $n$-leaf rooted binary tree under the insertion–deletion process of [the state-deviation correlation model](expected-state-deviation-correlation-under-an-indel-process.md). Each edge $e$ has an evolutionary time, or branch length, $t_e$. Along each edge every site is deleted at rate $\mu_e$, and new sites are inserted at rate $\lambda_e$. The substitution process on edge $e$ is a continuous-time Markov process on the four states $\{A,G,C,T\}$ with rate matrix $\nu_e Q$. Here $Q$ is a reversible $4\times4$ rate matrix with stationary distribution $\pi$. $k_r$ denotes the root sequence length. The leaves are contemporaneous, or ultrametric, when the sum of the times $t_e$ on the path from the root to a leaf is the same for every leaf. The constants $f,g,\underline{\nu},\overline{\nu}$ do not depend on $n$, and $\beta',\beta''$ are positive exponents. The reconstruction problem asks for the tree topology from the leaf sequences alone, without a given alignment.

**Theorem.** Here the conclusion means: for every $\beta'>0$ there is $\beta''>0$ and a polynomial-time algorithm that returns the correct tree with failure probability at most $n^{-\beta'}$ whenever $k_r \ge n^{\beta''}$, as in [Polynomial sequence length: two-state clock case](polynomial-sequence-length-two-state-clock-case.md). The same conclusion holds when substitutions follow a reversible rate matrix $\nu_e Q$ on four states, the leaves are contemporaneous (ultrametric, without requiring a molecular clock), $f<t_e<g$ and $\underline{\nu}<\nu_e<\overline{\nu}$ for all $e$, and the insertion and deletion rates are common to all edges and bounded by constants independent of $n$.

## Depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)
- [Polynomial sequence length: two-state clock case](polynomial-sequence-length-two-state-clock-case.md)

## Proof depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)
- [Polynomial sequence length: two-state clock case](polynomial-sequence-length-two-state-clock-case.md)

## Sources

- Constantinos Daskalakis and Sebastien Roch, "Alignment-free phylogenetic reconstruction: sample complexity via a branching process analysis", arXiv:1109.5002 (2011), Section 1.2, Theorem 3, <https://doi.org/10.48550/arXiv.1109.5002>. Published version: The Annals of Applied Probability 23(2) (2013), 693–721, <https://doi.org/10.1214/12-aap852>; the locator above refers to the arXiv version.
