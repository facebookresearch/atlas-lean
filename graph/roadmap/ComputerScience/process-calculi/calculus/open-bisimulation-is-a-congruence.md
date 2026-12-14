# Sangiorgi: open bisimulation for the pi-calculus

Quantifying over name substitutions at every step, constrained by distinctions that are transported along each substitution, yields a π-calculus bisimilarity preserved by every operator, including input prefix.

**Theorem (Sangiorgi, 1996).** Work in the finite π-calculus with inaction, silent, output and input prefixes, sum, parallel composition, restriction and matching $[x = y]P$ (no replication or recursion), with the late-style labels $\tau$, $\overline{x}y$, bound output $\overline{x}(y)$ and input $x(y)$. A *distinction* is a finite symmetric irreflexive relation $D$ on names. A substitution $\sigma$ *respects* $D$ if $\sigma(x) \ne \sigma(y)$ for every $(x, y) \in D$, and then $D\sigma = \{ (\sigma(x), \sigma(y)) \mid (x, y) \in D \}$ is again a distinction. A family $(R_D)_D$ of symmetric relations indexed by distinctions is an *open bisimulation* if whenever $P \mathrel{R_D} Q$, $\sigma$ respects $D$, and $P\sigma \xrightarrow{\alpha} P'$ with the bound name of $\alpha$, if any, not free in $P\sigma$, $Q\sigma$ or $D\sigma$, there is $Q\sigma \xrightarrow{\alpha} Q'$ such that:

- if $\alpha = \overline{x}(y)$ is a bound output, then $P' \mathrel{R_{D'}} Q'$ with $D' = D\sigma \cup \{ (y, z), (z, y) \mid z \in \mathrm{fn}(P\sigma) \cup \mathrm{fn}(Q\sigma) \}$, recording that the extruded name is fresh;
- otherwise $P' \mathrel{R_{D\sigma}} Q'$; in particular an input $x(y)$ is matched by an input with the same placeholder $y$, later instantiation being covered by the substitutions of subsequent steps.

Let $\sim_o^D$ be the union of the $D$-components of all open bisimulations, and $\sim_o = \sim_o^{\emptyset}$. Then:

1. $\sim_o$ is an equivalence relation and a congruence: it is preserved by all prefixes, including input prefix, and by sum, parallel composition, restriction and matching.
2. $\sim_o$ is contained in strong late equivalence (late bisimilarity under all substitutions), and the inclusion is strict: there are processes, differing by a summand guarded by a match on an input-bound name, that are late equivalent but not open bisimilar.
3. On these finite processes open bisimilarity coincides with a symbolic bisimilarity on a transition system whose labels carry the equalities of names required to fire them, and it is decidable.

## Expansion

Indexing by $D\sigma$ rather than by $D$ is essential: after a substitution identifies or renames names, the inequalities to be respected are between the images of the originally distinct names. Congruence for input prefix is immediate because the definition already closes under all respectful substitutions at every step; restriction is handled through the distinction recording the freshness of extruded names. Strictness uses a pair $x(y).(\tau.\tau + \tau)$ and $x(y).(\tau.\tau + \tau + \tau.[y = z]\tau)$: after every concrete input the two continuations are bisimilar, but in the open semantics the match on the still-symbolic name $y$ must be answered uniformly.

For the decidability claim the finite fragment matters: a process without replication or recursion has a finite symbolic transition tree, and only finitely many partitions of its free names, together with finitely many fresh names, need to be considered, so the symbolic bisimulation check terminates. Finite syntax with unbounded replication gives infinite-state systems and is not covered.

Key unstated prerequisites needed before this node is ready for formalization:

- Late labelled semantics of the π-calculus, free and bound names, and capture-avoiding substitution.
- Distinctions, respectful substitutions and the transport $D \mapsto D\sigma$.
- The congruence proof, operator by operator, with restriction handled through distinctions.
- The symbolic transition system with conditions, the equivalence of symbolic and open bisimilarity, and the finiteness argument for replication-free processes.

## Depends on

- [Late transition semantics of the π-calculus](../late-bisimulation-in-the-pi-calculus/late-transition-semantics-of-the-pi-calculus.md)
- [Strong late equivalence](../late-bisimulation-in-the-pi-calculus/strong-late-equivalence.md)

## Proof depends on

- [Late transition semantics of the π-calculus](../late-bisimulation-in-the-pi-calculus/late-transition-semantics-of-the-pi-calculus.md)
- [Strong late equivalence](../late-bisimulation-in-the-pi-calculus/strong-late-equivalence.md)
- [Strong late bisimilarity](../late-bisimulation-in-the-pi-calculus/strong-late-bisimilarity.md)
- [Strong late equivalence is a congruence](../late-bisimulation-in-the-pi-calculus/strong-late-equivalence-is-a-congruence.md)
- [Strong late bisimilarity is not preserved by input prefix](../late-bisimulation-in-the-pi-calculus/late-bisimilarity-is-not-preserved-by-input-prefix.md)

## Sources

- D. Sangiorgi, "A theory of bisimulation for the π-calculus", Acta Informatica 33(1) (1996), 69–97, [https://doi.org/10.1007/s002360050036](https://doi.org/10.1007/s002360050036) (the definition of open bisimulation with distinctions, its congruence property, its comparison with late equivalence, and its symbolic characterization yielding a decision procedure for finite processes).
