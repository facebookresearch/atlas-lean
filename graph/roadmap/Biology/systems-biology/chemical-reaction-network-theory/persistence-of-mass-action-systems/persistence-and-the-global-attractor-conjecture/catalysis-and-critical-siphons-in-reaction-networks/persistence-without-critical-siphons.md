# Persistence of weakly reversible networks without critical siphons

Let $G$ be a finite chemical reaction network on $s$ species. A siphon is a nonempty set of species such that every reaction producing a member of the set consumes a member of it. It is critical if it is exactly the zero set of a nonnegative state in the same stoichiometric compatibility class as a strictly positive state.

**Theorem (Angeli–De Leenheer–Sontag criterion, as used by Gopalkrishnan).** If $G$ is weakly reversible and has no critical siphon, then $G$ is persistent. For every choice of positive rate constants and every solution $x:[0,\infty)\to\mathbb R_{>0}^s$ of the mass-action equations, every finite limit of $x(t_n)$ along an increasing sequence $t_n\to\infty$ has all coordinates strictly positive.

## Depends on

- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Critical siphon](is-critical-siphon.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Persistence for given rates](../../siphon-persistence/is-persistent.md)

## Proof depends on

- [Siphons by reaction closure](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon-iff-reaction-closed.md)
- [Stoichiometric compatibility classes are forward invariant](../../stoichiometric-compatibility-classes-are-forward-invariant.md)

## Sources

- Manoj Gopalkrishnan, *Catalysis in Reaction Networks*, [arXiv:1006.3627v3](https://arxiv.org/abs/1006.3627v3) (2011), Definitions 2.1 and 2.3, p. 4, Definitions 4.1–4.2, pp. 9–10, and the discussion of persistence without a conservativity assumption immediately before Corollary 4.2, p. 11.
- Journal edition: *Bulletin of Mathematical Biology* 73 (2011), 2962–2982 (not read; unverified).
