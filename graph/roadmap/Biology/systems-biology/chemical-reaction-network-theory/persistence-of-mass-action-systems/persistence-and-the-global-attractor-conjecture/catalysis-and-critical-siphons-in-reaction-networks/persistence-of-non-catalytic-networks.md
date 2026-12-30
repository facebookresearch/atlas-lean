# Persistence of non-catalytic weakly reversible networks

Consider a finite chemical reaction network (CRN) $G$ on $s$ species with reactions $a_r\to b_r$. For positive rate constants $k_r$, a positive trajectory is a solution $x:[0,\infty)\to\mathbb R_{>0}^s$ of the mass-action equations

$$
\dot x=\sum_r k_r x^{a_r}(b_r-a_r),\qquad x^a=\prod_{i=1}^s x_i^{a_i}.
$$

An $\omega$-limit point is a finite limit of $x(t_n)$ along times $t_n$ increasing to infinity. The boundary consists of nonnegative states with at least one zero coordinate.

**Corollary.** Every weakly reversible, non-catalytic CRN is persistent: for every choice of rate constants, no positive trajectory has an $\omega$-limit point on the boundary of the orthant.

## Depends on

- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Catalytic reaction network](is-catalytic.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Persistence for given rates](../../siphon-persistence/is-persistent.md)

## Proof depends on

- [Weakly reversible networks with critical siphons are catalytic](critical-siphons-imply-catalysis-in-weakly-reversible-networks.md)
- [Angeli–De Leenheer–Sontag: persistence of weakly reversible networks without critical siphons](persistence-without-critical-siphons.md)

## Sources

- Manoj Gopalkrishnan, *Catalysis in Reaction Networks*, [arXiv:1006.3627v3](https://arxiv.org/abs/1006.3627v3) (2011), Definition 4.1, p. 9, and Corollary 4.2, p. 11.
- Journal edition: *Bulletin of Mathematical Biology* 73 (2011), 2962–2982 (not read; unverified).
