# Masatlioglu–Ok rational choice with status quo bias

Masatlioglu and Ok characterize status quo bias as maximization of a single utility over a choice set restricted by the status quo.

**Setting.** $X$ is a compact metric space. A choice problem is $(S,\diamond)$ without status quo or $(S,x)$ with status quo $x\in S$, where $S\subseteq X$ is nonempty and compact. A choice correspondence $c$ picks a nonempty compact subset of $S$.

**Theorem (Masatlioglu and Ok 2005, strong status quo bias).** The correspondence satisfies WARP, Strong Status Quo Bias, Status Quo Irrelevance and Continuity if and only if it admits a continuous utility $U:X\to\mathbb{R}$ and a closed-valued correspondence $Q:X\rightrightarrows X$ with $x\in Q(x)$, $Q\circ Q\subseteq Q$, and $U(y)>U(x)$ for every $y\in Q(x)\setminus\{x\}$, such that

$$
c(S,\diamond)=\arg\max_{y\in S}U(y),\qquad c(S,x)=\arg\max_{y\in S\cap Q(x)}U(y).
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- WARP on problems without status quo gives the utility $U$.
- Recover $Q(x)$ from the alternatives $y$ chosen in the pair $(\{x,y\},x)$, including $x$ on its singleton. The continuity axiom makes these sets closed.
- Strong Status Quo Bias gives transitivity of the constraint and strict improvement under accepted switches. Verify constrained maximization using Status Quo Irrelevance and WARP.

## Sources

- [Rational choice with status quo bias](https://doi.org/10.1016/j.jet.2004.03.007) — Masatlioglu, Y. and Ok, E. A. (2005), Journal of Economic Theory 121, 1–29.
