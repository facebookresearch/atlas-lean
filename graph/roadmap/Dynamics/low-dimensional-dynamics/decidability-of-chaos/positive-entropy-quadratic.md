# Positive topological entropy is decidable in the quadratic family

For $a \in (0,2]$, let $Q_a : [-1,1] \to [-1,1]$ be the map $Q_a(x) = 1-a x^2$. Write $h_{\mathrm{top}}(Q_a)$ for its topological entropy on this interval. Set

$$
\mathrm{ent}^+(Q) = \{a \in (0,2] : h_{\mathrm{top}}(Q_a) > 0\}.
$$

**Theorem A (entropy clause).** The set $\mathrm{ent}^+(Q)$ is decidable over $\mathbb R$: it and its complement in $\mathbb R$ are both halting sets of Blum–Shub–Smale machines with real constants.

## Depends on

- [Topological entropy of a self-map of a compact space](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)
- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)
- [Halting domain of a Blum–Shub–Smale machine](../../../TheoryOfComputation/computability/blum-shub-smale-machine-execution/halting-domain.md)

## Proof depends on

- [Real intervals are Blum–Shub–Smale decidable](real-intervals-are-decidable.md)

## Expansion

The missing dynamics results are monotonicity of $a \mapsto h_{\mathrm{top}}(Q_a)$ on $(0,2]$ and the interval property of $\mathrm{ent}^+(Q)$.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
