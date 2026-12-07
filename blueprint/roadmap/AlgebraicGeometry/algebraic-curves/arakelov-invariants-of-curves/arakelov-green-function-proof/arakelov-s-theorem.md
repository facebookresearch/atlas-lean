# Arakelov's theorem on the Green function

Let $X$ be a compact connected Riemann surface of positive genus, with
[Arakelov $(1,1)$-form](arakelov-form.md) $\mu$. There is a unique function $G \colon X \times X
\to \mathbb{R}_{\ge 0}$ such that for every $P \in X$:

1. the function $Q \mapsto \log G(P, Q)$ is $C^\infty$ for $Q \ne P$;
2. locally about $P$, $\log G(P, Q) = \log \lvert z_P(Q) \rvert + f(Q)$, with $z_P$ a local
   coordinate about $P$ and $f$ a $C^\infty$ function about $P$;
3. $\partial_Q \overline{\partial}_Q \log G(P, Q)^2 = 2\pi i \, \mu(Q)$ for $Q \ne P$;
4. $\int_X \log G(P, Q) \, \mu(Q) = 0$.

Moreover $G(P, Q) = G(Q, P)$ for all $P, Q$. De Jong calls $G$ the Arakelov–Green function of
$X$.

## Depends on

- [The Arakelov $(1,1)$-form](arakelov-form.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the existence of a function with the logarithmic singularity of 2 and the equation 3 on a
  compact Riemann surface, for a smooth $(1,1)$-form of total mass $1$;
- its uniqueness up to the normalization 4;
- the symmetry, which de Jong obtains from Stokes' theorem.

De Jong (p. 312) refers to Arakelov's paper for the proof.

## Sources

- R. de Jong, *Arakelov invariants of Riemann surfaces*, Doc. Math. 10 (2005), 311–329, <https://doi.org/10.4171/dm/190>, Theorem 1.1 (Arakelov), p. 312, and the symmetry remark after it.
