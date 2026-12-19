# Poles can limit the domain of complexification

Two rational examples distinguish a holomorphic extension near the original data from one on a prescribed larger set.

- For each $\varepsilon>0$, $x\mapsto 1/(\varepsilon^2+x^2)$ is real-analytic on all of $\mathbb R$. Its complexification $1/(\varepsilon^2+w^2)$ has poles at $w=\pm i\varepsilon$. Thus a complex neighborhood of $\mathbb R$ on which a real-analytic function extends cannot be chosen from the real domain alone.
- The function $z\mapsto 1/(1+|z|^2)$ is real-analytic on the entire real plane $\mathbb C$. On the conjugate diagonal $D=\{(z,\bar z):z\in\mathbb C\}$ it is the trace of the holomorphic function $(z,\zeta)\mapsto 1/(1+z\zeta)$ defined where $z\zeta\ne-1$. This open set contains $D$ because $z\bar z\ge0$. But no holomorphic function on all of $\mathbb C^2$ has those values on $D$.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): real analyticity refers to a local convergent power series in real coordinates; in the second example the coordinates are the real and imaginary parts of $z$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the complexification must be complex differentiable on an open set in the independent complex variables.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): an open neighborhood of the real line contains some disc centered at the origin. The radius of that disc is positive before the parameter is chosen.

## Proof depends on

- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): at any point where one of the displayed polynomial denominators has value $a\ne0$, write the denominator as $a+h$. The reciprocal has the convergent expansion $a^{-1}\sum_{k\ge0}(-h/a)^k$ nearby. In real coordinates the second denominator is $1+x^2+y^2$; in the two independent complex variables it is $1+z\zeta$.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): for the first example, multiply a proposed extension by $\varepsilon^2+w^2$. On any disc about zero in its domain this product must equal $1$, since it equals $1$ for real $w$ there. This is impossible if the disc contains $i\varepsilon$ or $-i\varepsilon$.

## Expansion

Attach the uniqueness principle for holomorphic functions agreeing on the conjugate diagonal (Lebl, Lemma 3.1.4, pp. 106–107), used to rule out a different entire extension in Remark 3.1.6.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=105), v4.5 (December 9, 2026), §3.1, example immediately following Proposition 3.1.3, printed p. 105, and [Remark 3.1.6, p. 108](https://www.jirka.org/scv/scv.pdf#page=108). Definition 3.1.1 on p. 104 gives the real-analytic convention. Remark 3.1.6 explicitly denies an entire extension of this trace and identifies the polar set. For uniqueness from the conjugate diagonal see Lemma 3.1.4, pp. 106–107. The restriction to the complex line $s\mapsto(s,s)$ in the PR description is an independent check, not Lebl’s argument.
- Pinned Mathlib: [analyticity of a reciprocal with nonzero denominator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L1033-L1048) and [one-variable identity theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L233-L239).
