# Explicit angular Hessian at a smooth critical point

Let $w$ be a smooth torus critical point for the nonzero real direction $r$, on the hypersurface of a reduced defining polynomial $q$. Choose a pivot $k$ with $\partial_k q(w)\ne0$; the smooth critical equations give $r_k\ne0$. Use the normalized implicit angular phase $\phi$, with the pivot $k$ and with the logarithm zero at $1$. For the free indices put $v_i=r_i/r_k$ and for any $i,j$ put

$$B_{ij}=\frac{w_i w_j\,\partial_i\partial_j q(w)}{w_k\partial_k q(w)}.$$

For $i,j\ne k$ the Hessian at the angular origin is

$$\partial_i\partial_j\phi(0)=B_{ij}-v_j B_{ik}-v_i B_{jk}+v_iv_j B_{kk}+v_iv_j+\delta_{ij}v_i.$$

## Depends on

- [Implicit angular phase](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/implicit-angular-phase.md)
- [Logarithmic equations for a smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Expansion

This page becomes ready once:

- the second partial derivatives at $w'$ of the local implicit function $g$, with $z_k=g(z')$ on the hypersurface near $w$, are expressed through the derivatives of $q$ at $w$ by differentiating $q(z',g(z'))=0$ twice, on a page resting on a settled source (proof prerequisite; not yet stated). The source's proof of the Hessian formula is Exercise 8.4, "Use the chain rule to prove Lemma 8.22."

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §7.2, Lemma 7.8 for the smooth critical equations, printed p. 200; §8.4.1, normalized phase and pivot rule in Lemma 8.22, (8.7)–(8.8), and Exercise 8.4, printed p. 256. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
