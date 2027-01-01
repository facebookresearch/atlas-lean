# Explicit angular Hessian at a smooth critical point

Let $w$ be a smooth torus critical point for the nonzero real direction $r$, on the hypersurface of a reduced defining polynomial $q$. Choose a pivot $k$ with $\partial_k q(w)\ne0$ and $r_k\ne0$. Use the normalized implicit angular phase $\phi$, with the pivot $k$ and with the logarithm zero at $1$. For the free indices put $v_i=r_i/r_k$ and for any $i,j$ put

$$B_{ij}=\frac{w_i w_j\,\partial_i\partial_j q(w)}{w_k\partial_k q(w)}.$$

For $i,j\ne k$ the Hessian at the angular origin is

$$\partial_i\partial_j\phi(0)=B_{ij}-v_j B_{ik}-v_i B_{jk}+v_iv_j B_{kk}+v_iv_j+\delta_{ij}v_i.$$

The same formula is local. Instead of a polynomial, let $q$ be holomorphic near $w\in(\mathbb C\setminus\{0\})^d$ with $d\ge 2$, $q(w)=0$ and $\partial_k q(w)\ne 0$. Assume that $r$ is a nonzero real direction proportional to $(w_j\partial_j q(w))_{j=1}^d$. Write $z_k=g((z_j)_{j\ne k})$ for the local implicit graph through $w$. The phase used here is

$$\phi(\theta)=\log\!\left(\frac{g((w_j e^{\mathrm i\theta_j})_{j\ne k})}{w_k}\right)+\mathrm i\sum_{j\ne k}v_j\theta_j,$$

with the logarithm chosen to vanish at $1$. Differentiating the implicit equation twice and applying the chain rule to this phase uses only the first and second derivatives at $w$, so the displayed Hessian also holds in this holomorphic setting.

## Depends on

- [Implicit angular phase](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/implicit-angular-phase.md)
- [Logarithmic equations for a smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Second derivatives of an implicit function](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/second-derivatives-of-an-implicit-function.md)

## Proof outline

By the chain rule, as Exercise 8.4 (printed p. 256) asks: "Use the chain rule to prove Lemma 8.22."

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §7.2, Lemma 7.8 for the smooth critical equations, printed p. 200; Chapter 9 introduction, the paragraph beginning "For Laurent expansions, on the other hand", existence of a pivot $k$ with $r_k\ne0$ and $\partial_kq(w)\ne0$, printed p. 262; §8.4.1, normalized phase and pivot rule in Lemma 8.22, (8.7)–(8.8), and Exercise 8.4, printed p. 256. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
