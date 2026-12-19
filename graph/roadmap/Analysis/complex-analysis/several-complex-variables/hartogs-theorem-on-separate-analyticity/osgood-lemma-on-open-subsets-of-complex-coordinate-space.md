# Osgood's lemma on open subsets of complex coordinate space

**Lemma (Lebl, Definition 1.1.2 and Proposition 1.1.3).** Let $n\ge 1$ be an integer, let $U\subseteq\mathbb C^n$ be open, and let $f:U\to\mathbb C$. Suppose every point of $U$ has a neighborhood in $U$ on which $|f|$ is bounded. For every $a\in U$ and every $k\in\{1,\ldots,n\}$, let $e_k$ be the $k$th standard coordinate vector and assume that the one-variable function $\xi\mapsto f(a+\xi e_k)$ is holomorphic on the open set $\{\xi\in\mathbb C:a+\xi e_k\in U\}$. Then $f$ is complex Fréchet differentiable at every point of $U$.

The hypotheses are precisely Lebl’s Definition 1.1.2. On a polydisc with closure in $U$, the proof of Proposition 1.1.3 applies the one-variable Cauchy formula successively in all $n$ coordinates to obtain (1.1). Local boundedness bounds $f$ on the compact product of boundary circles. On smaller closed polydiscs the denominators in (1.1) stay away from zero, so differentiation under the integrals gives continuous first derivatives and zero antiholomorphic coordinate derivatives. The coordinate Cauchy–Riemann criterion then gives complex Fréchet differentiability.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the conclusion uses a complex-linear derivative in all coordinates jointly.

## Proof depends on

- [Holomorphy and the coordinate Cauchy–Riemann equations on an open set](../regularity-of-holomorphic-functions-of-several-v/holomorphy-and-the-coordinate-cauchy-riemann-equations-on-an-open-set.md): apply the criterion after obtaining continuous first derivatives and the coordinate equations from (1.1).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=14), v4.5 (December 9, 2026), §1.1, Definition 1.1.2 and its footnote, printed p. 14; [the coordinate Cauchy–Riemann characterization and proof of Proposition 1.1.3, equation (1.1)](https://www.jirka.org/scv/scv.pdf#page=15), printed p. 15.
