# Exterior winding numbers are invariant under free loop homotopy

Let $U\subseteq\mathbb C$ be open. Let $H:[a,b]\times[0,1]\to U$ be continuous, with $a<b$ and $H(a,s)=H(b,s)$ for every $s$. Write $\gamma_s(t)=H(t,s)$. Then the initial and final loops have the same winding number about each point outside $U$:

$$n(\gamma_0;p)=n(\gamma_1;p)\qquad(p\in\mathbb C\setminus U).$$

Here the winding number of a continuous loop $\gamma$ about $p$ is $(\theta(b)-\theta(a))/(2\pi)$, where $\theta$ is any continuous real argument of $\gamma(t)-p$. The common endpoint of each loop may move with $s$. No derivative of $H$ or of a loop is required.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): for each deformation parameter, the two ends of the parameter interval give the same point of the plane.
- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): regard the path interval with its endpoints identified as the source of the maps being deformed.
- [Argument of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md): use a continuous choice of angle for $\gamma(t)-p$, not the pointwise principal argument. Changing the continuous choice adds a constant multiple of $2\pi$, so it leaves the increment unchanged.

## Proof depends on

- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): fix $s$. If $s_j\to s$ but the loops failed to approach $\gamma_s$ uniformly, there would be a sequence $t_j\in[a,b]$ witnessing a fixed positive discrepancy. Along a convergent subsequence of $t_j$, continuity of $H$ makes the discrepancy tend to zero.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): for uniformly close loops choose continuous arguments within $\pi/2$ of one another throughout the interval. Their endpoint increments differ by less than $\pi$, but each increment is in $2\pi\mathbb Z$ because its loop closes. The winding number is therefore locally constant in $s$, hence constant on the connected parameter interval.

## Expansion

Attach existence of a continuous argument along a path avoiding the point (Lemma 4.5.3, p. 110) and the uniform closeness of arguments for sufficiently close paths (Lemma 4.5.5, p. 111).

## Related topics

- [Homotopy of plane curves with fixed endpoints](../../analytic-function-spaces/analytic-continuation-and-monodromy/homotopy-of-plane-curves-with-fixed-endpoints.md): fixing both endpoints throughout the deformation is a stronger condition than keeping each individual path closed.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=111), v1.10 (November 5, 2026), §4.5.1, Proposition 4.5.6 and proof, printed p. 111. See Definition 4.5.1 (p. 109) for free homotopy and Lemma 4.5.3, Definition 4.5.4 and Lemma 4.5.5 (pp. 110–111) for the continuous argument and its stability.
