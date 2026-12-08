# Second-order operators that preserve polynomial degree

Let $E \subseteq \mathbb{R}^d$, let $\tilde a : \mathbb{R}^d \to \mathbb S^d$ and $\tilde b : \mathbb{R}^d \to \mathbb{R}^d$ be arbitrary maps, and let
$\tilde{\mathcal G}f$ $= \frac12\mathrm{Tr}(\tilde a\nabla^2f) + \tilde b^{\top}\nabla f$ be well defined on $\mathrm{Pol}(E)$, with the notation of
[polynomial diffusion](polynomial-diffusion.md). The following are equivalent:

1. $\tilde{\mathcal G}$ maps $\mathrm{Pol}_n(E)$ to itself for each $n \in \mathbb N$;
2. $\tilde{\mathcal G}$ maps $\mathrm{Pol}_n(E)$ to itself for $n \in \{1, 2\}$;
3. the components of $\tilde a$ and $\tilde b$ restricted to $E$ lie in $\mathrm{Pol}_2(E)$ and $\mathrm{Pol}_1(E)$ respectively.

In this case $\tilde a$ and $\tilde b$ restricted to $E$ are uniquely determined by the action of $\tilde{\mathcal G}$ on $\mathrm{Pol}_2(E)$.

## Depends on

- [Polynomial diffusion](polynomial-diffusion.md)

## Proof depends on

None. The source proof of Lemma 2.2 applies the operator to the monomials of degree one and two.

## Sources

- D. Filipović and M. Larsson, "Polynomial diffusions and applications in finance", *Finance and Stochastics* 20(4):931–972, 2016, <https://doi.org/10.1007/s00780-016-0304-4>, Lemma 2.2 and its proof (apply $\tilde{\mathcal G}$ to the monomials of degree one and two). Accepted manuscript.
