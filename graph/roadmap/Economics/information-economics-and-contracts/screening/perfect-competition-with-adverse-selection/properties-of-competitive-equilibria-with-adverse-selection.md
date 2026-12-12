# Properties of competitive equilibria with adverse selection

Let $(p^\ast, \alpha^\ast)$ be an equilibrium of an economy $E$ satisfying the assumptions of [perfect competition with adverse selection](perfect-competition-with-adverse-selection.md), with $L$ the constant of bounded marginal rates of substitution. Then:

1. $(p^\ast, \alpha^\ast)$ is a weak equilibrium of $E$;
2. for every contract $x'$ with $p^\ast(x') > 0$ there is $(\theta, x)$ in the support of $\alpha^\ast$ with $U(x, p^\ast(x), \theta) = U(x', p^\ast(x'), \theta)$ and $c(x', \theta) \ge p^\ast(x')$;
3. $p^\ast$ is $L$-Lipschitz, and in particular continuous;
4. if $X$ is a subset of $\mathbb{R}^k$ and $d$ is the Euclidean distance, then at Lebesgue-almost every point $x$ of $X$ the function $p^\ast$ is differentiable within $X$ at $x$.

Item 2 says that a contract that is not traded is priced low enough for some consumer to be indifferent between buying it and her own choice, and that this consumer costs at least the price.

## Proof

For 4, by item 3 the function $p^\ast$ is Lipschitz on $X \subseteq \mathbb{R}^k$. Rademacher's theorem in the form for a function that is Lipschitz on a set, `LipschitzOnWith.ae_differentiableWithinAt_of_mem` in Mathlib, applied to any extension of $p^\ast$ to $\mathbb{R}^k$, gives that for Lebesgue-almost every $x \in X$ the extension is differentiable within $X$ at $x$; differentiability within $X$ depends only on the values on $X$. The proof above covers item 4, given item 3.

## Depends on

- [Perfect competition with adverse selection](perfect-competition-with-adverse-selection.md)

## Proof depends on

None.

## Sources

- E. M. Azevedo and D. Gottlieb, "Perfect competition in markets with adverse selection", authors' accepted version, August 31, 2016 (published version: *Econometrica* 85(1) (2017), 67–105, doi:10.3982/ECTA13434; numbering here is that of the accepted version, and correspondence with the published version is not verified): Section 4.1, Proposition 1, with its proof in the Appendix (Lemmas 3, 4 and 5). In the source, items 1, 2 and 3 follow from Lemmas 4, 5 and 3, and item 4 from item 3 by Rademacher's theorem. Item 4 is stated as differentiability within $X$, which is defined at every point of $X$.
