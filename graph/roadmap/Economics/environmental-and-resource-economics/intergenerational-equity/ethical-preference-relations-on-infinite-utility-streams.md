# Ethical preference relations on infinite utility streams

Let $X = [0,1]^{\mathbb{N}}$ be the set of infinite utility streams $x = (x_1, x_2, \dots)$ with each $x_n \in [0,1]$, where $\mathbb{N} = \{1, 2, \dots\}$ and $x_n$ is the utility of generation $n$. For streams $x, y$ write $y \ge x$ if $y_n \ge x_n$ for every $n$, $y > x$ if $y \ge x$ and $y \ne x$, and $y \gg x$ if $y_n > x_n$ for every $n$.

A *finite permutation* is a bijection $\sigma : \mathbb{N} \to \mathbb{N}$ with $\sigma(n) = n$ for all but finitely many $n$; they form a group $\mathbb{F}$ under composition, since compositions and inverses of finite permutations again fix all but finitely many $n$, and $\mathbb{F}$ is countable as the union over $n$ of the finite groups of permutations moving only $1, \dots, n$. For $\sigma \in \mathbb{F}$ let $T_\sigma : X \to X$ be the map $(T_\sigma x)_n = x_{\sigma(n)}$.

A *preference relation* on $X$ is a complete and transitive binary relation $\succeq$ on $X$; $\succ$ denotes its asymmetric part and $\sim$ its symmetric part.

- $\succeq$ *displays intergenerational equity* if, for all $x, y \in X$ and all $\sigma, \tau \in \mathbb{F}$, $y \succ x$ holds if and only if $T_\tau y \succ T_\sigma x$.
- $\succeq$ *respects the weak Pareto ordering* if $y \gg x$ implies $y \succ x$, and *respects the strong Pareto ordering* if $y > x$ implies $y \succ x$.
- $\succeq$ is *ethical* if it displays intergenerational equity and respects the weak Pareto ordering.

Give $[0,1]$ Lebesgue measure $\lambda$, give $X$ the infinite product measure $\Lambda = \lambda^{\mathbb{N}}$ on its Borel sets, and give $X \times X$ the product measure $\Lambda \times \Lambda$. A preference relation $\succeq$ is *measurable* if its graph $\{(x, y) \in X \times X : y \succeq x\}$ is measurable for $\Lambda \times \Lambda$, that is, its inner and outer measures (supremum of the measures of Borel subsets, infimum of the measures of Borel supersets) coincide.

The same notions are used on the binary domain $Z = \{0,1\}^{\mathbb{N}}$, with $\{0,1\}$ given the uniform probability and $Z$ and $Z \times Z$ the corresponding product measures. On $Z$ the weak Pareto ordering is almost empty ($w \gg z$ forces $w = (1,1,\dots)$ and $z = (0,0,\dots)$), so there a preference relation is called *ethical* when it displays intergenerational equity and respects the *strong* Pareto ordering.

*Formalization note.* In the Lean, streams are functions on $\{0, 1, 2, \dots\}$, so generations are indexed from $0$ rather than $1$, and finite permutations are permutations of these indices fixing all but finitely many of them.

## Sources

- W. R. Zame, "Can intergenerational equity be operationalized?", *Theoretical Economics* 2(2):187–202, 2007, <https://econtheory.org>; published PDF at the Econometric Society: Section 2 (utility streams, finite permutations, intergenerational equity for incomplete relations, product measure, inner and outer measure), Section 3 (complete relations, weak Pareto, ethical, measurable) and Section 5 (the domain $\{0,1\}^{\mathbb{N}}$ with the strong Pareto ordering).
- M. Greinecker and M. Nielsen, "Correction to 'Can intergenerational equity be operationalized?'", *Theoretical Economics* 21:325–328, 2026, <https://doi.org/10.3982/TE6625>: Section 2 (the same definitions and the characterization of intergenerational equity for complete and transitive relations by $x \sim \sigma(x)$).
