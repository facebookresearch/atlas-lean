# Order of a probabilistic higher-order recursion scheme

Let $\mathcal{G}=(\mathcal{N},\mathcal{R},S)$ be a [probabilistic higher-order recursion scheme](phors-scheme.md)
on a finite set $I$ of non-terminals. Its order is the greatest [type order](phors-type-order.md)
among all non-terminals, including those unreachable from $S$:

$$
\operatorname{ord}(\mathcal{G}) = \max_{F\in I} \operatorname{ord}(\mathcal{N}(F)).
$$

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
