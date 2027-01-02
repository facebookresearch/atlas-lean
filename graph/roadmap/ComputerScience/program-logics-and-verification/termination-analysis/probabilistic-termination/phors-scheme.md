# Probabilistic higher-order recursion schemes

**Definition (Kobayashi, Dal Lago and Grellois).** On a finite set $I$ of non-terminals,
a *probabilistic higher-order recursion scheme* (pHORS) is a triple $\mathcal{G}=(\mathcal{N},\mathcal{R},S)$:

1. $\mathcal{N}$ assigns each $F \in I$ a [simple type](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) over the single ground type $\mathtt{o}$.
2. $\mathcal{R}$ assigns each $F \in I$ one [binary rule](phors-rule.md) of type $\mathcal{N}(F)$.
   If this type has $k$ arguments, the rule is written $F\,x_1\cdots x_k = t_L \oplus_p t_R$,
   where the two ground terms are typed under $\mathcal{N}$ with the $k$ formal parameters,
   and the left branch has a fixed rational probability $p \in [0,1]$.
3. The start symbol $S \in I$ satisfies $\mathcal{N}(S)=\mathtt{o}$.

There is no scheme on the empty set of non-terminals.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
