# Binary rules for probabilistic recursion schemes

Let $\mathcal{N}$ assign [simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) over one ground type $\mathtt{o}$ to a set of non-terminals.
A rule of type $A = A_1 \to \cdots \to A_k \to \mathtt{o}$ consists of a rational number
$p \in [0,1]$ and two [applicative terms](phors-terms.md) $t_L,t_R$ of type $\mathtt{o}$
under $\mathcal{N}$ with parameters $x_1 : A_1, \ldots, x_k : A_k$ in that order.
The rule body is written $t_L \oplus_p t_R$, with left probability $p$ and right probability $1-p$.
For $k=0$ the rule has no parameters.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
