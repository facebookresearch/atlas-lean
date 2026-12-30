# Type order for probabilistic recursion schemes

Use [simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) with a single ground type $\mathtt{o}$.
The order of a type is the natural number given by

$$
\begin{aligned}
\operatorname{ord}(\mathtt{o}) &= 0, \\
\operatorname{ord}(A \to B) &= \max\{\operatorname{ord}(A) + 1, \operatorname{ord}(B)\}
\end{aligned}
$$

for all types $A$ and $B$.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
