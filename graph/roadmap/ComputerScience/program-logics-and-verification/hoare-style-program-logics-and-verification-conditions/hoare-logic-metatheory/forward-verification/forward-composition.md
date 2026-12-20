# Forward rules for sequencing, choice and tests

Write $\operatorname{SP}_c(P)$ for the strongest postcondition of $P$ under the relation denoted by $c$. Interpret $c;d$ by relation composition, $c\cup d$ by nondeterministic union, and $?B$ by the identity relation restricted to stores satisfying $B$. Then, as equalities of sets of stores,

$$
\begin{aligned}
\operatorname{SP}_{c;d}(P)&=\operatorname{SP}_d(\operatorname{SP}_c(P)),\\
\operatorname{SP}_{c\cup d}(P)&=\operatorname{SP}_c(P)\cup\operatorname{SP}_d(P),\\
\operatorname{SP}_{?B}(P)&=P\cap B.
\end{aligned}
$$

Written as formulas, as in the source, the union is a disjunction and $P\cap B$ is $B\land P$.

## Expansion

Statement prerequisites:

- [Final-state strongest postcondition](final-image.md)

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Sequential composition”, “Nondeterministic choice” and “Guard”, pp. L11.6–L11.7.
