# Forward rules for sequencing, choice and tests

Write $\operatorname{SP}_c(P)$ for the strongest postcondition of $P$ under the relation denoted by $c$. Interpret $c;d$ by relation composition, $c\cup d$ by nondeterministic union, and $?B$ by the identity relation restricted to stores satisfying $B$. Then

$$
\begin{aligned}
\operatorname{SP}_{c;d}(P)&=\operatorname{SP}_d(\operatorname{SP}_c(P)),\\
\operatorname{SP}_{c\cup d}(P)&=\operatorname{SP}_c(P)\cup\operatorname{SP}_d(P),\\
\operatorname{SP}_{?B}(P)&=P\cap B.
\end{aligned}
$$

Choice takes a **union** of possible outputs, not the conjunction of backward proof obligations. A false test discards its path; there is no separate assertion-failure outcome in this relational model.

## Depends on

- [Final-state strongest postcondition](final-image.md)

## Proof depends on

In the image of a composition, the witness to the composed relation supplies the intermediate store. A witness for a union belongs to one of the two branches, and a test leaves its store unchanged.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Sequential composition”, “Nondeterministic choice” and “Guard”.
