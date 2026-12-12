# Forward rules for sequencing, choice and tests

Write $\operatorname{SP}_c(P)$ for the strongest postcondition of $P$ under the relation denoted by $c$. Interpret $c;d$ by relation composition, $c\cup d$ by nondeterministic union, and $?B$ by the identity relation restricted to stores satisfying $B$. Then, as equalities of sets of stores,

$$
\begin{aligned}
\operatorname{SP}_{c;d}(P)&=\operatorname{SP}_d(\operatorname{SP}_c(P)),\\
\operatorname{SP}_{c\cup d}(P)&=\operatorname{SP}_c(P)\cup\operatorname{SP}_d(P),\\
\operatorname{SP}_{?B}(P)&=P\cap B.
\end{aligned}
$$

Written as formulas, as in the source, the union is a disjunction and $P\cap B$ is $B\land P$. Choice takes a **union** of possible outputs, not the conjunction of backward proof obligations: for example, over integer stores and from any nonempty $P$, `(x := 1) ∪ (x := 2)` reaches stores with $x=1$ and stores with $x=2$, although the two images are disjoint. A false test discards its path; there is no separate assertion-failure outcome in this relational model.

*Formalization note.* The declaration states the three forward rules for arbitrary relations on an arbitrary type of states; it does not state the example over integer stores with (x := 1) ∪ (x := 2), or the remark that a false test discards its path with no separate failure outcome.

## Expansion

Statement prerequisites:

- [Final-state strongest postcondition](final-image.md)

Proof prerequisites:

In the image of a composition, the witness to the composed relation supplies the intermediate store. A witness for a union belongs to one of the two branches, and a test leaves its store unchanged.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Sequential composition”, “Nondeterministic choice” and “Guard”, pp. L11.6–L11.7.
