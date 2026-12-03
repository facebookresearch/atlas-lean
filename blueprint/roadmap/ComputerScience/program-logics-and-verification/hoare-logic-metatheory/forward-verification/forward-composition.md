# Forward rules for sequencing, choice and tests

For programs interpreted by relations on stores, write $S_c(P)$ for the forward image of $P$ under the terminating executions of $c$. Interpret $c;d$ by relation composition, $c\cup d$ by nondeterministic union, and $?B$ by the identity relation restricted to stores satisfying $B$. Then

$$
\begin{aligned}
S_{c;d}(P)&=S_d(S_c(P)),\\
S_{c\cup d}(P)&=S_c(P)\cup S_d(P),\\
S_{?B}(P)&=P\cap B.
\end{aligned}
$$

Choice takes a **union** of possible outputs, not the conjunction of backward proof obligations. A false test discards its path; there is no separate assertion-failure outcome in this relational model.

## Depends on

- [Final-state strongest postcondition](final-image.md)

## Proof depends on

In the image of a composition, the witness to the composed relation supplies the intermediate store. A witness for a union belongs to one of the two branches, and a test leaves its store unchanged.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Sequential composition”, “Nondeterministic choice” and “Guard”.
