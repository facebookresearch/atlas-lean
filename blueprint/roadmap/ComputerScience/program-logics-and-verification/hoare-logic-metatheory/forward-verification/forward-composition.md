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

These operators act on relations, as in regular programs. IMP has no choice or test command, but by its relational denotation, `if b then c else d` relates $s$ to $t$ exactly when $(?b;c)\cup(?\lnot b;d)$ does, where $?b$ and $?\lnot b$ keep the stores in which $b$ evaluates to true and to false. Writing $b$ also for that set of stores, the three equations give

$$
\operatorname{SP}_{\mathtt{if}\ b\ \mathtt{then}\ c\ \mathtt{else}\ d}(P)=\operatorname{SP}_c(P\cap b)\cup\operatorname{SP}_d(P\setminus b).
$$

## Depends on

- [Final-state strongest postcondition](final-image.md)
- [Relational denotation of IMP commands](../../../programming-language-semantics/denotational-semantics-of-imp/denote.md)

## Proof depends on

In the image of a composition, the witness to the composed relation supplies the intermediate store. A witness for a union belongs to one of the two branches, and a test leaves its store unchanged. For the conditional, the denotation splits on the value of $b$ in the initial store, which is the union of the two restricted compositions.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Sequential composition”, “Nondeterministic choice” and “Guard”, pp. L11.6–L11.7, and the calculation for a conditional defined as $(?Q;\alpha)\cup(?\lnot Q;\beta)$, p. L11.7.
