# Cook's derivations for the while fragment

Let $L_1$ be a first-order language for program expressions and $L_2$ a first-order assertion language extending it, possibly $L_1$ itself. Let $P,Q,R,S$ be assertions, $A,B$ while programs and $G$ a quantifier-free test of $L_1$. For any finite list $W$ of commands, write $[W]$ for the compound command with list $W$, $[\,]$ for the empty compound and $[A;W]$ for the compound with first command $A$ and remaining list $W$.

The axioms and rules for this fragment are:

- **Empty compound:** $P\{[\,]\}P$.
- **Assignment:** $Q^e_x\{x:=e\}Q$, where $x$ is a program variable and $e$ an $L_1$-term. In $Q^e_x$ replace the free occurrences of $x$ in $Q$ by $e$ without capturing any variable of $e$.
- **Sequencing:** from $P\{A\}R$ and $R\{[W]\}Q$ infer $P\{[A;W]\}Q$.
- **Conditional:** from $(P\land G)\{A\}Q$ and $(P\land\neg G)\{B\}Q$ infer

    $$
    P\{\mathbf{if}\ G\ \mathbf{then}\ A\ \mathbf{else}\ B\}Q.
    $$

- **Loop:** from $(R\land G)\{A\}R$ infer

    $$
    R\{\mathbf{while}\ G\ \mathbf{do}\ A\}(R\land\neg G).
    $$

- **Consequence:** from $P\Rightarrow R$, $R\{A\}S$ and $S\Rightarrow Q$ infer $P\{A\}Q$.

Given a proof system $T$ for $L_2$, a triple is **derivable over $T$** if it ends a finite sequence in which each entry is an axiom above, an assertion provable in $T$, or the conclusion of one of the rules above applied to earlier entries.

## Depends on

- [Truth of a first-order Hoare triple for a while program](truth-of-first-order-while-triples.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- S. A. Cook, [*Soundness and completeness of an axiom system for program verification*](https://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf), *SIAM Journal on Computing* 7(1), 1978, §3, pp. 72–73 (substitution and lists), §4, pp. 75–77, items 3–7 and 11, and §5, p. 79 (formal proofs).
