# Degree-guarded transitivity and grid clauses

In the first-order language with equality and one binary relation $R$, write $xRy$ for $R(x,y)$. With fresh witness variables $s_1,\ldots,s_n$ for each occurrence, the quantifier-free abbreviation $\deg_{\ge n}(w)$ is

$$
\bigwedge_{a=1}^n wRs_a \;\wedge\; \bigwedge_{1\le a<b\le n} s_a\ne s_b.
$$

A world is ramified if it has at least seven distinct $R$-successors. The shared quantifier-free clauses $T$ and $G$ are

$$
\begin{aligned}
T &:= (\deg_{\ge 7}(x)\wedge xRy\wedge yRz)\to xRz,\\
G &:= (xRy\wedge xRu\wedge uRz\wedge \deg_{\ge 2}(x)\wedge \deg_{\ge 4}(u)\wedge \deg_{\ge 2}(z))\to (yRz\vee xRz).
\end{aligned}
$$

These are the matrices denoted $\Gamma^{\mathrm{trans}}_i$ and $\Gamma^{\mathrm{grid}}_i$, respectively, for both $i=1$ and $i=2$. In the frame sentences that use these matrices, the free variables, including the witness variables, are universally quantified.

## Depends on

- [First-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md)
- [A frame as a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §2 (p. 144, degree abbreviation and ramification), §4.1 (p. 147) and §5.1 (p. 150).
