# The two curves encoding a CNF formula

Let $C_1,\ldots,C_M$ be the clauses of a Boolean CNF formula, with $M\ge1$. Partition its variables into $V_1,V_2$, and list the assignments to $V_k$ in an order fixed for each $k\in\{1,2\}$. An assignment to a half satisfies a clause if it makes at least one literal in that half true. The following vertex lists define two polygonal curves in the Euclidean plane; successive vertices are joined by straight segments, including across list boundaries.

Put $\varepsilon=1/1000$. For $b\in\{0,1\}$ define four clause points:

$$
\begin{aligned}
c_{1,T}^b&=(b/3,1/2-\varepsilon), & c_{1,F}^b&=(b/3,1/2+\varepsilon),\\
c_{2,T}^b&=(b/3,-1/2+\varepsilon), & c_{2,F}^b&=(b/3,-1/2-\varepsilon).
\end{aligned}
$$

For an assignment $a$ to $V_k$, its **assignment gadget** starts with $r_1=(-1/3,1/2)$ for $k=1$ or $r_2=(-1/3,-1/2)$ for $k=2$. It then lists one point for each clause in order: for $i=1,\ldots,M$, take $c_{k,T}^{i\bmod 2}$ if $a$ satisfies $C_i$ and $c_{k,F}^{i\bmod 2}$ otherwise.

- For $P_1$, concatenate one block per assignment to $V_1$. Each block is $s_1=(-1/3,1/5)$, the assignment gadget, then $t_1=(1/3,1/5)$.
- For $P_2$, list $s_2=(-1/3,0)$ and $s_2^*=(-1/3,-4/5)$, then concatenate the assignment gadgets for $V_2$. Finish with $t_2^*=(1/3,-4/5)$ and $t_2=(1/3,0)$.

## Depends on

- [CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)
- [Polygonal curves](../frechet-distance-of-curves.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §2, “Satisfiability”; §3.1, “Clause gadgets”, “Assignment gadgets” and “Construction of the curves”; §3.3 (choice of partition).
