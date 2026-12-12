# A tiling sentence for SAC, SEC and SZAE

Let $(T,H_T,V_T)$ be a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) with $T$ nonempty. The construction of Pareti, Konstantinidis and Mogavero uses a constant $0$ for the origin, a constant for each tile type $t$, the predicate $\mathit{isA}(x,t)$ for its label, and binary predicates $H,V$ for horizontal and vertical steps. Its sentence has the following conditions:

- The origin carries some tile label.
- At each point $x$ labelled $t$, no other tile label holds. Every $H$-successor of $x$ carries some $t'$ with $(t,t')\in H_T$, and every $V$-successor carries some $t'$ with $(t,t')\in V_T$.
- At each such $x$, there is an $H$-successor and a $V$-successor, and the fragment's square condition holds.

Write $HV$ for the path that first takes an $H$-step and then a $V$-step, and $VH$ for the opposite order. For a path $P$, write $xP$ for its set of endpoints. The square conditions at $x$ are:

- **SAC:** $x(HV)\cup x(VH)$ contains at most one point.
- **SEC:** a named relation $D$ satisfies $x(HV)=xD=x(VH)$, and $xD$ contains at most one point.
- **SZAE:** $xD=x(HV)\cup x(VH)$. With auxiliary relations $D_0,D_1,E_0,E_1$, require $xD=xD_0\cup xD_1$ and at least one of $xD_0,xD_1$ to be empty. For $i=0,1$, each $y\in xD_i$ has a $D_{1-i}$-successor. Finally, for each $i$, impose

    $$
    xE_i=\{x\}\cup xD_i\cup xD_i^{-1},\qquad x(E_iE_i)=xE_i.
    $$

Here $xD_i^{-1}$ consists of the $D_i$-predecessors of $x$. These are conditions at labelled points; the sentence does not require every element of an arbitrary model to have a tile label.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)

## Proof depends on

None; this is the construction of the sentence.

## Expansion

Record the target and constraint axioms corresponding to the source's abbreviated tiling sentence. Keep this syntax obligation distinct from the proof that the sentence is satisfiable exactly for tileable instances.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=38), §7.2, proof of Theorem 14, pp. 38–41: the sentence, the tiling and grid constraints, and the SAC, SEC and SZAE cases.
