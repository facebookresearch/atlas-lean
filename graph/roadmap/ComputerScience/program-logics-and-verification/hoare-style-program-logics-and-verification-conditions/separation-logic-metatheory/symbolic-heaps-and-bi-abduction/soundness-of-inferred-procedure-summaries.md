# Soundness of inferred procedure summaries

Let $G$ be a control-flow graph with procedure summaries as in Definition 4.1. Treat its free variables as parameters. Write $T_G\in\mathrm{ConcreteProcs}$ for the sequential interpretation assumed in §4.4. For each edge the semantics uses the greatest state transformer satisfying the associated Hoare triples, in the setting of local actions.

Take $x_1,\ldots,x_n$ covering all free variables of $G$, with fresh logical variables $X_1,\ldots,X_n$ recording their initial values. Use the singleton seed

$$S=\left\{\left(\bigwedge_{i=1}^n (x_i=X_i)\right)\land\mathrm{emp}\right\}.$$

The empty conjunction here denotes true. Suppose $\mathrm{InferSpecs}(S)$ terminates with summary $D$. Assume that framing and variable adaptation are sound at every call in both passes. In particular, for $x:=f(\vec e)$, any occurrence of $x$ in an instantiating expression denotes its pre-call value, saved in the fresh variable $Z$, not the result of the call.

**Theorem 4.14** gives two conclusions:

1. For every stack $s$ and heap $h$, the concretization bounds the procedure's behaviour in the order on sets of outcomes with fault at the top:

    $$T_G(s)(h)\sqsubseteq\gamma(D)(s)(h).$$

2. For each $(P,\{Q_1,\ldots,Q_k\})\in D$ the following triple is valid:

    $$\{P\}\ G\ \left\{\bigvee_{i=1}^k Q_i\right\}.$$

    For each assignment to the logical variables, execution from a state satisfying $P$ must avoid memory faults, and every terminating outcome must satisfy the disjunction under that same assignment. Termination of the program is not required. On this page the empty disjunction denotes false.

For $D=\varnothing$ the bound is $\top$ everywhere and the second assertion ranges over no pairs.

## Depends on

- [Control-flow graphs with procedure summaries](control-flow-graphs-with-procedure-summaries.md)
- [Abstraction of symbolic heaps for procedure analysis](abstraction-for-procedure-analysis.md)
- [Concretization of procedure summaries](concretization-of-procedure-summaries.md)
- [Specification inference by forward re-execution](specification-inference-by-forward-re-execution.md)
- [Local actions](../abstract-separation-logic/local-actions.md)
- [The best local action of a specification](../abstract-separation-logic/best-local-action.md)

## Proof depends on

- [Soundness of abstract separation logic](../abstract-separation-logic/soundness-of-abstract-separation-logic.md)

## Expansion

The authors give an informal statement and proof sketch. Spell out how the sequential graph interpretation handles edge summaries and return assignments. Relate successful call adaptation to a valid triple for the call, and the reached sets of the forward pass to the disjunction and loop rules. The abstract rules alone do not specify the graph interpretation or the call adaptation.

Keep the termination hypothesis explicit when treating cycles. In Algorithms 4 and 6 (pp. 41 and 53), the test on line 4 guards insertion into the reached set, not the loop over outgoing edges.

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, Definition 4.1, p. 39 (program), §4.2.1, p. 40 (seed), Algorithms 4 and 6, pp. 41 and 53 (worklist tests), §4.4, pp. 54–56, including footnote 11, Theorem 4.14(1)–(2) and the following paragraph (assumed semantics, both conclusions and proof sketch).
- C. Calcagno, P. W. O'Hearn and H. Yang, [*Local Action and Abstract Separation Logic*](https://www.cs.ox.ac.uk/people/hongseok.yang/paper/asl-short.pdf), authors' copy of the LICS 2007 paper, §3, Definitions 5, 6, 8 and 10 and Lemmas 9 and 11, p. 4 (fault, triples and greatest local actions), §5, Figure 2 and Theorem 16, p. 6 (soundness of the abstract rules only).
- Published edition of the first paper: [*Journal of the ACM* 58(6), 2011](https://doi.org/10.1145/2049697.2049700) (not read; unverified).
