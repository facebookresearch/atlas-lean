# Total-correctness frame rule for the heap language

For the heap language with integer values and nondeterministic allocation, the frame rule with the side condition that the frame is independent of the variables the command modifies is sound for total correctness: termination monotonicity carries must-termination from the small heap to the framed one.

For a set $X$ of variables let $\forall X.\, p = \{(s, h) : (s[s_X], h) \in p \text{ for all } s_X : X \to \mathbb{Z}\}$, and let $X \# p$ mean $p = \forall X.\, p$; let $\mathrm{Modifies}(C)$ be the set of variables assigned in $C$. Call $\{p\}\, C\, \{q\}$ true for total correctness if from every $(s, h) \in p$ the configuration $C, s, h$ must terminate normally, that is, it is safe and has no infinite execution, and every terminal state reached satisfies $q$. Then for every command $C$ of the heap language of [heap-language commands are safety monotone, termination monotone and framing](heap-language-commands-satisfy-locality.md) and all predicates $p, q, r$ with $\mathrm{Modifies}(C) \# r$, if $\{p\}\, C\, \{q\}$ is true for total correctness, so is $\{p \ast r\}\, C\, \{q \ast r\}$.

## Depends on


- [Heap-language commands are safety monotone, termination monotone and framing](heap-language-commands-satisfy-locality.md)
- [Safety monotonicity and the frame property](safety-monotonicity-and-the-frame-property.md)
- [Small-step semantics of the integer heap language](integer-heap-language-step-semantics.md)

## Proof depends on

- [Heap-language commands are safety monotone, termination monotone and framing](heap-language-commands-satisfy-locality.md)

## Expansion

The [small-step semantics of the integer heap language](integer-heap-language-step-semantics.md) defines the transitions for the language used here and in the [command-locality theorem](heap-language-commands-satisfy-locality.md). The remaining proof prerequisite is variable locality: if a finite execution of $C$ from $(s,h)$ ends normally at $(s',h')$, then $s'(x)=s(x)$ for every $x\notin\mathrm{Modifies}(C)$. The proof of Theorem 1 invokes this property without deriving it from the transition rules.

Given $(s,h_0)\in p$ and $(s,h_1)\in r$ on disjoint heaps, termination monotonicity transfers normal must-termination from $h_0$ to $h_0\ast h_1$. For each terminal outcome $(s',h)$ on the combined heap, the frame property gives a terminal execution on $h_0$ with outcome $(s',h'_0)$ and $h=h'_0\ast h_1$. The premise gives $(s',h'_0)\in q$, while variable locality and $\mathrm{Modifies}(C)\mathbin{\#}r$ give $(s',h_1)\in r$. Thus $(s',h)\in q\ast r$.

Theorem 1 also proves the fault-avoiding partial-correctness version for this language, using safety monotonicity in place of termination monotonicity. The existing [frame rule](../../separation-logic/frame.md) is the partial-correctness counterpart for a language with natural-number heap values, not the total-correctness rule for this language with integer values and nondeterministic allocation. The [equivalence between frame-rule soundness and operational locality](frame-rule-soundness-and-operational-locality.md) is the abstract, variable-free counterpart.

## Sources

- H. Yang and P. O'Hearn, "A semantic basis for local reasoning", *Foundations of Software Science and Computation Structures (FoSSaCS 2002)*, LNCS 2303, Springer, 2002, pp. 402–416, <https://doi.org/10.1007/3-540-45931-6_28>, author copy <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/basis.pdf>, Section 3 (total correctness, $\forall X.\, p$, $X \# p$ and the semantic frame rule) and Section 4, Theorem 1 and the total-correctness sentence of its proof.
