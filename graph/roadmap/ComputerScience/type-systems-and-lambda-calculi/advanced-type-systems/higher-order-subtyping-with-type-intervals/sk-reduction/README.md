# Undecidability of subtyping via SK convertibility

Stucki and Giarrusso encode a closed SK term as a type in one fixed context of $F^\omega_{\cdot\cdot}$. Their Theorem 6.1 identifies SK convertibility with **one direction** of subtyping at the kind of proper types. The undecidability of convertibility then rules out a decision procedure for declarative subtyping.

## The source problem

- [Closed SK terms](closed-sk-terms.md)
- [Convertibility of closed SK terms](sk-convertibility.md)
- [Undecidability of SK convertibility](sk-convertibility-undecidable.md)

## The reduction

- [The interval context for the SK equations](interval-context.md)
- [Encoding closed SK terms as types](term-encoding.md)
- [Completeness of canonical subtyping](canonical-completeness.md)
- [Subtyping of SK encodings characterizes convertibility](subtyping-iff-convertibility.md)
- [Undecidability of declarative subtyping with type intervals](subtyping-undecidable.md)

In §6 the authors use bound projection to read each SK equation in both directions from the interval witnesses. The converse is harder: intermediate types in a subtyping derivation need not encode SK terms. The authors pass to canonical subtyping and then to a reduced system, retaining the rules for $\bot$ and $\top$. They decode reduced derivations into an order on SK terms extended by those two symbols. Two parallel reductions let them recover ordinary convertibility when both endpoints are pure SK terms. They identify `FOmegaInt.Undecidable` as the Agda module for the theorem.

The context used in the reduction does not require evidence that each lower bound is already below its upper bound. In §2.2 the authors suggest that subtyping would likely remain undecidable if bounds had to be consistent, because of the strong subtyping rule for universals. They do not assert this variant in Theorem 6.1.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §2.2 and §6, especially Theorem 6.1 and the four steps on p. 69:25. The [extended version](https://arxiv.org/abs/2107.01883v1), Appendix A.4, lists the mechanization modules.
- Simon Castellan, Pierre Clairambault and Peter Dybjer, [“Undecidability of Equality in the Free Locally Cartesian Closed Category”](https://doi.org/10.4230/LIPIcs.TLCA.2015.138), TLCA 2015, §2, p. 140, for the earlier use of closed combinatory terms in an undecidability reduction.
