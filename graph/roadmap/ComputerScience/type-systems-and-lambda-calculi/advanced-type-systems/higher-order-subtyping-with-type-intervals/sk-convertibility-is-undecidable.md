# SK convertibility is undecidable

**Theorem.** There is no algorithm that halts on every pair $(s,t)$ of finite pure SK terms and answers yes exactly when $s=_{\mathrm{SK}}t$. Here $=_{\mathrm{SK}}$ is convertibility by the S and K equations in either direction and in arbitrary application contexts. The terms have no free variables or extra constants.

## Depends on

- [The extended SK order is conservative on pure terms](extended-sk-order-is-conservative.md), for pure terms and their convertibility relation
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for the decision problem

## Proof depends on

- [The extended SK order is conservative on pure terms](extended-sk-order-is-conservative.md), whose parallel-reduction join separates the distinct normal forms $S$ and $K$
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for running an assumed decider on effectively constructed inputs

## Proof sketch

The source states both Turing completeness and undecidability in §6. Here is a diagonal argument deriving the latter from the former. Use the Boolean case of SK's computational completeness: a total computable Boolean function of a natural number can be computed by a closed SK term on an effective numeral encoding $n\mapsto\bar n$. Use Boolean selectors $T=K$ and $F=K\,(S\,K\,K)$ for true and false, respectively. Thus $T\,a\,b$ contracts to $a$ and $F\,a\,b$ contracts to $b$ for any pure terms $a,b$.

Suppose $D(s,t)$ is a total Boolean decider for convertibility, with $1$ meaning yes. Fix a computable enumeration $e_0,e_1,\ldots$ of all pure SK terms, for example by size and then by a fixed order within each size. The Boolean function

$$
g(n)=1-D((e_n\,\bar n)\,S\,K,S)
$$

is total and computable. Let $G$ compute it on the numeral encoding, so $G\,\bar n$ is convertible to $T$ when $g(n)=1$ and to $F$ when $g(n)=0$. Choose $m$ with $e_m=G$. By application congruence and the selector equations, $(e_m\,\bar m)\,S\,K$ is convertible to $S$ when $g(m)=1$ and to $K$ when $g(m)=0$. Since $S$ and $K$ are distinct pure normal forms, the decider must answer $g(m)$ on this comparison with $S$. The definition of $g$ gives the opposite answer, a contradiction.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, *A Theory of Higher-Order Subtyping with Type Intervals*, 2021, [published article](https://doi.org/10.1145/3473574); [extended version](https://arxiv.org/pdf/2107.01883v1), §6, opening paragraph, p. 24, states the SK syntax and equations, Turing completeness, and undecidability of convertibility; p. 25, step (4), supplies the parallel-reduction join used to distinguish the two pure normal forms.
- Used in the proof: [Turing completeness of SK](https://arxiv.org/pdf/2107.01883v1#page=24), the computational premise stated in §6
