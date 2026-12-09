# The modal grid-label formula τ₂

In the basic unimodal language, take distinct propositional letters `$P_{ij},A_{ij},B_{ij},E^k_{ij},F_{ij},G^\ell_{ij}$` with `$i,j,k\in\{0,1,2\}$` and `$\ell\in\{0,1,2,3,4,5\}$`. Write `$i^+=(i+1)\bmod 3$` and `$j^+=(j+1)\bmod 3$`. For a list of letters `$Q_1,\ldots,Q_r$`, the clause that `$P$` is followed by these letters is

$$
P\to\left(\bigwedge_{a=1}^r\Diamond Q_a\ \wedge\ \Box\bigvee_{a=1}^r Q_a\right).
$$

The formula `$\tau_2$` is the formula `$\tau_1$` of the same source, the conjunction of the following clauses:

1. Exactly one of the listed grid letters holds, expressed by their disjunction and the negation of the conjunction of each ordered pair of distinct letters.
2. `$P_{ij}$` is followed by `$P_{i^+j},P_{ij^+},A_{ij}$` for every `$i,j$`.
3. `$A_{ij}$` is followed by `$P_{i^+j^+},F_{ij},E^0_{ij},E^1_{ij},E^2_{ij}$` for every `$i,j$`.
4. `$E^k_{ij}$` is followed by `$A_{ij}$` for every `$i,j,k$`.
5. `$F_{ij}$` is followed by `$B_{ij}$`, and `$G^k_{ij}$` is followed by `$B_{ij}$` for every `$i,j,k$` with `$k\in\{0,1,2\}$`, the range in clause (v) of §4.3.
6. `$B_{ij}$` implies `$\Diamond P_{i^+j^+}\wedge\bigwedge_{\ell=0}^5\Diamond G^\ell_{ij}$` for every `$i,j$`, with no restriction in this clause on its other successors.

Here the Boolean connectives and `$\Diamond=\neg\Box\neg$` are abbreviations in the linked syntax.

## Expansion

Statement prerequisites:

- [Modal formulas](../../kripke-semantics/formula.md)
- [Disjunction of modal formulas](../../kripke-semantics/or.md)
- [Conjunction](../../kripke-semantics/and.md)
- [The possibility operator](../../kripke-semantics/dia.md)
- [Negation of modal formulas](../../kripke-semantics/neg.md)

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §3 (p. 145, “followed by”), §4.3 (p. 148, clauses (i)–(vi) of $\tau_1$), and §5.2 (p. 150, $\tau_2=\tau_1$).
