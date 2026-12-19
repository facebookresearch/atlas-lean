# Lachish: an $O(\log\log \mathrm{rank})$-competitive matroid secretary algorithm

Lachish gave an algorithm for the matroid secretary problem on a matroid of rank $\rho$, with elements arriving in uniformly random order and only revealed elements accessible to the independence oracle, which with constant probability obtains a $1/O(\max\{1, \log\log \max\{2, \rho\}\})$ fraction of the optimum, improving the previous $O(\sqrt{\log \rho})$ bound.

**Theorem (Lachish, 2014).** Let $\mathcal{M} = (E, \mathcal{I})$ be a matroid on a finite ground set with rank $\rho \ge 1$, and let $w \colon E \to \mathbb{R}_{\ge 0}$. The elements of $E$ arrive in uniformly random order, each revealing its value $w(e)$ on arrival, and an online algorithm must accept or reject each element irrevocably so that the accepted set stays independent. The algorithm is *known-cardinality*: it knows $|E|$ in advance, knows only the elements revealed so far and their values, and has an oracle that decides, for any subset of the revealed elements, whether it is independent. Let $B^\ast$ be a maximum-weight basis and put $L(\rho) = \max\{1, \log_2 \log_2 \max\{2, \rho\}\}$, which is defined for every $\rho \ge 1$ (the inner maximum avoids $\log_2 0$ at $\rho = 1$) and equals $1$ for $\rho \le 4$. There are an absolute constant $C$ and a known-cardinality online algorithm that, with probability at least an absolute constant $p > 0$, selects an independent set of value at least $w(B^\ast)/(C\,L(\rho))$; in particular its expected value is at least $p\,w(B^\ast)/(C\,L(\rho))$.

## Expansion

The algorithm first observes a random sample of the elements without accepting any, and then uses the values and the span structure of the sampled elements, through contractions and restrictions of the matroid, to decide which later elements to accept; it queries the oracle only on revealed elements. (The source also shows that the algorithm is order-oblivious in its sense; this property is not used in the statement above.) The analysis shows that the resulting loss relative to $w(B^\ast)$ is $O(\log\log\rho)$; this structural analysis is the substance of the source and is recorded below as a prerequisite rather than reconstructed here. The guarded quantity $L(\rho)$ replaces $\log\log\rho$, which vanishes or is negative for small ranks; for bounded rank the statement is a constant-competitive guarantee.

Key unstated prerequisites needed before this node is ready for formalization:

- Matroids, independence oracles restricted to revealed elements, contraction and restriction, and maximum-weight bases.
- The matroid secretary problem in the random-order, known-cardinality model.
- The source's structural analysis of the elements that are not spanned by sampled elements of higher value, which bounds the loss of the algorithm by $O(\log\log\rho)$.

## Depends on

- [Matroid secretary problem](matroid-secretary-problem.md)

## Proof depends on

- [Matroid secretary problem](matroid-secretary-problem.md)

## Sources

- O. Lachish, “O(log log Rank) Competitive Ratio for the Matroid Secretary Problem”, *2014 IEEE 55th Annual Symposium on Foundations of Computer Science* (2014), 326–335, [doi:10.1109/focs.2014.42](https://doi.org/10.1109/focs.2014.42) (main result as stated in the abstract of the full version, arXiv:1403.7343: a known-cardinality, order-oblivious algorithm that with constant probability selects an independent set of value at least the optimum divided by $O(\log\log\rho)$).
