# Majority and NC1 reduce to MCSP in AC0

Majority is computed by polynomial-size non-uniform $\mathrm{AC}^0$ circuits with MCSP oracle gates, and so is all of $\mathrm{NC}^1$. Hence either $\mathrm{NEXP}\not\subseteq\mathrm{P/poly}$ or MCSP is not in $\mathrm{ACC}^0$.

**Theorem (Golovnev–Ilango–Impagliazzo–Kabanets–Kolokolova–Tal).** All circuit classes below are non-uniform. In particular $\mathrm{NC}^1$ is the class of functions computed by polynomial-size formulas, with no uniformity condition; the levels of the linked NC page are log-space uniform, so that page gives the notation only, not the class used here.

1. $\mathrm{MAJ}\in(\mathrm{AC}^0)^{\mathrm{MCSP}}$.
2. $\mathrm{NC}^1\subseteq(\mathrm{AC}^0)^{\mathrm{MCSP}}$.
3. If $\mathcal{C}\subseteq\mathrm{P/poly}$ has a complete problem under $\mathrm{TC}^0$-computable reductions that is random self-reducible via a $\mathrm{TC}^0$-computable reduction, then $\mathcal{C}\subseteq(\mathrm{AC}^0)^{\mathrm{MCSP}}$; in particular $\mathrm{GapL}\subseteq(\mathrm{AC}^0)^{\mathrm{MCSP}}$.
4. If $\mathrm{EXP}\subseteq\mathrm{P/poly}$ then $\mathrm{EXP}\subseteq(\mathrm{AC}^0)^{\mathrm{MCSP}}$; consequently, if $\mathrm{SAT}\notin(\mathrm{AC}^0)^{\mathrm{MCSP}}$ then $\mathrm{EXP}\not\subseteq\mathrm{P/poly}$.
5. Either $\mathrm{NEXP}\not\subseteq\mathrm{P/poly}$, or $\mathrm{MCSP}\notin\mathrm{ACC}^0$.

## Expansion

The proof of the $\mathrm{AC}^0[p]$ lower bound shows that MCSP with a fixed threshold solves a coin problem with bias $\varepsilon=\Theta(N^{-0.49})$. By a known reduction quoted as Theorem 2.5, any oracle that solves the $\varepsilon$-coin problem with constant advantage gives non-uniform $\mathrm{AC}^0$ circuits of size $\mathrm{poly}(n/\varepsilon)$ with oracle gates for majority on $1/\varepsilon$ bits. Combined with $\mathrm{NC}^1\subseteq(\mathrm{TC}^0)^{\mathrm{MCSP}}$ this gives item 2. For item 5, $\mathrm{NEXP}\subseteq\mathrm{P/poly}$ gives $\mathrm{NEXP}=\mathrm{EXP}$ by the easy witness lemma, so item 4 and $\mathrm{MCSP}\in\mathrm{ACC}^0$ would put NEXP in $\mathrm{ACC}^0$, contradicting Williams's theorem.


Known unstated proof prerequisites needed before this node is ready for formalization:

- Shaltiel–Viola reduction from Majority to the coin problem in AC0 (Golovnev et al. Theorem 2.5)
- Oliveira–Santhanam inclusion $\mathrm{NC}^1 \subseteq (\mathrm{TC}^0)^{\mathrm{MCSP}}$ (Golovnev et al., before Corollary 5.2)
- Every function in $\mathrm{P/poly}$ agrees on all but an inverse-polynomial fraction of inputs with a polynomial-size non-uniform $(\mathrm{TC}^0)^{\mathrm{MCSP}}$ circuit (Carmosino–Impagliazzo–Kabanets–Kolokolova, CCC 2016, used in the proof of Golovnev et al. Theorem 5.3)
- Determinant is complete for $\mathrm{GapL}$ under $\mathrm{AC}^0$ reductions (Golovnev et al., before Corollary 5.4, citing Allender's survey "Arithmetic Circuits and Counting Complexity Classes")
- Determinant has a random self-reduction computable in $\mathrm{TC}^0$, as Theorem 5.3 requires (used without statement or citation in Golovnev et al. Corollary 5.4)
- An $\mathrm{EXP}$-complete language that is random-self-reducible via a $\mathrm{TC}^0$-computable reduction, from the $\mathrm{TC}^0$-computable locally list-decodable binary codes of Goldwasser–Gutfreund–Healy–Kaufman–Rothblum, STOC 2007 (Golovnev et al., proof of Theorem 5.5)

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [AC0](../../../time-and-space-classes/time-and-space-complexity-classes/part-01/ac0.md)
- [ACC0](../../../time-and-space-classes/time-and-space-complexity-classes/part-01/acc0.md)
- [Majority](../../../time-and-space-classes/time-and-space-complexity-classes/part-04/majority-dec.md)
- [NC](../../../time-and-space-classes/time-and-space-complexity-classes/part-04/nc.md)
- [The complexity class NEXP](../../../time-and-space-classes/time-and-space-complexity-classes/part-04/nexp.md)
- [The class EXP](../../../time-and-space-classes/time-and-space-complexity-classes/part-02/exp.md)
- [Polynomial time with polynomial advice](../../../time-and-space-classes/time-and-space-complexity-classes/part-05/ppoly.md)

## Proof depends on

- [MCSP is not in AC0(p)](mcsp-is-not-in-ac0-p.md)
- [Williams: NEXP is not in ACC0](../../../../circuit-and-algebraic-complexity/circuit-lower-bounds-and-algorithmic-method/algorithmic-method-nqp-and-almost-everywhere-bounds/williams-nexp-not-in-acc0.md)
- [Impagliazzo–Kabanets–Wigderson easy witness lemma for NEXP](../../../../circuit-and-algebraic-complexity/circuit-lower-bounds-and-algorithmic-method/algorithmic-method-nqp-and-almost-everywhere-bounds/easy-witness-ikw.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *International Colloquium on Automata, Languages, and Programming (ICALP)*, 2019, https://doi.org/10.4230/LIPIcs.ICALP.2019.66 (Corollaries 5.1, 5.2, 5.4, 5.6 and 5.7, Theorems 2.5, 5.3 and 5.5).
