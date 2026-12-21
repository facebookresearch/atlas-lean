# The comparison language's closure detects unequal projections

Let $\Gamma$ be a finite alphabet, and use the process-tagged pair encodings $E_1,E_2$. Let $C$ be the language formed by first concatenating zero or more blocks $E_1(a)E_2(a)$, with $a\in\Gamma$ chosen independently for each block, and then appending one of the following tails:

- $E_1(a)E_2(b)$ for distinct $a,b\in\Gamma$, followed by any finite concatenation, possibly empty, of blocks $E_p(c)$ with $p\in\{1,2\}$ and $c\in\Gamma$;
- $E_1(u)$ for a nonempty finite word $u$ over $\Gamma$;
- $E_2(v)$ for a nonempty finite word $v$ over $\Gamma$.

For a finite word $w$ over the encoding's event alphabet, write $\pi_p(w)$ for its subsequence of events owned by $p$, in their original order. Then $w\in\operatorname{Cl}_R(C)$ if and only if there are distinct finite words $u,v$ over $\Gamma$ with $\pi_1(w)=E_1(u)$ and $\pi_2(w)=E_2(v)$. No wrapper or quiescence marker occurs in $C$.

## Depends on

- [Commutation closure for quiescent sequential consistency](qsc-commutation-closure.md)
- [Encoding letters by process-tagged operation pairs](qsc-letter-pair-encoding.md)

## Proof depends on

None.

## Sources

- Brijesh Dongol and Robert M. Hierons, "Decidability and complexity for quiescent consistency and its variations", Information and Computation 257 (2017), 1–21, doi:10.1016/j.ic.2017.09.012; arXiv:1511.08447v1, Section 8.1, comparison automaton construction preceding Lemma 14, p. 21.
