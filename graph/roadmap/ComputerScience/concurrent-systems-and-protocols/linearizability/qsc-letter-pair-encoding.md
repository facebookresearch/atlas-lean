# Encoding letters by process-tagged operation pairs

Let $\Gamma$ be a finite alphabet. For each $a\in\Gamma$ and $p\in\{1,2\}$, take an invocation symbol $i_{p,a}$ and its matching response symbol $r_{p,a}$, both owned by process $p$. All symbols are distinct across the choices of process, letter, and invocation or response. Define $E_p$ on finite words over $\Gamma$ by replacing each letter $a$, in order, with $i_{p,a}r_{p,a}$; the empty word is sent to the empty word.

## Depends on

None.

## Proof depends on

None.

## Sources

- Brijesh Dongol and Robert M. Hierons, "Decidability and complexity for quiescent consistency and its variations", Information and Computation 257 (2017), 1–21, doi:10.1016/j.ic.2017.09.012; arXiv:1511.08447v1, Section 8.1, definition of the letter-pair encoding, pp. 20–21.
