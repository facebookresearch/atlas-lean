# Beame–Håstad theorem: Ω(log n / log log n) Priority CRCW PRAM lower bound for Parity

Even on the strongest Priority concurrent-read concurrent-write (CRCW) PRAM with polynomially many processors and unbounded word size, computing $n$-bit Parity or Majority requires $\Omega(\log n / \log \log n)$ parallel steps.

**Theorem (Beame and Håstad, 1989).** Let $M$ be any Priority CRCW PRAM with $P(n) \le 2^{(\log n)^c}$ processors (in particular, any polynomial number of processors $P(n) = n^{O(1)}$), unlimited shared memory cells of arbitrary word size, and arbitrary instruction sets. If $M$ computes the $n$-variable Parity function $\oplus_n$ or the $n$-variable Majority function $\mathrm{MAJ}_n$, then its worst-case running time $T(n)$ satisfies

$$
T(n) = \Omega\!\left(\frac{\log n}{\log \log n}\right).
$$

More generally, any Priority CRCW PRAM computing Parity in $T$ steps requires $P \ge 2^{\Omega(n^{1/T})}$ processors, matching the upper bound up to constant factors in $T$.

## Depends on

- [CRCW-Common legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/common-legal.md)
- [Constant-time OR and maximum on a common CRCW PRAM](../pram-and-work-stealing/constant-time-or-and-maximum-on-a-common-crcw.md)

## Proof depends on

- [Håstad's switching lemma](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-ac0-circuits/hastad-s-switching-lemma.md)
- [Parity is not in AC0](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)

## Expansion

Formalize the idealized Priority CRCW PRAM model (on simultaneous writes to cell $c$, the lowest-indexed processor wins) and its simulation by shallow decision-tree / $\mathsf{AC}^0$-like circuits under random restrictions. Prove the Beame–Håstad step-by-step random-restriction theorem: inductively maintain at step $t$ that under a random restriction $\rho_t$, every processor state and every memory cell content is determined by a shallow decision tree of depth $d_t$; apply Håstad's Switching Lemma at step $t + 1$ to convert the priority-resolution DNF (over all $P$ processors competing to write to cell $c$) into a shallow decision tree of depth $d_{t+1}$ while keeping enough live variables after $T = o(\log n / \log\log n)$ steps, contradicting the non-constancy of Parity/Majority under every restriction leaving at least one live variable.

## Sources

- P. Beame and J. Håstad, "Optimal bounds for decision problems on the CRCW PRAM", *Journal of the ACM* 36(3) (1989), 643–670 (conference version: *STOC 1987*, 83–93).
