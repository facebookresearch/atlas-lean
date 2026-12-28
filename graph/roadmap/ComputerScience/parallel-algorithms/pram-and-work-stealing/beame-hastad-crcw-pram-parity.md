# Beame–Håstad theorem: $\Omega(\log n / \log \log n)$ time lower bound for Parity on CRCW PRAM

Even on the strongest Priority Concurrent-Read Concurrent-Write (CRCW) PRAM with unbounded word size, unbounded memory, and any polynomial (or quasipolynomial) number of processors, computing Parity or Majority requires $\Omega(\log n / \log \log n)$ parallel time.

**Theorem (Beame and Håstad, 1989).** For every fixed constant $c > 0$, every deterministic Priority CRCW PRAM with $P(n) \le 2^{(\log n)^c}$ processors (in particular, any polynomial number of processors $P(n) = n^{O(1)}$) and arbitrary local computation, word size, and shared memory that computes the $n$-bit Parity function $\oplus_n$ (or the $n$-bit Majority function $\mathrm{MAJ}_n$) requires worst-case parallel time

$$
T(n) = \Omega\!\left(\frac{\log n}{\log \log n}\right)
$$

(more generally, $T(n) = \Omega(\log n / \log \log P(n))$ for $P(n) \ge n$).

## Depends on

- [Parity function](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/parity-function.md)
- [The majority language](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/majority-dec.md)
- [Priority CRCW step function](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw.md)

## Proof depends on

- [Håstad's switching lemma](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/hastad-s-switching-lemma.md)
- [Parity is not in AC0](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)

## Expansion

Formalize the Beame–Håstad simulation of a $T$-step Priority CRCW PRAM with $P$ processors by a sequence of decision trees (one per processor state and one per memory cell at each step $t = 0, 1, \dots, T$) under random restrictions $\rho$. Using Håstad's Switching Lemma ([Håstad switching lemma](../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/hastad-s-switching-lemma.md)) inductively at each step $t$: show that if every processor and memory cell at step $t - 1$ is computed by a small-depth decision tree (depth $\le d$), then after applying a random restriction leaving a $p$-fraction of variables unset, the read-address and write-resolution functions at step $t$ (encoded as CNFs/DNFs of width $\le d$) collapse back to decision trees of depth $\le d$ with high probability across all $P$ processors and active cells. After $T$ rounds, if $T = o(\log n / \log \log P)$, choose the restriction probabilities so that strictly more than $d$ unset variables survive while the output cell has collapsed to a decision tree of depth at most $d$. For Parity, every surviving unset bit changes the output whenever the remaining surviving bits are fixed, so no decision tree of depth $\le d$ can compute Parity on $> d$ surviving variables—a contradiction. For Majority, show separately (Beame and Håstad, 1989, Section 4) that a random restriction can be chosen (or balanced by fixing extra $0$s or $1$s) with equal numbers of fixed $0$s and $1$s while still leaving strictly more than $d$ unset variables, so the restricted function is Majority on $> d$ variables (which also requires decision-tree depth $> d$ to determine whether at least half of the remaining bits are $1$).

## Sources

- P. Beame and J. Håstad, "Optimal bounds for decision problems on the CRCW PRAM", *Journal of the ACM* 36(3) (1989), 643–670, Sections 3–4 (conference version: *STOC 1987*, 83–93).
