# A one-sided timeout for Grover search

Let $N=2^n$ for a nonnegative integer $n$. Given bit-query access to an arbitrary string
$x\in\{0,1\}^N$, with no promise that any bit is $1$, there is a quantum search procedure
that uses at most $O(\sqrt N)$ queries in the worst case. It either returns an index $i$
verified to satisfy $x_i=1$, or reports “no marked index.” If all bits are zero, it always
reports “no marked index.” If any bit is one, it returns a marked index with probability
at least $2/3$; only the report of absence can be wrong.

## Depends on

- [Bit oracle](../../quantum-query-lower-bounds/bit-oracle.md)

## Proof depends on

- [Grover search without knowing the marked count](unknown-count.md)
- [Markov's inequality](../../../../Probability/laws-of-large-numbers/classical-inequalities-and-limit-theorems/markov-abs-pow.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §7.2, p. 56: the unknown-count search, verification of measured candidates, and the three-times-expectation cutoff with success probability at least $2/3$ for a positive lower bound on the marked count.
- M. Boyer, G. Brassard, P. Høyer and A. Tapp, “Tight bounds on quantum searching,” *Fortschritte der Physik* **46** (1998), 493–505; [arXiv:quant-ph/9605034v1](https://arxiv.org/pdf/quant-ph/9605034v1), §4, the timeout for zero solutions following the proof of Theorem 3.
