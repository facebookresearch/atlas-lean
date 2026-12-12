# Grover search without knowing the marked count

Let $N=2^n$ for a nonnegative integer $n$ and $x\in\{0,1\}^N$. The number $t$ of indices
with $x_i=1$ is not given. Use the bit oracle $|i,b\rangle\mapsto|i,b\mathbin{\oplus}x_i\rangle$
both to implement a phase query in a Grover iteration and to test a measured index.

Fix $1<c<2$. In round $\ell=1,2,\ldots$, set $M_\ell=\lceil c^\ell\rceil$. First measure
a fresh uniform superposition in the computational basis and test the resulting index.
If it is not marked, prepare the uniform state again, choose $j$ uniformly from
$\{1,\ldots,M_\ell\}$, perform $j$ Grover iterations, measure, and test that index.
Return the first index that passes a test; if neither test succeeds, start the next round.

For $1\le t\le N$ this procedure returns a marked index with an expected
$O(\sqrt{N/t})$ bit-oracle queries, counting both the iterations and the tests.
If $t=0$, the procedure without a time limit runs forever.

## Depends on

- [The one-query Grover iterate](one-query-iterate.md)
- [Uniform amplitude vector](../uniform-amplitude.md)
- [Bit oracle](../../quantum-query-lower-bounds/bit-oracle.md)

## Proof depends on

- [Phase kickback](../../quantum-query-lower-bounds/bit-oracle-mul-vec-minus.md) (one bit query for a phase query)
- [Amplitude amplification](../../amplitude-amplification.md) (the randomized search schedule)

## Sources

- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation,” *Contemporary Mathematics* **305** (2002), 53–74; [arXiv:quant-ph/0005055v1](https://arxiv.org/pdf/quant-ph/0005055v1), §2, Theorem 3 and algorithm QSearch (both trials, the range of $j$ and nontermination for $a=0$).
- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §2.4, pp. 17–18 (bit and phase queries), §7.2, p. 56 (expected queries when $t$ is unknown), and §7.3, p. 57 (uniform preparation has success probability $t/N$).
