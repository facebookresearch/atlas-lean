# The reversed run language of a lossy counter machine

Let $M$ be a lossy counter machine with control states $Q$, $n$ counters, and a designated state $\ell_0\in Q$. Use the state names as alphabet symbols and choose pairwise distinct symbols $z_1,\ldots,z_n$ outside $Q$. Set $\Sigma=Q\cup\{z_1,\ldots,z_n\}$ and encode $(q,(x_1,\ldots,x_n))$ as $qz_1^{x_1}\cdots z_n^{x_n}$, where exponent zero gives the empty word. The reversed run language $L_{M,\ell_0}\subseteq\Sigma^*$ consists of the words obtained by concatenating the configuration encodings of a finite run from $(\ell_0,(0,\ldots,0))$ in chronological order and then reversing the entire resulting word letter by letter.

## Depends on

- [Lossy counter machines with simultaneous operations](simultaneous-op-lossy-counter-machine.md)

## Proof depends on

None.

## Sources

- Wojciech Czerwiński and Łukasz Orlikowski, "Languages of Boundedly-Ambiguous Vector Addition Systems with States", CONCUR 2025, doi:10.4230/LIPIcs.CONCUR.2025.13, arXiv:2504.07669v2, Section 5, run encoding before Claim 22, p. 13:13.
