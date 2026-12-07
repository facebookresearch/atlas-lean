# Yao–Håstad oracle separation of $\mathrm{PH}$ and $\mathrm{PSPACE}$

There exists an oracle $A$ relative to which $\mathrm{PH}^A \subsetneq \mathrm{PSPACE}^A$, proved via the $\mathrm{AC}^0$ Parity lower bound, showing that $\mathrm{PH} = \mathrm{PSPACE}$ cannot be settled by relativizing techniques.

## Statement

There exists a language (oracle) $A \subseteq \{0,1\}^*$ such that the relativized polynomial hierarchy is strictly contained in relativized polynomial space:

$$
\mathrm{PH}^A \subsetneq \mathrm{PSPACE}^A,
$$

witnessed by the parity language $L_{\oplus}(A) = \{1^n : |A \cap \{0,1\}^n| \text{ is odd}\}$, which lies in $\oplus\mathrm{P}^A \subseteq \mathrm{PSPACE}^A$ yet outside $\mathrm{PH}^A$.

## Expansion

Factor the Furst–Saxe–Sipser / Yao / Håstad oracle separation into three steps:

1. *Furst–Saxe–Sipser translation*: show that for a $\Sigma_k^p$-oracle machine $M$ running in time $n^c$, once the oracle bits outside $\{0,1\}^n$ are fixed, the acceptance of $M^A(1^n)$ as a function of the $2^n$ bits of $A \cap \{0,1\}^n$ is computed by a depth-$(k + 1)$ unbounded-fan-in Boolean circuit of size $2^{O(n^c)}$.
2. *Exponential $\mathrm{AC}^0$ lower bound*: invoke Håstad's switching-lemma lower bound $\exp(\Omega(N^{1/(d-1)}))$ on depth-$d$ circuits for $N$-bit Parity with $N = 2^n$, which exceeds $2^{O(n^c)}$ for all sufficiently large $n$.
3. *Stage-by-stage diagonalization*: enumerate all pairs $(M_e, k_e)$ of alternating oracle machines, pick a fresh input length $n_e$ beyond all previously queried lengths, fix the oracle bits outside $\{0,1\}^{n_e}$, build the circuit of step 1 for the acceptance of $M_e^A(1^{n_e})$ as a function of the slice $A \cap \{0,1\}^{n_e}$, and use step 2 to choose a slice on which this circuit disagrees with Parity; set $A \cap \{0,1\}^{n_e}$ to that slice.

## Depends on

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](../relativization-and-oracle-separations/baker-gill-solovay.md)
- [Depth-d circuit size of parity](../../../circuit-and-algebraic-complexity/circuit-lower-bounds-and-algorithmic-method/lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)
- [The polynomial hierarchy is contained in PSPACE](../../time-and-space-classes/polynomial-hierarchy/ph-subset-pspace.md)

## Proof depends on

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](../relativization-and-oracle-separations/baker-gill-solovay.md)
- [Depth-d circuit size of parity](../../../circuit-and-algebraic-complexity/circuit-lower-bounds-and-algorithmic-method/lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)
- [The polynomial hierarchy is contained in PSPACE](../../time-and-space-classes/polynomial-hierarchy/ph-subset-pspace.md)

## Sources

- A. C.-C. Yao, "Separating the polynomial-time hierarchy by oracles", *Proceedings of the 26th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 1–10, 1985, [https://doi.org/10.1109/SFCS.1985.49](https://doi.org/10.1109/SFCS.1985.49).
- J. Håstad, *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987, Chapter 5, [https://mitpress.mit.edu/9780262580861/](https://mitpress.mit.edu/9780262580861/).
