# Syndromes of low-weight vectors are distinct

Let $C \subseteq \mathbb F_2^n$ be a binary linear code whose nonzero codewords all have Hamming weight at least $2t+1$, and let $H$ be a matrix over $\mathbb F_2$ with $n$ columns whose kernel $\{x : Hx^{\mathsf T} = 0\}$ is $C$. Then the map $e \mapsto He^{\mathsf T}$ is injective on the vectors of Hamming weight at most $t$, in particular on $W_{n,t} = \{e : \mathrm{wt}_H(e) = t\}$.

For the [Classic McEliece key encapsulation mechanism](classic-mceliece-kem.md), $H = [I_r \mid T]$ is a parity-check matrix of the binary Goppa code $\Gamma(L, g)$ with an irreducible Goppa polynomial of degree $t$, whose [minimum distance is at least $2t+1$](binary-goppa-minimum-distance.md). So its encryption map $e \mapsto [I_r \mid T]e^{\mathsf T}$ is injective on $W_{n,t}$.

## Depends on

- [Classic McEliece key encapsulation mechanism](classic-mceliece-kem.md)
- [Code with a given parity-check matrix](../../../../../../InformationTheory/error-correcting-codes/linear-codes/of-parity-check.md)
- [Binary Goppa codes](binary-goppa-codes.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)

## Proof depends on

- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)

## Expansion

A good expansion separates the general statement on codes from its application to the systematic Goppa parity-check matrix.

## Related topics

- [IND-CCA2 security of Classic McEliece in the ROM and QROM](classic-mceliece-ind-cca-security.md)
- [Syndrome table correct up to a radius](../../../../../../InformationTheory/error-correcting-codes/linear-codes/is-syndrome-table.md), which remarks that for $2t<d$ each coset holds at most one word of weight at most $t$

## Sources

- The application to Classic McEliece and the proof given with this page are derived here.
