# Injectivity at the start of the cohomology sequence

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. The map $H^0(X,A;G)\xrightarrow{j^*}H^0(X;G)$ is injective, giving the initial zero term of the cohomology sequence.

## Proof sketch

In degree zero cohomology is the kernel of outgoing d, without any nonzero incoming boundaries. If a relative cocycle maps to zero in H0 absolute, its ambient cochain image is zero; degreewise injectivity of j^* forces it to be zero.

## Depends on

- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [Native cochain cohomology as cocycles modulo coboundaries](../contravariant-cochain-model/native-cochain-cohomology-cocycle-quotient.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
