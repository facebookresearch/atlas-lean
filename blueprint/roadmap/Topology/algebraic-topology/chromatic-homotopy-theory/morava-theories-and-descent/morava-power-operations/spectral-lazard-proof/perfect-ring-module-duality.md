# Perfect module duality computes mapping spectra

Let $R$ be a commutative ring spectrum, $C\in\operatorname{Perf}(R)$, and $N\in\operatorname{Mod}_R$. Put $D_RC=\operatorname{Map}_R(C,R)$. Evaluation induces a natural equivalence of $R$-module spectra

$$
D_RC\otimes_RN\longrightarrow\operatorname{Map}_R(C,N).
$$

The dual $D_RC$ is perfect. The tensor product and mapping spectrum are derived $R$-linear constructions.

## Proof sketch

For $C=\Sigma^dR$, the comparison is the suspension-shift equivalence. Exactness of tensor products and mapping spectra makes the comparison invariant under each finite cofiber construction. It is also invariant under retracts. This proves the comparison for perfect $C$. The same finite-cell induction proves that the dual is perfect, and duality preserves retracts. Commutativity identifies the left and right module structures used in the relative tensor.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)

## Expansion

Construct the relative tensor and mapping spectra in the stable module model, and prove their exactness and compatibility with finite cofiber constructions and retracts. These are derived module-spectrum constructions.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1)⇒(2), pp.2072–2073, duality equivalence proved by finite-cell induction.
