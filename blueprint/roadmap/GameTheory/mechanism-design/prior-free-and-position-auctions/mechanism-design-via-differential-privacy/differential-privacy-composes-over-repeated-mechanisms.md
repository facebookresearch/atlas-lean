# Differential privacy composes over repeated mechanisms

If mechanisms $M_1, \dots, M_k$ are applied in sequence to the same input, where $M_i$ may also depend on the outputs of $M_1, \dots, M_{i-1}$ and gives $\varepsilon_i$-differential privacy for each fixed value of those outputs, then the combined mechanism outputting $(M_1, \dots, M_k)$ gives $\big(\sum_i \varepsilon_i\big)$-differential privacy.

## Proof sketch

The joint density of the outputs is the product of the conditional densities of the successive mechanisms, and changing one coordinate of the input multiplies the $i$-th factor by at most $e^{\varepsilon_i}$.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)

## Proof depends on

None.

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 2.3, Corollary 5 and the following discussion (pp. 97–98).
