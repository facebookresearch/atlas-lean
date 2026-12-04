# Privacy of the exponential mechanism over a measure space

The [exponential mechanism](the-exponential-mechanism-over-a-measure-space.md) $\mathcal E_q^\varepsilon$ gives $2 \varepsilon \Delta q$-differential privacy. If moreover every change of a single coordinate moves $q(d, r)$ in the same direction for all $r$, assumed here, it gives $\varepsilon \Delta q$-differential privacy.

## Proof sketch

Changing one coordinate multiplies the numerator $\exp(\varepsilon q(d, r))$ of the density by at most $e^{\varepsilon \Delta q}$ and the normalizing integral by at least $e^{-\varepsilon \Delta q}$. When all scores move in the same direction, the numerator and the normalizer move together, so their ratio changes by at most $e^{\varepsilon \Delta q}$.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)

## Proof depends on

- [The exponential mechanism is differentially private](../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism-differentially-private.md)

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 3.1, Theorem 6 and the following remark (p. 98).
