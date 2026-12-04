# Differential privacy gives approximate truthfulness

If a mechanism $M$ gives $\varepsilon$-differential privacy, as defined in [the exponential mechanism page](the-exponential-mechanism-over-a-measure-space.md), then for every non-negative function $g$ on its range and all inputs $d_1, d_2$ differing in a single coordinate,

$$
\mathbb E[g(M(d_1))] \le e^{\varepsilon}\, \mathbb E[g(M(d_2))].
$$

In particular, for any utility with values in $[0, 1]$, truthful reporting is an $(e^\varepsilon - 1)$-dominant strategy: no misreport gains more than $e^\varepsilon - 1$.

## Proof sketch

Write the expectation as the integral of $g$ against the output distribution and bound the two distributions pointwise by the factor $e^\varepsilon$.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)

## Proof depends on

None.

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 2.1, Lemma 3 and its proof (p. 97).
