# Comparison of bounded and unconditioned samples

Arora and Ge compare the joint law of independent noisy samples with the joint law in which each error is conditioned to lie in a centered interval. For an odd prime $q$ and a positive width $\sigma$, the unconditioned error comes from rounding a centered real Gaussian of standard deviation $\sigma$ and reducing modulo $q$. For a nonnegative integer $d$ with $2d+1<q$, the conditioning event uses the absolute value of the **centered residue**, not the original real draw.

The proof obligation is to give the joint-law comparison in the regime of Theorem 3.1 with a single sample count that also suffices for its bounded-error argument. It must account for the Gaussian tail, rounding and the total number of draws. A one-draw tail bound alone is not a bound on the discrepancy of the two joint laws.

## Depends on

- [The Arora–Ge rounded-error sample law](arora-ge-sample-law.md)

## Proof depends on

- [Two-sided tail bound for a centered real Gaussian](centered-gaussian-two-sided-tail.md)

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, Theorem 3.1, Lemma 3.2(1), and the comparison of the two oracles immediately after that lemma (p. 8).
