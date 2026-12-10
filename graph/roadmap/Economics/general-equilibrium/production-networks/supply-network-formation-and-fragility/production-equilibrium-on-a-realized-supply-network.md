# Production equilibrium on a realized supply network

Consider a regular [supply network with specific sourcing](supply-network-with-specific-sourcing.md) with complexity $m \ge 1$ and multisourcing $n \ge 1$, relationship strength $x$ and depth distribution $\mu$.

**Theorem.**

1. The functionality probabilities satisfy $\tilde\rho(x, 0) = 1$ and $\tilde\rho(x, d) = \bigl(1 - (1 - x\tilde\rho(x, d-1))^n\bigr)^m$ for $d \ge 1$.

## Depends on

- [Supply network with specific sourcing](supply-network-with-specific-sourcing.md)

## Proof depends on

- [Reliability of deep supply networks](reliability-of-deep-supply-networks.md)

## Proof sketch

A proof must:

- for part 1, show that the functional statuses of the $mn$ potential suppliers of a variety are independent, each with probability $\tilde\rho(x, d-1)$, and independent of the link realizations. This holds because suppliers are drawn uniformly from a continuum, so distinct varieties' supply trees overlap with probability zero;

## Sources

- M. Elliott, B. Golub and M. V. Leduc, "Supply network formation and fragility", *American Economic Review* 112(8):2701–2747, 2022, <https://doi.org/10.1257/aer.20210220>: Section 3.2, Lemma 1; Section 3.3.1, equation (3); Appendix B (Lemmas 3–5). Locators are to the working paper printed October 9, 2020, with page numbers as printed. Pages 9–11 and 38–40.
