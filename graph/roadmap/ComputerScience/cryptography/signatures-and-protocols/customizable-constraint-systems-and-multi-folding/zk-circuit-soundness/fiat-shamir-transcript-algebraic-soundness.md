# Algebraic Fiat–Shamir transcript model for multi-round proof systems

In a $\mu$-round public-coin algebraic interactive proof compiled by the strong Fiat–Shamir transform, each round challenge $r_i$ is derived by hashing a domain separator, the verifying key, the full public statement $x$, and every prover message $a_1, \dots, a_i$ sent up to round $i$.

Let $\Pi = (P, V)$ be a $\mu$-round public-coin interactive proof (or polynomial IOP compiled with a polynomial commitment scheme) for an NP relation $\mathcal{R}$ over a field $\mathbb{F}$, where on public instance $x$ and circuit verifying key $\mathrm{vk}$ the prover sends messages $a_1, \dots, a_\mu$ (typically field elements and polynomial commitments) and the verifier responds with uniform random challenges $r_1, \dots, r_\mu \in \mathbb{F}$ before a final algebraic verification equation $V(\mathrm{vk}, x, a_1, r_1, \dots, a_\mu, r_\mu, a_{\mu+1}) = 1$.

Let $H : \{0, 1\}^* \to \mathbb{F}$ be a hash function modeled as a random oracle, and let $\mathrm{dom}$ be a unique protocol domain separator.

1. **Strong Fiat–Shamir transcript schedule:** Define the sequential transcript states $\mathrm{tr}_0 = (\mathrm{dom}, \mathrm{vk}, x)$ and, for each round $i = 1, \dots, \mu$,

$$
\mathrm{tr}_i = (\mathrm{tr}_{i-1}, a_i), \qquad r_i = H(\mathrm{tr}_i).
$$

2. **Weak Fiat–Shamir transcript:** A Fiat–Shamir compilation is *weak* if $\mathrm{tr}_0$ omits the public instance $x$ (or omits $\mathrm{vk}$ / public parameters), or if any round input $\mathrm{tr}_i$ omits a commitment or message $a_j$ ($j \le i$) that appears in the final algebraic verification check.

## Depends on

- [Security of the Fiat–Shamir transform](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/security-of-the-fiatshamir-transform.md)
- [Polynomial interactive oracle proofs](../../plonkish-polynomial-iops/polynomial-iop.md)
- [Knowledge soundness](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/knowledge-soundness.md)

## Proof depends on

None.

## Sources

- Q. Dao, J. Miller, O. Wright, and P. Grubbs, "Weak Fiat–Shamir Attacks on Modern Proof Systems", *2023 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2023, Section II ([DOI 10.1109/SP46215.2023.10179408](https://doi.org/10.1109/SP46215.2023.10179408)).
- E. Ben-Sasson, A. Chiesa, and N. Spooner, "Interactive Oracle Proofs", *TCC 2016-B*, LNCS 9986, Springer, 2016, Section 4 ([DOI 10.1007/978-3-662-53644-5_2](https://doi.org/10.1007/978-3-662-53644-5_2)).
