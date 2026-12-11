# Plonkish custom gates and permutation copy constraints

A Plonkish circuit arranges witness and fixed selector values into an $N \times W$ table over a field $\mathbb{F}$ constrained by arbitrary-degree custom gate polynomials on adjacent rows, wiring copy constraints via a permutation $\sigma$, and table-membership lookups.

Let $\mathbb{F}$ be a finite field, $N \ge 1$ the number of execution rows (indexed by a structured domain $H$ of size $N$, such as a multiplicative subgroup of order $N$ or the Boolean hypercube $\{0, 1\}^{\log N}$), $W_{\mathrm{adv}} \ge 1$ the number of advice (witness) columns, $W_{\mathrm{fix}} \ge 0$ the number of fixed/selector columns, and $W_{\mathrm{inst}} \ge 0$ the number of public instance columns.

A *Plonkish constraint system* consists of:

1. **Table assignment:** Fixed selector columns $q_1, \dots, q_{W_{\mathrm{fix}}} : H \to \mathbb{F}$, public instance columns $u_1, \dots, u_{W_{\mathrm{inst}}} : H \to \mathbb{F}$, and witness advice columns $a_1, \dots, a_{W_{\mathrm{adv}}} : H \to \mathbb{F}$.
2. **Custom gates:** A finite list of bounded-degree multivariate polynomials $G_1, \dots, G_r$ evaluated on relative row offsets $\delta \in \Delta \subset \mathbb{Z}$ (with wraparound on $H$), requiring

$$
G_k\!\left(\{q_j(h)\}, \{u_j(h)\}, \{a_i(\omega^{\delta} h)\}_{\delta \in \Delta}\right) = 0 \qquad \text{for all } h \in H \text{ and } 1 \le k \le r.
$$

3. **Copy constraints:** A permutation $\sigma$ on a designated subset of table cells $S_{\mathrm{copy}} \subseteq \{1, \dots, W_{\mathrm{adv}} + W_{\mathrm{inst}}\} \times H$ enforcing $v(c) = v(\sigma(c))$ for every cell $c \in S_{\mathrm{copy}}$ (enforcing equality along every cycle of $\sigma$).
4. **Lookup constraints (optional):** Pairs of tuple-valued expressions $(f_\ell, T_\ell)$ requiring $\{f_\ell(h) : h \in H\} \subseteq \{T_\ell(h) : h \in H\}$ as sets.

Plonkish generalizes standard fan-in-2 PLONK ($q_L a + q_R b + q_O c + q_M a b + q_C = 0$) by allowing higher-degree custom gates (such as Poseidon round gates or elliptic-curve addition gates) and lookup tables without inflating row count.

## Depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)
- [Customizable constraint systems](../customizable-constraint-system.md)
- [HyperPlonk: Plonk over the Boolean hypercube with linear-time prover](../../plonkish-polynomial-iops/hyperplonk.md)

## Proof depends on

None.

## Sources

- A. Kothapalli and S. Setty, "HyperNova: Recursive Arguments for Customizable Constraint Systems", *CRYPTO 2024*, LNCS 14929, Springer, 2024, Section 3 and Definition 23 ([DOI 10.1007/978-3-031-68403-6_11](https://doi.org/10.1007/978-3-031-68403-6_11)).
- B. Chen, B. Bünz, D. Boneh, and Z. Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", *EUROCRYPT 2023*, LNCS 14005, Springer, 2023, Section 3 ([DOI 10.1007/978-3-031-30617-4_17](https://doi.org/10.1007/978-3-031-30617-4_17)).
