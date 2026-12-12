# Path-finding in supersingular isogeny graphs from one endomorphism

Given a single non-scalar endomorphism $\theta \in \operatorname{End}(E)$ of a supersingular elliptic curve $E/\overline{\mathbb{F}}_p$, path-finding in $\mathcal{G}_\ell(p)$ reduces to walking up the oriented $\ell$-isogeny volcano to the rim and solving the oriented class-group vectorization problem.

Let $p$ and $\ell$ be distinct primes and let $E/\overline{\mathbb{F}}_p$ be a supersingular elliptic curve equipped with a single known non-scalar endomorphism $\theta \in \operatorname{End}(E) \setminus \mathbb{Z}$ generating an imaginary quadratic order $\mathbb{Z}[\theta] \subseteq \mathcal{O} \subseteq \mathcal{O}_K$ (where $\mathcal{O}$ is the primitive order of the induced orientation $\iota_\theta$).

1. **Vectorization reduction (Wesolowski):** Given the primitive order $\mathcal{O}$ (and factorization of its discriminant $\Delta_{\mathcal{O}}$), computing a path in $\mathcal{G}_\ell(p)$ from $E$ to a base curve $E_0$ (and solving $\mathrm{EndRing}(E)$) reduces in classical polynomial time to the $\mathcal{O}$-oriented **vectorization problem** (finding an ideal class $[\mathfrak{a}] \in \mathrm{Cl}(\mathcal{O})$ connecting two rim orientations) together with walking up the oriented isogeny volcano.
2. **Orienteering without knowing the primitive order (Arpin–Chen–Lauter–Scheidler–Stange–Tran):** Even when only $\theta$ (and not its primitive order $\mathcal{O}$) is given, the ascending/horizontal/descending volcano steps can be distinguished locally using $\theta$-evaluations on $\ell$-torsion, giving:
   - a classical path-finding algorithm ascending to the rim of the oriented volcano at every prime $\ell$ dividing the conductor of $\mathbb{Z}[\theta]$, and
   - a subexponential quantum algorithm (via Kuperberg's hidden shift algorithm on the class group action) for both computing the primitive order $\mathcal{O}$ and solving path-finding to an initial curve when $\Delta(\mathbb{Z}[\theta])$ has bounded smoothness or factored conductor.

## Depends on

- [Volcano structure of the oriented supersingular isogeny graph](oriented-supersingular-isogeny-volcano.md)
- [Class group action on primitive oriented supersingular elliptic curves](class-group-action-on-oriented-supersingular-curves.md)
- [The supersingular isogeny path and endomorphism ring problems](../supersingular-isogenies-and-quaternion-orders/isogeny-path-and-endring-problems.md)

## Proof depends on

- [Volcano structure of the oriented supersingular isogeny graph](oriented-supersingular-isogeny-volcano.md)
- [Class group action on primitive oriented supersingular elliptic curves](class-group-action-on-oriented-supersingular-curves.md)

## Expansion

Break down into: (1) local criterion detecting the unique ascending $\ell$-isogeny from the action of $\theta$ on $E[\ell]$ without prior knowledge of the primitive order; (2) reduction from rim-to-rim path-finding to the $\mathcal{O}$-vectorization problem in $\mathrm{Cl}(\mathcal{O})$; (3) quantum subexponential hidden-shift algorithm for recovering the primitive order and connecting rim components.

## Sources

- B. Wesolowski, "Orientations and the supersingular endomorphism ring problem", in *EUROCRYPT 2022*, Lecture Notes in Computer Science 13277, Springer, 2022, pp. 345–371, [doi:10.1007/978-3-031-07082-2_13](https://doi.org/10.1007/978-3-031-07082-2_13), Theorem 1 and Theorem 2.
- S. Arpin, M. Chen, K. E. Lauter, R. Scheidler, K. E. Stange, and H. T. N. Tran, "Orienteering with one endomorphism", *La Matematica* **2** (2023), 754–783, [doi:10.1007/s44007-023-00053-2](https://doi.org/10.1007/s44007-023-00053-2), Theorem 1.1 and Section 5.
