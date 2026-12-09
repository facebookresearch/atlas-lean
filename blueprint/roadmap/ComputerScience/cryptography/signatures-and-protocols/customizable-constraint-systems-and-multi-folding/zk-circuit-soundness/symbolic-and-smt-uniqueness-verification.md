# Symbolic and SMT uniqueness verification for arithmetic circuits

Automated circuit verification reduces output determinism of a constraint system $\mathcal{C}$ over $\mathbb{F}_p$ to the unsatisfiability of a two-copy finite-field SMT query $\mathcal{C}(x, y_1, w_1) \wedge \mathcal{C}(x, y_2, w_2) \wedge y_1 \neq y_2$, solved by Gröbner-basis ideal checks and finite-field SMT decision procedures.

Let $\mathcal{C} = (n_{\mathrm{in}}, n_{\mathrm{out}}, n_{\mathrm{aux}}, \mathcal{F})$ be an arithmetic constraint system over a prime field $\mathbb{F}_p$ and let $P_{\mathrm{pre}}(x)$ be a polynomial/range precondition defining the input domain $D \subseteq \mathbb{F}_p^{n_{\mathrm{in}}}$.

1. **Two-copy uniqueness query (Picus, 2023):** Construct two fresh copies of the output and witness variables $(y_1, w_1)$ and $(y_2, w_2)$ sharing the same input $x$, and form the first-order finite-field formula

$$
\Phi_{\mathrm{det}}(\mathcal{C}, D) \;\equiv\; \exists x, y_1, w_1, y_2, w_2 : P_{\mathrm{pre}}(x) \wedge \mathcal{R}_{\mathcal{C}}(x, y_1, w_1) \wedge \mathcal{R}_{\mathcal{C}}(x, y_2, w_2) \wedge (y_1 \neq y_2).
$$

Then $\mathcal{C}$ is output-deterministic on $D$ if and only if $\Phi_{\mathrm{det}}(\mathcal{C}, D)$ is unsatisfiable over $\mathbb{F}_p$, and any satisfying assignment yields a concrete counterexample witness pair $(y_1, w_1), (y_2, w_2)$ proving $\mathcal{C}$ is under-constrained whenever $\mathcal{C}$ is complete for a function.
2. **Satisfiability Modulo Finite Fields (Ozdemir–Kremer–Tinelli–Barrett, 2023):** The inequality $y_1 \neq y_2$ is encoded algebraically via Rabinowitsch's trick $\bigvee_j \exists t_j,\ t_j (y_{1,j} - y_{2,j}) = 1$. Checking $1 \in I$ via a Gröbner basis of the resulting polynomial ideal $I$ is always sound for proving unsatisfiability over $\mathbb{F}_p$ (and is complete for $\mathbb{F}_p$-unsatisfiability once the field equations $V^p - V$ are adjoined to $I$, since without them Hilbert's Nullstellensatz decides unsatisfiability over the algebraic closure $\overline{\mathbb{F}}_p$), combined with CDCL(T) branching on Boolean and range splits.

## Depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)
- [Determinism plus completeness implies functional circuit soundness](under-constrained-vs-over-constrained-witness-separation.md)
- [Gröbner basis](../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Ideal membership by remainder zero](../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/mem-iff-remainder-eq-zero.md)

## Proof depends on

None.

## Sources

- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 4 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- A. Ozdemir, G. Kremer, C. Tinelli, and C. Barrett, "Satisfiability Modulo Finite Fields", *CAV 2023*, LNCS 13965, Springer, 2023, Sections 3–4 ([DOI 10.1007/978-3-031-37703-7_8](https://doi.org/10.1007/978-3-031-37703-7_8)).
