# Completeness, soundness, and determinism of ZK arithmetic circuits

With respect to a specification relation $S \subseteq R^{n_{\mathrm{in}}} \times R^{n_{\mathrm{out}}}$, a constraint system $\mathcal{C}$ is complete when $S \subseteq \mathrm{IO}(\mathcal{C})$, sound when $\mathrm{IO}(\mathcal{C}) \subseteq S$, and deterministic when every input determines at most one valid output.

Let $\mathcal{C}$ be an arithmetic constraint system over a commutative ring $R$ with input-output relation $\mathrm{IO}(\mathcal{C}) \subseteq R^{n_{\mathrm{in}}} \times R^{n_{\mathrm{out}}}$, and let $S \subseteq R^{n_{\mathrm{in}}} \times R^{n_{\mathrm{out}}}$ be a target mathematical specification relation (for a partial function $g : D \to R^{n_{\mathrm{out}}}$ with $D \subseteq R^{n_{\mathrm{in}}}$, take $S = \{(x, g(x)) : x \in D\}$).

1. **Completeness:** $\mathcal{C}$ is *complete* for $S$ if $S \subseteq \mathrm{IO}(\mathcal{C})$, meaning every valid specification pair $(x, y) \in S$ admits at least one satisfying witness $w \in R^{n_{\mathrm{aux}}}$ with $(x, y, w) \in \mathcal{R}_{\mathcal{C}}$. When $S \not\subseteq \mathrm{IO}(\mathcal{C})$, $\mathcal{C}$ is *over-constrained*.
2. **Soundness:** $\mathcal{C}$ is *sound* for $S$ if $\mathrm{IO}(\mathcal{C}) \subseteq S$, meaning every tuple $(x, y, w) \in \mathcal{R}_{\mathcal{C}}$ satisfies $(x, y) \in S$. When $\mathrm{IO}(\mathcal{C}) \not\subseteq S$, $\mathcal{C}$ is *under-constrained*.
3. **Output determinism (weak determinism):** $\mathcal{C}$ is *output-deterministic* on a domain $D \subseteq R^{n_{\mathrm{in}}}$ if for all $x \in D$ and all $(x, y_1, w_1), (x, y_2, w_2) \in \mathcal{R}_{\mathcal{C}}$, one has $y_1 = y_2$.
4. **Full witness determinism (strong determinism):** $\mathcal{C}$ is *strongly deterministic* on $D$ if for all $x \in D$ and $(x, y_1, w_1), (x, y_2, w_2) \in \mathcal{R}_{\mathcal{C}}$, both $y_1 = y_2$ and $w_1 = w_2$ hold.

Notice that cryptographic soundness of the outer SNARK backend proves only knowledge of some $(x, y, w) \in \mathcal{R}_{\mathcal{C}}$; it can never compensate for an under-constrained circuit where $\mathrm{IO}(\mathcal{C}) \not\subseteq S$.

## Depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)

## Proof depends on

None.

## Sources

- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 3, Definitions 3.1–3.3 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- S. Chaliasos, J. Ernstberger, D. Theodore, D. Wong, M. Jahanara, and B. Livshits, "SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs", *USENIX Security Symposium 2024*, Section 4 ([USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/chaliasos)).
