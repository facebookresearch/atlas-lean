# Manifest and latent error specifications

In compositional under-approximate bug detection, an error specification $[P]\, f(\vec{x})\, [\mathrm{er} : Q]$ with satisfiable $Q$ is *manifest* if the precondition $P$ places no nontrivial constraint on the caller's inputs or heap (so the bug occurs regardless of calling context), and *latent* if $P$ imposes caller-dependent preconditions that might be ruled out by enclosing code.

Formally, consider an under-approximate error summary $[P]\, C\, [\mathrm{er} : Q]$ with $Q \not\models \bot$ over input variables $\vec{x}$. The error is:

- **Manifest** if for every input valuation $\vec{v}$ of $\vec{x}$ and every compatible calling heap $h_c$, there exists an execution of $C(\vec{v})$ from a state extending $h_c$ that reaches an error state in $Q$ (in symbolic-heap form, when $P$ entails no restrictive pure constraints on $\vec{x}$ and no unallocated caller-owned heap requirements beyond what $C$ itself creates);
- **Latent** if $P$ requires specific caller-provided conditions—such as passing a null pointer, an aliased pair of arguments, or an already-freed cell—so that the error manifests only when a call site satisfies $P$.

Separating manifest from latent error summaries gives a compositional bug-reporting criterion: manifest errors may be reported immediately at the procedure boundary without whole-program context, while latent errors propagate upward as procedure summaries to check whether any caller discharges $P$.

## Depends on

- [Incorrectness separation logic triples and rules](incorrectness-separation-logic-triples-and-rules.md)

## Proof depends on

None.

## Sources

- P. Maksimović, C. Cronjäger, A. Lööw, J. Sutherland and P. Gardner, "Exact Separation Logic: Towards Bridging the Gap Between Verification and Bug-Finding", *Proceedings of ECOOP 2023*, LIPIcs 263, Schloss Dagstuhl, 2023, Article 19, [DOI 10.4230/LIPIcs.ECOOP.2023.19](https://doi.org/10.4230/LIPIcs.ECOOP.2023.19), Section 5.
- R. Bruni, R. Giacobazzi, R. Gori and F. Ranzato, "Correctness and Incorrectness Program Logics from Abstract Interpretation", *Journal of the ACM* 70(2), 2023, Article 15, [DOI 10.1145/3582267](https://doi.org/10.1145/3582267), Section 6.
