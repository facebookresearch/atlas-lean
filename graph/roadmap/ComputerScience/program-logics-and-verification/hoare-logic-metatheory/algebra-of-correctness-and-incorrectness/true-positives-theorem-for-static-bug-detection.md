# True positives theorem for static bug detection

Whenever a static program analysis establishes a locally complete abstract derivation $\vdash_A [P]\, C\, [Q]$ whose abstract postcondition $Q$ intersects an exactly represented error property $E$, every reported alarm witnesses a genuine reachable concrete error—providing a formal *true positives theorem* (absence of false positives).

Let $A$ be an abstract domain connected to the concrete state lattice $\mathcal{P}(\Sigma)$ by a Galois connection $(\alpha, \gamma)$, and let an abstract triple $\vdash_A [P]\, C\, [Q]$ certify both the under-approximation $Q \subseteq \llbracket C \rrbracket(P)$ and the over-approximation $\llbracket C \rrbracket(P) \subseteq \gamma(\alpha(Q))$ (equivalently, $\alpha(\llbracket C \rrbracket(P)) = \alpha(Q)$). Assume the error set $E \subseteq \Sigma$ is exactly representable in $A$ (or closed under $\gamma \circ \alpha$ on its complement, i.e., $\gamma(\alpha(Q)) \cap E \neq \emptyset \implies Q \cap E \neq \emptyset$). Then:

$$\gamma(\alpha(Q)) \cap E \neq \emptyset \implies \llbracket C \rrbracket(P) \cap E \neq \emptyset.$$

Thus an analyzer that computes an under-approximation of an over-approximation—such as compositional race detectors and locally complete bug finders—can prove absence of false positives mathematically rather than treating unsound-for-verification bug catchers as ad hoc heuristics.

## Depends on

- [Locally complete abstract interpretation](locally-complete-abstract-interpretation.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Proof depends on

- [Locally complete abstract interpretation](locally-complete-abstract-interpretation.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Sources

- R. Bruni, R. Giacobazzi, R. Gori and F. Ranzato, "Correctness and Incorrectness Program Logics from Abstract Interpretation", *Journal of the ACM* 70(2), 2023, Article 15, [DOI 10.1145/3582267](https://doi.org/10.1145/3582267), Theorem 4.3 and Section 4.
- F. Ascari, R. Bruni, R. Gori and F. Ranzato, "Limits and Difficulties in the Design of Under-Approximation Abstract Domains", *Proceedings of FOSSACS 2022*, LNCS 13242, Springer, 2022, pp. 21–39, [DOI 10.1007/978-3-030-99253-8_2](https://doi.org/10.1007/978-3-030-99253-8_2), Sections 2–3.
