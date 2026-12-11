# Compositional protocol synthesis and assume–guarantee contract algebra

Contract-based system design and reactive synthesis construct protocol-conformant state-machine implementations automatically from assume–guarantee specifications, combining a contract algebra of refinement, composition, and quotient with polynomial-time GR(1) game-theoretic synthesis.

Given assume–guarantee component contracts $C_i = (A_i, G_i)$ specifying legal environments and component guarantees (including [typestate protocol specifications](typestate-automata-and-protocol-conformance.md) and [I/O automaton trace interfaces](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/compositional-substitutivity-of-io-automata-traces.md)), compositional contract theory equips saturated contracts with refinement ($C' \preceq C$), parallel composition ($C_1 \otimes C_2$), conjunction ($C_1 \land C_2$), and quotient ($C / C_1$), while reactive synthesis algorithms such as Generalized Reactivity(1) (GR(1)) synthesize finite-state Mealy/Moore controllers winning the corresponding GR(1) game in time polynomial in the state space.

## Expansion

A complete expansion splits this frontier umbrella into:

1. **Assume–guarantee contract algebra** (Benveniste et al. 2018): saturation $G_{\mathrm{sat}} = G \cup \neg A$, refinement preorder $C' \preceq C \iff A' \supseteq A \land G'_{\mathrm{sat}} \subseteq G_{\mathrm{sat}}$ (accepting at least all environments of $C$ and guaranteeing at most the behaviors of $C$), parallel composition $C_1 \otimes C_2 = \bigl((A_1 \cap A_2) \cup \neg(G_{1,\mathrm{sat}} \cap G_{2,\mathrm{sat}}),\; G_{1,\mathrm{sat}} \cap G_{2,\mathrm{sat}}\bigr)$, contract quotient $C / C_1$ as the adjoint of composition, and compatibility/consistency conditions.
2. **GR(1) reactive synthesis** (Piterman–Pnueli–Sa'ar 2006): symbolic three-nested $\mu$-calculus fixed-point characterization of winning regions for $\bigl(\bigwedge_i \square\lozenge J_i\bigr) \to \bigl(\bigwedge_j \square\lozenge K_j\bigr)$ GR(1) games and extraction of Mealy controllers in $O(m n |V|^2)$ symbolic steps.
3. **Object typestate verification for stateful interfaces** (DeLine–Fähndrich 2004; Fink et al. 2008): enforcing object protocol automata in the presence of aliasing and subclassing to verify local component conformance.
4. **Contract-decomposed reactive synthesis** (Benveniste et al. 2018; Piterman–Pnueli–Sa'ar 2006): using assume–guarantee contract decomposition (Benveniste et al.) to split multi-component specifications into local GR(1) synthesis subproblems (Piterman–Pnueli–Sa'ar) while avoiding vacuous environment falsification.

## Depends on

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Abadi–Lamport circular assume–guarantee composition theorem](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/abadi-lamport-circular-assume-guarantee-theorem.md)
- [Compositional substitutivity of I/O automaton traces](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/compositional-substitutivity-of-io-automata-traces.md)

## Proof depends on

- [Soundness of alias-aware typestate abstract interpretation](soundness-of-typestate-abstract-interpretation.md)
- [Abadi–Lamport circular assume–guarantee composition theorem](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/abadi-lamport-circular-assume-guarantee-theorem.md)

## Sources

- N. Piterman, A. Pnueli, and Y. Sa'ar, "Synthesis of reactive(1) designs", *VMCAI 2006*, LNCS 3855, Springer, 2006, pp. 364–380, <https://doi.org/10.1007/11609773_24>
- A. Benveniste, B. Caillaud, D. Nickovic, R. Passerone, J.-B. Raclet, P. Reinkemeier, A. Sangiovanni-Vincentelli, W. Damm, T. A. Henzinger, and K. G. Larsen, "Contracts for system design", *Foundations and Trends in Electronic Design Automation* 12(2–3):124–400, 2018, <https://doi.org/10.1561/1000000053>
- R. DeLine and M. Fähndrich, "Typestates for objects", *ECOOP 2004*, LNCS 3086, Springer, 2004, pp. 465–490, <https://doi.org/10.1007/978-3-540-24851-4_21>
- S. J. Fink, E. Yahav, N. Dor, G. Ramalingam, and E. Geay, "Effective typestate verification in the presence of aliasing", *ACM Transactions on Software Engineering and Methodology* 17(2):9, 2008, <https://doi.org/10.1145/1348250.1348255>
