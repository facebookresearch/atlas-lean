# Requirements satisfaction argument (Zave–Jackson)

In the Zave–Jackson account of requirements engineering, every description is a description of the environment, and the success of requirements work is a single entailment: the specification of the machine, together with what is known about the environment, guarantees the requirements.

Writing that entailment down is the satisfaction argument; it also records which specification clauses and which domain assumptions each requirement rests on.

**Setting.** Fix a set $\mathcal{B}$ of possible behaviours of the environment (for instance sequences of environment actions and states). A *property* is a subset of $\mathcal{B}$, and a behaviour $b$ satisfies a set $\Gamma$ of properties when $b \in \bigcap \Gamma$ (with $\bigcap \emptyset = \mathcal{B}$). For sets of properties $\Gamma$ and $\Delta$, write $\Gamma \models \Delta$ when $\bigcap \Gamma \subseteq \bigcap \Delta$, and call $\Gamma$ *consistent* when $\bigcap \Gamma \neq \emptyset$. Three sets of properties are distinguished:

- $R$, the *requirements*: optative properties, stating how the customer wants the environment to be once the machine is connected;
- $K$, the *domain knowledge*: indicative properties, stating how the environment is regardless of the machine;
- $S$, the *specification*: optative properties that are implementable, that is, they mention only phenomena shared between machine and environment, do not constrain actions controlled by the environment, and do not refer to the future.

**Definition.** The specification $S$ *satisfies* the requirements $R$ relative to the domain knowledge $K$ when

$$
S \cup K \models R,
$$

written $S, K \vdash R$ by Zave and Jackson: every behaviour that satisfies all of the domain knowledge and all of the specification satisfies every requirement.

A specification $S$ can therefore satisfy $R$ vacuously if no behaviour satisfies $S\cup K$. The separate consistency test asks for a **witness** $b\in\mathcal B$ satisfying every clause of $S\cup K$; the satisfaction proof must work for **every** such $b$.

**Completion.** Zave and Jackson call requirements engineering complete, in the strongest sense, when five criteria hold: (1) each requirement in $R$ has been validated with the customer and $R$ as a whole expresses all of the customer's desires; (2) each statement in $K$ has been validated as true of the environment; (3) $S$ satisfies the implementability conditions above; (4) there is a proof of $S, K \vdash R$; (5) there is a proof that $S \cup K$ is consistent. Criteria (1)–(3) are informal checks; (4) and (5) are the mathematical content.

**Example.** Let behaviours be truth assignments to three phenomena: $a$ (an alarm is requested; controlled by the environment and observed by the machine), $m$ (the machine emits a signal; controlled by the machine and observed by the environment) and $b$ (a bell rings; environment). Let $K = \{m \to b\}$ (the signal is wired to the bell), $S = \{a \to m\}$ and $R = \{a \to b\}$. Then $S \cup K \models R$, and $S \cup K$ is consistent (take $a, m, b$ all true). Without the domain knowledge the argument fails: the behaviour with $a$ and $m$ true and $b$ false satisfies $S$ but not $R$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Pamela Zave and Michael Jackson, "Four Dark Corners of Requirements Engineering", *ACM Transactions on Software Engineering and Methodology* 6(1):1–30, January 1997, [source text](https://doi.org/10.1145/237432.237434): Section 5, "The role of domain knowledge" (the sets $R$, $S$, $K$ and the relation $S, K \vdash R$), and Section 6.3, "Completion" (criteria (1)–(5)); read in the authors' preprint of 16 July 1996, pp. 20 and 29–30, [source text](https://www.pamelazave.com/4dc.pdf). The indicative/optative distinction is in Section 3 of the same paper.
