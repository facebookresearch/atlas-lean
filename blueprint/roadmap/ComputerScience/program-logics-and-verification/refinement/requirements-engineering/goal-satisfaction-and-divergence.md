# Goal satisfaction and goal divergence

Goal-oriented requirements engineering, as in the KAOS approach, organises requirements under the goals they serve.

Two formal notions anchor it: a set of requirements is sufficiently complete for a goal when, with the assumptions and domain properties, it entails the goal without contradiction; and goals are divergent when some feasible circumstance, the boundary condition, makes them jointly unsatisfiable. The goal graph is then a traceability structure from goals down to requirements.

**Setting.** Formulas are linear temporal logic formulas interpreted over infinite sequences of system states (histories); $\Gamma \models \varphi$ means every history satisfying all formulas of $\Gamma$ (at its initial position) satisfies $\varphi$, and $\Gamma \models \mathit{false}$ means no history satisfies $\Gamma$. KAOS writes $P \Rightarrow Q$ for $\Box(P \to Q)$. An *Achieve* goal has the form $P \Rightarrow \Diamond Q$; *Maintain* and *Avoid* goals have the forms $\Box(P \to Q)$ and $\Box(P \to \neg Q)$.

**Definition (goal satisfaction).** Let $R$ be a set of requirements, $As$ a set of environment assumptions and $D$ a set of domain properties. A goal $g$ is *satisfied* by them when

$$
R, As, D \models g \quad\text{and}\quad R, As, D \not\models \mathit{false}.
$$

The set $R$ is sufficiently complete for a set of goals $G$ when this holds for every $g \in G$.

**Definition (divergence).** Let $Dom$ be a set of domain properties. Goals $G_1, \ldots, G_n$ are *divergent* when there is a formula $B$, the *boundary condition*, that is not equivalent to $\mathit{false}$ nor to $\neg(G_1 \wedge \cdots \wedge G_n)$, such that

$$
\{B, G_1, \ldots, G_n\} \cup Dom \models \mathit{false} \quad\text{(inconsistency)},
$$

and, for each $i$,

$$
\{B\} \cup \{G_j : j \neq i\} \cup Dom \not\models \mathit{false} \quad\text{(minimality)}.
$$

**Example.** With $Dom = \emptyset$, take $G_1 = \Box(p \to \Diamond q)$ and $G_2 = \Box \neg q$, and $B = \Diamond p$. Then $\{B, G_1, G_2\}$ is unsatisfiable (a position with $p$ forces a later $q$, which $G_2$ forbids); $\{B, G_2\}$ is satisfied by the history with $p$ always true and $q$ always false; $\{B, G_1\}$ is satisfied by the history with $p$ and $q$ always true. $B$ is not $\mathit{false}$, and it is not equivalent to $\neg(G_1 \wedge G_2)$: a history where $p$ never holds and $q$ holds at the start satisfies $\neg G_2$, hence $\neg(G_1 \wedge G_2)$, but not $B$. So $G_1$ and $G_2$ are divergent.

## Depends on

- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Semantics of eventually](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-iff.md)

## Proof depends on

None.

## Sources

- Axel van Lamsweerde, "Goal-Oriented Requirements Engineering: A Guided Tour", in *Proceedings of the 5th IEEE International Symposium on Requirements Engineering (RE'01)*, Toronto, August 2001, pp. 249–263, [source text](https://doi.org/10.1109/ISRE.2001.948567): Section 5.1, "Goal verification" (the satisfaction relation $R, As, D \models g$ with $R, As, D \not\models \mathit{false}$), p. 253; Section 5.4, "Conflict management" (divergence, boundary condition, inconsistency and minimality conditions), p. 255; Section 6 (KAOS Achieve, Maintain, Avoid patterns and the abbreviation $P \Rightarrow Q$ for $\Box(P \to Q)$).
