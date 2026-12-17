# First-order CTLK over artifact-centric multi-agent systems

FO-CTLK extends first-order formulas over a database schema with branching-time temporal operators and with individual and common knowledge, and is evaluated at the global states of an artifact-centric multi-agent system.

Let $P = \langle \mathit{Ag}, s_0, \tau \rangle$ be an [artifact-centric multi-agent system](artifact-centric-multi-agent-systems.md) with agents $A_0, \dots, A_n$, global schema $\mathcal{D}$, reachable states $S$ and indistinguishability relations $\sim_i$.

**Syntax.** Fix a countably infinite set of variables and a finite set of constants $K \subseteq U$. The first-order formulas over $\mathcal{D}$ are built from equalities $t = t'$ and atoms $R(t_1, \dots, t_q)$, for relation symbols $R$ of $\mathcal{D}$ and terms that are variables or constants from $K$, by $\neg$, $\to$ and $\forall x$. The *FO-CTLK* formulas over $\mathcal{D}$ are generated from first-order formulas over $\mathcal{D}$ by $\neg$, $\to$, $\forall x$, the temporal operators $AX\varphi$, $A(\varphi\, U\, \psi)$ and $E(\varphi\, U\, \psi)$, the knowledge operators $K_i\varphi$ for $0 < i \le n$, and common knowledge $C\varphi$.

**Satisfaction.** Each constant $k \in K$ denotes $k$ in every state. For a reachable state $s \in S$ and an assignment $\sigma$ of elements of $U$ to variables, $(P, s, \sigma) \models \varphi$ is defined by induction on $\varphi$:

- a first-order formula holds when it holds in the instance $D_s$ under $\sigma$, with every quantifier in that formula ranging over $\mathrm{adom}(s)$; the Boolean connectives are as usual;
- $\forall x\,\varphi$ holds when $\varphi$ holds at $s$ under $\sigma[x \mapsto u]$ for every $u \in \mathrm{adom}(s)$;
- $AX\varphi$ holds when $\varphi$ holds at $r(1)$ for every run $r$ with $r(0) = s$;
- $A(\varphi\, U\, \psi)$ (respectively $E(\varphi\, U\, \psi)$) holds when for every (respectively some) run $r$ with $r(0) = s$ there is $k \ge 0$ with $\psi$ at $r(k)$ and $\varphi$ at $r(j)$ for all $j < k$;
- $K_i\varphi$ holds when $\varphi$ holds at every $s' \in S$ with $s \sim_i s'$;
- $C\varphi$ holds when $\varphi$ holds at every $s' \in S$ related to $s$ by the transitive closure of $\sim_1 \cup \dots \cup \sim_n$, where each relation is restricted to $S \times S$ before taking the union. Thus every intermediate state must also be reachable.

A formula is *true at* $s$ if it holds there under every assignment, and $P \models \varphi$ means that $\varphi$ is true at $s_0$. The *model checking problem* takes $P$ and an FO-CTLK formula $\varphi$ and asks for an assignment $\sigma$ with $(P, s_0, \sigma) \models \varphi$.

## Depends on

- [Artifact-centric multi-agent systems](artifact-centric-multi-agent-systems.md)
- [CTL formulas](../../../../Logic/temporal-logic/computation-tree-logic/formula.md)
- [Epistemic formulas](../../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/formula.md)
- [Active domain of a database instance](../../../databases/dependencies-and-the-chase/active-domain.md)

## Proof depends on

None.

## Sources

- Francesco Belardinelli, Alessio Lomuscio and Fabio Patrizi, "Verification of Agent-Based Artifact Systems", Journal of Artificial Intelligence Research 51, pp. 333–376, 2014, <https://doi.org/10.1613/jair.4424>; read in its open-access copy at <https://jair.org/index.php/jair/article/download/10910/26015>; Definition 2.3 (first-order formulas over a schema) in Section 2.1, p. 339, and Definitions 2.8 (the logic FO-CTLK), 2.9 (satisfaction, with truth at a state and in a system) and 2.10 (model checking problem) in Section 2.3, pp. 343–344.
