# Probabilistic higher-order fixpoint logic

PHFL is a probabilistic, higher-order extension of the modal μ-calculus: its formulas denote quantitative predicates on the states of a finite Markov chain, and fixpoints and λ-abstractions may range over higher-order functions on them.

**Definition.** Let $M$ be a Markov chain on a finite set $S$ of states, with an initial state, transition probabilities $P(s, s')$ and a labeling of each state by a set of atomic propositions from $AP$, and let $p \mapsto \neg p$ be a map on $AP$ such that $\neg p$ labels exactly the states that $p$ does not label. *Types* are $\tau ::= \mathrm{Prop} \mid \tau_1 \to \tau_2$; the domain of $\mathrm{Prop}$ is the set of functions $S \to [0, 1]$, and the domain of $\tau_1 \to \tau_2$ is the complete lattice of monotone functions from the domain of $\tau_1$ to the domain of $\tau_2$. The well-typed formulas over a context of typed variables are

$$
\varphi ::= p \mid X \mid \varphi \vee \varphi \mid \varphi \wedge \varphi \mid [\varphi]_J \mid \square\varphi \mid \lozenge\varphi \mid \bigcirc\varphi \mid \mu X.\varphi \mid \nu X.\varphi \mid \lambda X.\varphi \mid \varphi\,\varphi,
$$

where $J$ is either $> r$ for a rational $0 \le r < 1$ or $\ge r$ for a rational $0 < r \le 1$. A *semantics* of PHFL on $M$ assigns to each formula a monotone map from the environments of its context to the domain of its type such that, in every environment and at every state $s$: $p$ is $1$ if $p$ labels $s$ and $0$ otherwise; a variable has its value in the environment; $\vee$ and $\wedge$ are the pointwise maximum and minimum; $[\varphi]_J$ is $1$ where the value of $\varphi$ lies in $J$ and $0$ elsewhere; $\square\varphi$ and $\lozenge\varphi$ are the infimum and the supremum of the value of $\varphi$ over the states $s'$ with $P(s, s') > 0$, and $\bigcirc\varphi$ is $\sum_{s'} P(s, s')$ times the value of $\varphi$ at $s'$; $\mu X.\varphi$ and $\nu X.\varphi$ are the least and the greatest fixpoints of the map sending $x$ to the value of $\varphi$ with $X$ bound to $x$; $\lambda X.\varphi$ is that map; and $\varphi\,\psi$ applies the value of $\varphi$ to the value of $\psi$. The task is a semantics of PHFL on every such $M$.

## Remarks

The source's claims beyond the statement above.

- The order of a type is given by $\mathrm{order}(\mathrm{Prop}) = 0$ and $\mathrm{order}(\tau_1 \to \tau_2) = \max(\mathrm{order}(\tau_1) + 1, \mathrm{order}(\tau_2))$, the order of a formula is the largest order of a type in its typing derivation, and order-0 PHFL is the $\mu^p$-calculus (Section 2.2).
- For a closed formula $\varphi$ of type $\mathrm{Prop}$, $M \models \varphi$ holds iff the value of $\varphi$ at the initial state is $1$ (Section 2.3), and the model-checking problem asks, given $M$ and $\varphi$, whether $M \models \varphi$ (Definition 3.1).
- Only the thresholds $> r$ and $\ge r$ are allowed, which keeps every formula monotone, so the fixpoints exist. Order-1 PHFL is strictly more expressive than the $\mu^p$-calculus (Theorem 2.9 of the source), and model checking is decidable for the $\mu^p$-calculus and for non-probabilistic higher-order fixpoint logic.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>; numbers from arXiv:2011.14303v4, <https://arxiv.org/abs/2011.14303v4>: Definition 2.1, Section 2.2 (syntax, types, order), Section 2.3 (semantics, the relation $M \models \varphi$), Theorem 2.9 and Definition 3.1.
