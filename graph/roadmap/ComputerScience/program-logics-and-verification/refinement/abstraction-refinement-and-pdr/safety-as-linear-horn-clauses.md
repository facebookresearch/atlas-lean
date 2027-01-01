# Transition-system safety as linear constrained Horn satisfiability

Fix a first-order structure $M$ with nonempty domain $D$ and an integer $n\ge 0$. Let $\mathbf x$ and $\mathbf x'$ be disjoint tuples of $n$ distinct variables each. Let $I(\mathbf x)$, $R(\mathbf x,\mathbf x')$ and $B(\mathbf x)$ be quantifier-free formulas in the language of $M$ with no other free variables. In $M$ they specify the initial states, transitions and bad states of a system on $D^n$. The system is safe if no finite sequence of transitions from an initial state ends in a bad state, including a sequence of length zero.

Introduce a fresh $n$-ary predicate $P$. Take the universal closures of the following constrained Horn clauses:

$$
\begin{aligned}
I(\mathbf x) &\Rightarrow P(\mathbf x), \\
P(\mathbf x) \land R(\mathbf x,\mathbf x') &\Rightarrow P(\mathbf x'), \\
P(\mathbf x) \land B(\mathbf x) &\Rightarrow \bot.
\end{aligned}
$$

The clauses are linear: each premise contains at most one occurrence of $P$. Satisfiability over $M$ means that some expansion of $M$ interpreting $P$ by a subset of $D^n$ satisfies all three clauses. The subset need not be definable in the language of $M$.

The system is safe if and only if these clauses are satisfiable over $M$. The least interpretation of $P$ under inclusion satisfying the first two clauses is the set of reachable states. For $n=0$ the state space consists of the empty tuple and $P$ is nullary.

## Depends on

- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Reachable From](../../safety-verification/reachable-from.md)

## Proof depends on

- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)

## Sources

- K. Hoder and N. Bjørner, "Generalized property directed reachability", *SAT 2012*, LNCS 7317, Springer, 2012, pp. 157–171, <https://doi.org/10.1007/978-3-642-31612-8_13>
  Section 2, rule G-INV and equation (1), with safety predicate $\neg B$.
