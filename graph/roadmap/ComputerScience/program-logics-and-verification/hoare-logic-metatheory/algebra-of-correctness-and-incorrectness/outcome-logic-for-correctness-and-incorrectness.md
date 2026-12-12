# Outcome logic for correctness and incorrectness

*Outcome logic* is a monad-parametric program logic whose assertions describe *collections of outcomes* (such as sets of reachable states or probability distributions) rather than single states, unifying over-approximate correctness, under-approximate reachability/incorrectness, and probabilistic reasoning in one proof system.

Fix a commutative monoid-valued semantic monad $M$ (for instance, the powerset monad $\mathcal{P}(\Sigma)$ for nondeterministic programs or the subdistribution monad $\mathcal{D}(\Sigma)$ for probabilistic programs), so each command denotes a Kleisli map $\llbracket C \rrbracket : \Sigma \to M(\Sigma)$ lifted linearly to $\llbracket C \rrbracket^\dagger : M(\Sigma) \to M(\Sigma)$. *Outcome assertions* $\varphi, \psi \subseteq M(\Sigma)$ are built using an *outcome conjunction* $\varphi \oplus \psi$ stating that an outcome collection $m \in M(\Sigma)$ splits as $m = m_1 + m_2$ with $m_1 \models \varphi$ and $m_2 \models \psi$, together with satisfiability assertions $\varphi \neq 0$.

An *outcome triple* $\langle \varphi \rangle\, C\, \langle \psi \rangle$ is valid iff

$$\forall m \in M(\Sigma),\; m \models \varphi \implies \llbracket C \rrbracket^\dagger(m) \models \psi.$$

Under the powerset monad, asserting that all outcomes satisfy $Q$ recovers Hoare partial correctness, while asserting $\varphi \oplus \top$ with non-empty witness recovers reachability and bug-finding guarantees without switching logics.

## Depends on

- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Proof depends on

None.

## Sources

- N. Zilberstein, D. Dreyer and A. Silva, "Outcome Logic: A Unifying Foundation for Correctness and Incorrectness Reasoning", *Proceedings of the ACM on Programming Languages* 7(OOPSLA1), 2023, Article 93, [DOI 10.1145/3586045](https://doi.org/10.1145/3586045), Sections 2–4.
