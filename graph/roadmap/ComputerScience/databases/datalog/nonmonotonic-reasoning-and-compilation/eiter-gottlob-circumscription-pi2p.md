# Eiter-Gottlob: propositional circumscription inference is Pi2p-complete

Deciding whether a formula holds in all minimal models of a propositional theory, with minimized, fixed and varying atoms, is Pi2p-complete, and hardness holds already when all atoms are minimized; extended closed-world reasoning has the same complexity.

**Theorem (Eiter and Gottlob, 1993).** Let $T$ be a finite set of propositional formulas over atoms partitioned into $P$ (minimized), $Q$ (fixed) and $Z$ (varying); models are identified with the sets of atoms they make true. A model $M$ of $T$ is *$(P; Z)$-minimal* if there is no model $M'$ of $T$ with $M' \cap Q = M \cap Q$ and $M' \cap P \subsetneq M \cap P$. Circumscriptive inference $\mathrm{CIRC}(T; P; Z) \models \varphi$ means that $\varphi$ is true in every $(P; Z)$-minimal model of $T$. Deciding, given $T$, the partition and a formula $\varphi$, whether $\mathrm{CIRC}(T; P; Z) \models \varphi$ is $\Pi_2^p$-complete; it remains $\Pi_2^p$-hard when $Q = Z = \emptyset$ (inference from all minimal models) and $\varphi$ is a single literal. By the theorem of Gelfond, Przymusinska and Przymusinski, inference under the extended closed-world assumption $\mathrm{ECWA}(T; P; Q; Z)$ has the same consequences as $\mathrm{CIRC}(T; P; Z)$ for finite propositional theories, so it is also $\Pi_2^p$-complete.

## Expansion

Membership: non-entailment is decided by a nondeterministic polynomial-time machine with an $\mathsf{NP}$ oracle: guess a model $M$ of $T \wedge \neg \varphi$ and ask the oracle whether some model $M'$ of $T$ agrees with $M$ on $Q$ and has $M' \cap P \subsetneq M \cap P$; $M$ is a counterexample iff the answer is no. Hardness reduces $\forall X \exists Y\, \psi$ with $\psi$ in CNF, all atoms minimized. Use atoms $x, \bar x$ for $x \in X$, $y, \bar y$ for $y \in Y$, and $w$, and let $T$ contain $x \vee \bar x$, $y \vee \bar y$, $w \to y$, $w \to \bar y$, $\neg y \vee \neg \bar y \vee w$, and, for every clause $c$ of $\psi$, the clause $c' \vee w$ where $c'$ replaces each negative literal $\neg v$ by $\bar v$. A model with $w$ false contains, besides its $X$-part, a genuine assignment $\tau$ to $Y$ satisfying $\psi$ together with the $X$-part. If some complete $X$-assignment $\sigma$ has no such $\tau$, the model $\sigma \cup Y \cup \bar Y \cup \{w\}$ is minimal; if every $\sigma$ has one, every model with $w$ true contains a complete $\sigma$ and is strictly above $\sigma \cup \tau$. Hence $\mathrm{CIRC}(T) \models \neg w$ iff $\forall X \exists Y\, \psi$ is true. Circumscription in description logics is a different setting and is not used.

Key unstated prerequisites needed before this node is ready for formalization:

- Minimal models with minimized, fixed and varying atoms, and the extended closed-world assumption.
- Nondeterministic polynomial-time machines with an $\mathsf{NP}$ oracle; $\Pi_2^p$-completeness of $\forall\exists$ quantified Boolean formulas.
- The theorem of Gelfond, Przymusinska and Przymusinski relating ECWA and circumscription.

## Depends on

- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Sources

- T. Eiter and G. Gottlob, "Propositional circumscription and extended closed-world reasoning are Pi2p-complete", Theoretical Computer Science 114(2) (1993), pp. 231–245, [doi:10.1016/0304-3975(93)90073-3](https://doi.org/10.1016/0304-3975%2893%2990073-3) (main theorems on circumscriptive inference and extended closed-world reasoning).
