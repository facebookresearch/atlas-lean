# Enzyme compartment model explosion threshold

This page studies one compartment model with an enzyme. Its internal chemistry is explosive, and its compartments fragment at a rate equal to their substrate count. The page asks how the share of substrate that stays with the enzyme at each fragmentation decides whether the compartment model explodes.

**Setting.** A population of compartments is modelled as a continuous-time Markov chain. Each compartment holds $e$ molecules of an enzyme $E$ and $s$ molecules of a species $S$. These counts evolve independently in each compartment by a stochastic mass-action reaction network, the internal chemistry, with $\alpha>0$:

- the reaction $0\xrightarrow{1}S$ adds one $S$ at rate $1$;
- the reaction $E+2S\xrightarrow{2\alpha}E+3S$ adds one $S$ at rate $2\alpha\,e\binom s2=\alpha es(s-1)$.

So in state $(e,s)$ the count $s$ rises by one at total rate $1+\alpha es(s-1)$.

The only compartment-level reaction is fragmentation $C\to2C$. Its rate $S_C$ is the number $s$ of $S$ molecules in the compartment. The compartment is replaced by two daughters whose contents add up to its own, split by a splitting law. There is no inflow, exit or coagulation of compartments.

The coarse-grained state records how many compartments have each content vector $(e,s)$. The Markov chain of this state is the compartment model. A Markov chain is *explosive* if, from some initial state, it makes infinitely many transitions in a finite time with positive probability. It is *non-explosive* otherwise. The internal chemistry is called explosive from a state when the chain of that chemistry alone, in one compartment, started there, explodes with positive probability.

For each $e\ge2$, $r(e)$ denotes a number less than one. $\mathrm{Binomial}(s,p)$ is the number of successes in $s$ independent trials, each with success probability $p$.

**Theorem.** Take species $E$ (enzyme) and $S$, internal chemistry $0\xrightarrow{1}S$, $E+2S\xrightarrow{2\alpha}E+3S$ ($\alpha>0$), which is explosive from every state with at least one enzyme, and fragmentation $C\to2C$ at rate $S_C$. For $p\in(0,1)$ let $\psi_p$ be a splitting law under which (i) daughters' contents never exceed the parent's, (ii) a compartment with $e\ge2$ enzymes keeps all of them in one daughter with probability at most $r(e)<1$, and (iii) a compartment with one enzyme and $s$ copies of $S$ gives the enzyme's daughter a $\mathrm{Binomial}(s,p)$ number of them. Then the compartment model is explosive if $p>e^{-\alpha}$ and non-explosive if $p<e^{-\alpha}$.

So explosive internal chemistry need not make the compartment model explosive. It is open whether non-explosive chemistry always gives a non-explosive compartment model. The case $p=e^{-\alpha}$ is also open. Both questions are posed as conjectures.

## Expansion

Content dependence matters because fragmentation acts exactly where $S$ is abundant. A compartment whose $S$-count is exploding fragments ever faster. Each fragmentation carries only a $\mathrm{Binomial}(s,p)$ share of $S$ along with the enzyme. So whether the enzyme's compartment keeps enough $S$ to explode depends on how $p$ compares with $e^{-\alpha}$.

## Sources

- D. F. Anderson, A. S. Howells, D. Rojas La Luz, "Stochastic reaction networks within interacting compartments with content-dependent fragmentation", *Bulletin of Mathematical Biology* 88(7) (2026), 106, Proposition 3.12, <https://doi.org/10.1007/s11538-026-01659-7> (preprint arXiv:2511.10223).
