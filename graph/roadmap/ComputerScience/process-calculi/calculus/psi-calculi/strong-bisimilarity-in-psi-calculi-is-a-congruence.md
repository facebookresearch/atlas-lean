# Strong bisimilarity in psi-calculi: congruence and structural laws

Bisimilarity for psi-calculi must account for what agents assert as well as what they do, and for environments that keep growing.

Its definition is therefore ternary: $P$ and $Q$ are compared under an environmental assertion $\Psi$, must have equivalent frames, must stay related under every extension of $\Psi$, and must simulate each other. For every psi-calculus, whatever its datatypes, this bisimilarity is preserved by the operators, under side conditions for restriction and input, and satisfies the expected structural laws.

**Definition.** A *bisimulation* is a ternary relation $\mathcal{R}$ on assertions and pairs of agents such that $\mathcal{R}(\Psi,P,Q)$ implies

1. static equivalence: $\Psi\otimes\mathcal{F}(P)\simeq\Psi\otimes\mathcal{F}(Q)$;
2. symmetry: $\mathcal{R}(\Psi,Q,P)$;
3. extension of arbitrary assertion: $\mathcal{R}(\Psi\otimes\Psi',P,Q)$ for all $\Psi'$;
4. simulation: for all $\alpha,P'$ with $\mathrm{bn}(\alpha)\#\Psi,Q$, if $\Psi\rhd P\xrightarrow{\alpha}P'$ then $\Psi\rhd Q\xrightarrow{\alpha}Q'$ and $\mathcal{R}(\Psi,P',Q')$ for some $Q'$.

$P\ \dot\sim_\Psi\ Q$ if some bisimulation contains $(\Psi,P,Q)$, and $\dot\sim$ is $\dot\sim_{\mathbf{1}}$. Strong congruence $P\sim_\Psi Q$ means $P\sigma\ \dot\sim_\Psi\ Q\sigma$ for every sequence $\sigma$ of substitutions; $\sim$ is $\sim_{\mathbf{1}}$.

**Theorem.** In every psi-calculus with valid parameters:

1. $\dot\sim$ coincides with context bisimilarity, the largest binary relation requiring equivalent frames, symmetry, closure under $(\!|\Psi|\!)\mid\cdot$ on both sides, and simulation in the environment $\mathbf{1}$ for all actions $\alpha$ with $\mathrm{bn}(\alpha)\#Q$.
2. For every $\Psi$, $\dot\sim_\Psi$ is preserved by parallel composition with any $R$, by restriction $(\nu a)$ when $a\#\Psi$, by replication, by case (componentwise), and by output prefix; it is preserved by input prefix $\underline{M}(\lambda\tilde a)N.\cdot$ when $\tilde a\#\Psi$ and the bodies are bisimilar under every substitution $[\tilde a:=\tilde L]$.
3. $\sim_\Psi$ is a congruence for every $\Psi$.
4. $\sim$ satisfies $P\sim P\mid\mathbf{0}$; $P\mid(Q\mid R)\sim(P\mid Q)\mid R$; $P\mid Q\sim Q\mid P$; $(\nu a)\mathbf{0}\sim\mathbf{0}$; $P\mid(\nu a)Q\sim(\nu a)(P\mid Q)$ if $a\#P$; $\overline{M}N.(\nu a)P\sim(\nu a)\overline{M}N.P$ if $a\#M,N$; $\underline{M}(\lambda\tilde x)N.(\nu a)P\sim(\nu a)\underline{M}(\lambda\tilde x)N.P$ if $a\#\tilde x,M,N$; $\mathbf{case}\ \tilde\varphi:\widetilde{(\nu a)P}\sim(\nu a)\,\mathbf{case}\ \tilde\varphi:\tilde P$ if $a\#\tilde\varphi$; $(\nu a)(\nu b)P\sim(\nu b)(\nu a)P$; and $!P\sim P\mid\,!P$.

The source reports that these results were formalized and checked in Nominal Isabelle.

**Why clause 3 is needed.** Consider a psi-calculus with a condition $\top$ entailed by every assertion, so that $+$ is definable by case, with a condition $\varphi$ that $\mathbf{1}$ does not entail and an assertion $\Psi$ that entails it, and with prefixes $\beta$ and $\gamma$ that have different actions and are enabled under every assertion (each subject is channel-equivalent to itself under every assertion). Let $P=\beta.\beta.\mathbf{0}+\beta.\mathbf{0}+\beta.\mathbf{if}\ \varphi\ \mathbf{then}\ \beta.\mathbf{0}$ and $Q=\beta.\beta.\mathbf{0}+\beta.\mathbf{0}$. They are not bisimilar: after $P$ takes its third branch, no derivative of $Q$ matches $\mathbf{if}\ \varphi\ \mathbf{then}\ \beta.\mathbf{0}$ in all extended environments. If clause 3 were replaced by quantifying over environments only at the top level, $P$ and $Q$ would be equated, and the equivalence would fail to be preserved by parallel composition: in parallel with $\gamma.(\!|\Psi|\!)$, the move of $P$ to its third branch cannot be matched by $Q$.

**Limits.** If some assertion is inconsistent (entails every condition), clause 3 forces bisimilar agents to agree even in that environment; for example the agent $(\nu a)a.\mathbf{0}$, a single prefix whose subject is the restricted name $a$, is then not bisimilar to $\mathbf{0}$, since an inconsistent assertion makes all names channel-equivalent and so gives it actions with every other name as subject. Without weakening of entailment, $\mathbf{if}\ \varphi\ \mathbf{then}\ \beta.\mathbf{if}\ \varphi\ \mathbf{then}\ \beta.\mathbf{0}$ and $\mathbf{if}\ \varphi\ \mathbf{then}\ \beta.\beta.\mathbf{0}$ are in general not bisimilar; with weakening they are.

## Depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)

## Proof depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)

## Expansion

The source proves Theorem 5.5(1), the hardest case, with Lemmas 5.9-5.13 (finding channel-equivalent subjects with fresh names, rewriting subjects, switching the assertion that derives a transition, and invariance of bisimilarity under assertion equivalence). A good expansion adds these lemmas as their own pages and lists them as proof prerequisites of part 2; parts 3 and 4 then follow as in the source. The source gives the full proofs of Theorems 5.3 and 5.5–5.8 in M. Johansson, *Psi-calculi: a Framework for Mobile Process Calculi*, PhD thesis, Uppsala University, May 2010 (cited in §5.2, p. 38).

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", *Logical Methods in Computer Science* 7(1:11) (2011), 1–44, doi:[10.2168/LMCS-7(1:11)2011](https://doi.org/10.2168/LMCS-7(1:11)2011), §5.1: Definition 5.1 (bisimulation) and the examples after it (necessity of clause 3; the effect of weakening; inconsistent assertions and the agent $(\nu a)a.0$), Definition 5.2 (context bisimulation, with the freshness condition $\mathrm{bn}(\alpha)\#Q$ in its simulation clause, p. 33) and Theorem 5.3 (context bisimilarity); §5.2: Theorem 5.5 (preservation by operators, with $a\#\Psi$ for restriction and $\tilde a\#\Psi$ for input), the remark that further proofs are in [Joh10] (p. 38), Definition 5.6, Theorem 5.7 (congruence), Theorem 5.8 (structural laws); §1 and §6 (formalization in Nominal Isabelle); §2.4 (the abbreviation $P+Q$ via case with $\top$).
