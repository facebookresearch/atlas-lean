# Stability and preference alignment

When preferences come from dividing coalition output by a sharing rule, stable coalition structures exist for every production profile exactly when the induced preferences are pairwise aligned.

**Setting.** Let $N$ be a finite set of agents; every nonempty $S\subseteq N$ is a feasible coalition. A production profile $f$ assigns an output $f(S)\in\mathbb{R}$ to each coalition. A sharing rule gives, for each coalition $S$ and $i\in S$, a continuous strictly increasing $\varphi_i^S:\mathbb{R}\to\mathbb{R}$ with $\sum_{i\in S}\varphi_i^S(y)=y$; agent $i$ ranks $S\succeq_i^fS'$ iff $\varphi_i^S(f(S))\ge\varphi_i^{S'}(f(S'))$. A partition $\pi$ of $N$ is stable if no coalition $T$ has $T\succ_i^f\pi(i)$ for every $i\in T$, where $\pi(i)$ is the block containing $i$.

**Definition (Pairwise alignment).** A profile is pairwise aligned if for all agents $i\neq j$ and coalitions $S,S'$ containing both, $S\succeq_iS'$ iff $S\succeq_jS'$.

**Theorem (Pycia 2012).** Under the regularity conditions on sharing rules in the source, the following are equivalent for a sharing rule: (a) for every production profile inducing strict preferences, a stable partition exists; (b) for every such profile, the induced preferences are pairwise aligned. The analogous equivalence holds for many-to-one matching with peer effects.

Equal sharing, $\varphi_i^S(y)=y/|S|$ with $|S|\ge1$, is pairwise aligned, since all members of a coalition rank coalitions by output per member.

## Expansion

- Sufficiency: under pairwise alignment for all profiles, rule out preference cycles across coalitions and build a stable partition by repeatedly extracting a coalition that is top for its members among remaining agents.
- Necessity: from a misaligned pair of coalitions, vary production to build a profile with a blocking cycle and no stable partition.
- Transfer both arguments to many-to-one matching with peer effects.

## Depends on

None.

## Proof depends on

None.

## Sources

- Pycia, Stability and Preference Alignment in Matching and Coalition Formation, Econometrica 80 (2012). Working-paper version: [Stability and Preference Alignment in Matching and Coalition Formation, SSRN 2010](https://doi.org/10.2139/ssrn.1688803)
