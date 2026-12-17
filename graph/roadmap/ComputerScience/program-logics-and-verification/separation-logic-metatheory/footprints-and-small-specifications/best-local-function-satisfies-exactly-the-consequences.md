# The best local function of a specification satisfies exactly its semantic consequences

A statement holds for the best local function of a specification exactly when it follows semantically from the
specification.

**Lemma.** Let $(\Sigma, \bullet, u)$ be a separation algebra, with local functions, statements, specifications, satisfaction
$f \models (p, q)$ and semantic consequence $\varphi \models (p, q)$ as in
[soundness of consequence between specifications](soundness-of-consequence-between-specifications.md). For a specification
$\varphi$, let $\mathrm{bla}[\varphi] : \Sigma \to P(\Sigma)^\top$, with $P(\Sigma)^\top$ ordered as for
[local actions](../abstract-separation-logic/local-actions.md), send each state $\sigma$ to the meet in $P(\Sigma)^\top$ of the
sets $\{\sigma'\} \ast q$, taken over all statements $(p, q) \in \varphi$ and all ways of writing $\sigma = \sigma' \bullet \sigma''$
with $\sigma'' \in p$, an empty meet being $\top$. Then for all predicates $p$ and $q$,

$$\mathrm{bla}[\varphi] \models (p, q) \iff \varphi \models (p, q).$$

## Depends on

- [Soundness of consequence between specifications](soundness-of-consequence-between-specifications.md)
- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

None.

## Expansion

- Prove that $\mathrm{bla}[\varphi]$ is a local function that satisfies $\varphi$, and that every local function $f$ satisfying
  $\varphi$ has $f(\sigma) \sqsubseteq \mathrm{bla}[\varphi](\sigma)$ for every state $\sigma$ (Raza and Gardner, 2009,
  arXiv:0903.1032v2, §2.2, Lemma 2.18 and its proof, p. 8).

## Sources

- M. Raza and P. Gardner, "Footprints in local reasoning", *Logical Methods in Computer Science* 5(2:4), 2009, <https://doi.org/10.2168/LMCS-5(2:4)2009>, arXiv:0903.1032v2 <https://arxiv.org/abs/0903.1032v2>, read in this version, which carries the journal's header and pagination: §2.2, Definitions 2.15 and 2.17, and Lemmas 2.18 and 2.19 with their proofs, pp. 7–9.
