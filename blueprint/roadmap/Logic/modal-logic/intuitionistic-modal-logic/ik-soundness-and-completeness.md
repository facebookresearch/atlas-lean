# Soundness and completeness of IK

For each intuitionistic modal formula $\varphi$, $\varnothing\vdash_{\mathrm{IK}}\varphi$ if and only if every standard IK birelational model validates $\varphi$. The model class here has a nonempty partially ordered set of worlds, a modal relation satisfying (F1) and (F2), and a persistent valuation. Falsity is forced nowhere, and the diamond uses an $R$-successor at the current world. This is the theorem-validity result (empty context).

## Proof sketch

The axioms are valid on the stated models and modus ponens and necessitation preserve validity. For completeness, Simpson's canonical model uses consistent prime IK theories ordered by inclusion. Its modal relation has $TRU$ precisely when $\Box\psi\in T$ implies $\psi\in U$ and $\chi\in U$ implies $\Diamond\chi\in T$, for all $\psi,\chi$. The prime lemma supplies the witnesses for the two frame conditions, and the canonical model lemma identifies forcing of a formula at a theory with membership in the theory. A formula not provable in IK is omitted by some prime theory, giving a countermodel.

## Depends on

- [Hilbert derivability in IK](ik-derivability.md)
- [IK birelational models and validity](ik-birelational-model.md)

## Proof depends on

None.

## Sources

- A. K. Simpson, [*The Proof Theory and Semantics of Intuitionistic Modal Logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/fp/courses/15816-s10/papers/Simpson94.pdf), PhD thesis, University of Edinburgh, 1994, §3.3, printed pp. 50–53 (model definition, Figure 3–6, and the IK canonical proof with Lemmas 3.3.2 and 3.3.3) and p. 56 (Theorem 3.3.4 with no additional schemata).
- G. Plotkin and C. Stirling, [*A Framework for Intuitionistic Modal Logics*](https://doi.org/10.1016/B978-0-934613-04-0.50032-6), TARK 1986, §1, pp. 400–403, Theorem 1.2(ii) and its frame, forcing and calculus definitions.
