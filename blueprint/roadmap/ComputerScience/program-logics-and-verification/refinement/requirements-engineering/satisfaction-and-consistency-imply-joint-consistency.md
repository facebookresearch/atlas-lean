# A satisfying, consistent specification is consistent with the requirements

Zave and Jackson observe that their two formal completion proofs, satisfaction and consistency, together show that specification, domain knowledge and requirements are mutually consistent. The point is that consistency of the requirements need not be checked separately once both proofs exist.

**Lemma.** Let $S$, $K$, $R$ be sets of properties over a set of behaviours $\mathcal{B}$, as in the satisfaction argument. If $S \cup K \models R$ and $S \cup K$ is consistent, then $S \cup K \cup R$ is consistent. More precisely, every behaviour satisfying $S \cup K$ satisfies $S \cup K \cup R$.

**Proof.** Let $b \in \bigcap (S \cup K)$, which exists by consistency. By $S \cup K \models R$, $b \in \bigcap R$. Hence $b \in \bigcap(S \cup K) \cap \bigcap R = \bigcap (S \cup K \cup R)$. $\square$

**Both hypotheses are needed.**

- Without consistency the entailment is vacuous: if $S \cup K$ is inconsistent then $S \cup K \models R$ for every $R$, including $R = \{\emptyset\}$, a requirement no behaviour meets, and $S \cup K \cup R$ is inconsistent.
- Without entailment, consistency need not carry over: on a one-element behaviour space $\{b\}$, let $S=K=\emptyset$ and $R=\{\emptyset\}$. The behaviour $b$ satisfies $S\cup K$, but no behaviour satisfies $R$, so $S\cup K\cup R$ is inconsistent.

The converse also fails: with behaviours the truth assignments to $a,m,b$, let $K=\emptyset$, $S=\{a\to m\}$ and $R=\{a\to b\}$. All false witnesses joint consistency, but $a=m=\mathrm{true}$ and $b=\mathrm{false}$ witnesses failure of entailment. Existence of one joint model is not the universal hypothesis used in the proof.

## Depends on

- [Requirements satisfaction argument (Zave–Jackson)](requirements-satisfaction-argument.md)

## Proof depends on

- [Requirements satisfaction argument (Zave–Jackson)](requirements-satisfaction-argument.md)

## Sources

- Pamela Zave and Michael Jackson, "Four Dark Corners of Requirements Engineering", *ACM Transactions on Software Engineering and Methodology* 6(1):1–30, January 1997, [source text](https://doi.org/10.1145/237432.237434): Section 6.3, "Completion", criterion (5) and the sentence following it ("the two proofs together imply that S, K, and R are consistent with each other"); read in the authors' preprint of 16 July 1996, p. 30, [source text](https://www.pamelazave.com/4dc.pdf). The proof and the two counterexamples are written out here.
