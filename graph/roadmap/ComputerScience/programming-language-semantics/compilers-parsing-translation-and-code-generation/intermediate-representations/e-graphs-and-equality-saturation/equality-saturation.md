# Equality saturation

Given a term $t$ and a set $R$ of rewrite rules $\ell \to r$ between patterns, *equality saturation* builds the [e-graph](e-graphs.md) of $t$, with one e-class for each distinct subterm of $t$, then repeatedly applies every rule of $R$ to the e-graph, by e-matching its left-hand side and merging each match with the corresponding instance of its right-hand side, as described with the [e-graph operations](congruence-and-hashcons-invariants-of-e-graphs.md), until no application adds an e-node or merges two e-classes (the e-graph is then *saturated*) or a limit is reached. The [congruence and hashcons invariants](congruence-and-hashcons-invariants-of-e-graphs.md) are both restored after every merge or, when each round of applications first finds all matches and then applies them, once at the end of the round, by a *rebuild*: it updates the hashcons and merges the e-classes of e-nodes that have become congruent, which [restores the congruence invariant](rebuilding-restores-the-congruence-invariant.md). When a round applies its matches only after finding them all, an $\mathrm{add}$ that follows a merge of the round can find the hashcons invariant broken and create an e-class for an e-node that is congruent to a stored one; the rebuild at the end of the round merges the two e-classes. Finally *extraction* selects, from the e-class of $t$, a represented term of least cost for a given cost function, provided the cost attains a minimum on the terms that e-class represents, as it does for costs with values in $\mathbb{N}$. Otherwise there may be no optimal term: if the e-class represents exactly $a, f(a), f(f(a)), \dots$, the cost $1/(n + 1)$ of $f^n(a)$ has no minimum. Applications are additive: no e-node is removed, so every term represented at some point remains represented, and terms represented by one e-class are equal modulo the equations $\ell = r$ of $R$.

## Depends on

- [E-graphs](e-graphs.md)
- [Congruence and hashcons invariants of e-graphs](congruence-and-hashcons-invariants-of-e-graphs.md)
- [Rebuilding restores the congruence invariant](rebuilding-restores-the-congruence-invariant.md)

## Proof depends on

None.

## Sources

- M. Willsey, C. Nandi, Y. R. Wang, O. Flatt, Z. Tatlock and P. Panchekha, "egg: Fast and extensible equality saturation", *Proceedings of the ACM on Programming Languages* 5(POPL), Article 23, 2021, doi:10.1145/3434304 (not read; unverified), author copy arXiv:2004.03082v3 (2020) <https://arxiv.org/abs/2004.03082>, Section 2.1.3 (applying rewrites, saturation, and the remark that add and merge need further steps to keep the congruence invariant), Section 2.2 (the equality saturation workflow, Figure 3 with its caption, extraction) and Section 3.3 with Figure 5 (the invariants kept after each merge, or restored once at the end of an iteration that finds all matches before it applies any). By Section 2.1.2 the invariants are the congruence and the hashcons invariant together. Section 3.1 says that add needs the hashcons invariant for its check and that a merge can break both invariants. In the second listing of Figure 5 the applications of an iteration break the invariants for a time (line 12). The rebuild is Figure 4 in Section 3.2: lines 38 to 43 update the hashcons and lines 45 to 53 merge the parents that have become congruent.
- R. Tate, M. Stepp, Z. Tatlock and S. Lerner, "Equality saturation: a new approach to optimization", *POPL 2009*, ACM, 2009, cited by Willsey et al. as the origin of equality saturation.
