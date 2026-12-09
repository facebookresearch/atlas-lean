# Membership reduces to simple GRAMMAR feasibility

Can restricting the GRAMMAR constraint to simple grammars make deciding whether it has a solution (detecting disentailment) easier than context-free membership? This page relates a membership question for a grammar in Greibach normal form to the feasibility of a GRAMMAR constraint over a simple grammar. Simple grammars are deterministic and LL(1).

Use the [GRAMMAR constraint](grammar-constraint.md). A grammar $G=\langle N,T,P,S\rangle$ has nonterminals $N$, terminals $T$, productions $P$ and start symbol $S$. Its language $L(G)$ is the set of terminal strings derivable from $S$. $\mathrm{GRAMMAR}(G,[X_1,\dots,X_n])$ holds for an assignment of the variables $X_1,\dots,X_n$ iff the string that the assignment forms belongs to $L(G)$. For finite sets $D_1,\dots,D_n$, the Cartesian product language is $L(R_{D_1,\dots,D_n})=\{a_1a_2\cdots a_n : a_1\in D_1,\dots,a_n\in D_n\}$. Grammars have no empty productions, and $|G|=\sum_{A\to\alpha}|A\alpha|$, summed over the productions. A grammar is in [Greibach normal form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/greibach-normal-form/is-greibach-normal-form.md) when every production has the form $A\to a\alpha$ with $a$ a terminal and $\alpha$ a string of nonterminals. It is **simple** when, moreover, for every nonterminal $A$ and terminal $a$ there is at most one production $A\to a\alpha$.

**Theorem.** Let $G$ be a grammar in Greibach normal form and $s$ a word of length $n$. In $O(|G|)$ time one can construct a simple grammar $G'$, and in $O(|G|n)$ time a Cartesian product language $L(R_{D_1,\dots,D_n})$, such that $L(G')\cap L(R_{D_1,\dots,D_n})\ne\emptyset$ iff $s\in L(G)$, that is, iff $\mathrm{GRAMMAR}(G',[X_1,\dots,X_n])$ with domains $D_1,\dots,D_n$ has a solution. The construction is linear in $n$ once the grammar is fixed; it is not linear jointly in the grammar and the string. So, for grammars in Greibach normal form, detecting disentailment of GRAMMAR, even restricted to simple grammars, is at least as hard as membership.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): the constraint, Cartesian product languages and grammar size.
- [Greibach normal form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/greibach-normal-form/is-greibach-normal-form.md): the input form in the reduction.

## Proof depends on

None.

## Expansion

Number the productions of $G$. For the $j$-th production $A\to a\alpha$, add a new terminal $(a,j)$ and the production $A\to(a,j)\alpha$ to $G'$. $G'$ is simple because distinct productions get distinct terminals. Let $D_i=\{(a,j):a=s_i\}$, where $s_i$ is the $i$-th letter of $s$. A word of $L(G')$ in the product language spells $s$ after the indices are erased, and it records, letter by letter, a leftmost derivation of $s$ in $G$. Conversely, a derivation of $s$ labels each letter by the production that produced it.

The source adds two remarks that are not part of the statement. First, Lee's connection between context-free parsing and Boolean matrix multiplication suggests a quadratic lower bound. Lee's reduction applies to parsers that report which substrings derive which nonterminals, not to bare membership, so no unconditional lower bound follows. Second, converting an arbitrary grammar to Greibach normal form costs a polynomial in $|G|$ (cited from Blum and Koch), and that conversion is needed to apply the theorem to arbitrary grammars. Simple languages are contained in the deterministic and in the LL(1) languages, so the theorem applies to those classes too.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, "Restricted global grammar constraints", *Principles and Practice of Constraint Programming – CP 2009*, Lecture Notes in Computer Science 5732 (2009), 501–508, doi:10.1007/978-3-642-04244-7_40. Theorem 1 and Corollary 1, §3 of arXiv:0906.5233v1, [https://arxiv.org/abs/0906.5233v1](https://arxiv.org/abs/0906.5233v1).
