# Relative-frequency PCFG estimates are tight

Let $G$ be a context-free grammar with start symbol $S$ and let a treebank be a nonempty finite
multiset of finite parse trees of $G$ rooted at $S$. For each nonterminal $A$ that occurs in the treebank,
set the probability of a production $A \to \alpha$ to its number of occurrences divided by the total
number of occurrences of productions with left side $A$; productions of nonterminals that do not occur
are dropped (or given any probabilities, which does not affect the result). The resulting PCFG,
restricted to the nonterminals that occur, is tight: the probabilities of its finite derivations from
$S$ sum to $1$.

## Depends on

- [Context-free languages](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Normalized PCFG](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md)

## Proof depends on

None.

## Expansion

- Define a probabilistic context-free grammar as a [context-free grammar](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) $G=(V,T,R,S)$ with [normalized](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md) rule weights $p:R\to[0,1]$; the map $p$ induces a probability distribution on the (possibly infinite) parse trees, and the grammar is tight when the set $\Omega$ of finite parse trees has probability $1$ (Chi and Geman, 1998, §1, p. 299, §2, equation (1), p. 300, and §3, p. 303).
- Prove that, for the relative-frequency probabilities $\hat p$ of a treebank, every derivation from $S$ that reaches a nonterminal not occurring in the treebank has $\hat p$-probability $0$, whatever probabilities are given to the productions of such nonterminals (Chi and Geman, 1998, §2, footnote 3, p. 301).
- Prove that if $q_A$ is the probability that a derivation tree rooted at $A$ fails to terminate and $n_B(\alpha)$ is the number of occurrences of $B$ in the string $\alpha$, then $q_A\le\sum_{B\in V}\sum_{\alpha:(A\to\alpha)\in R}p(A\to\alpha)\,n_B(\alpha)\,q_B$ for every $A\in V$ (Chi and Geman, 1998, §3, proof of the Theorem, p. 303).
- Prove that for the relative-frequency probabilities $\hat p$ of a treebank $\omega_1,\dots,\omega_n$, with $q_A$ computed under $\hat p$, $q_A\sum_{i=1}^nF(A;\omega_i)\le\sum_{B\in V}q_B\sum_{i=1}^n\sum_{\alpha:(A\to\alpha)\in R}n_B(\alpha)\,f(A\to\alpha;\omega_i)$ for every nonterminal $A$ occurring in the treebank, where $F(A;\omega)$ is the number of instances of $A$ in $\omega$ and $f(A\to\alpha;\omega)$ is the number of occurrences of the production $A\to\alpha$ in $\omega$ (Chi and Geman, 1998, §3, proof of the Theorem, p. 303).
- Prove that $\sum_{A\in V}q_A\sum_{i=1}^n\big(F(A;\omega_i)-\tilde F(A;\omega_i)\big)\le0$, where $\tilde F(A;\omega)$ is the number of non-root instances of $A$ in $\omega$ (Chi and Geman, 1998, §3, proof of the Theorem, p. 304).
- Prove that every parse tree $\omega$ rooted at $S$ has $\tilde F(A;\omega)=F(A;\omega)$ for $A\ne S$ and $\tilde F(S;\omega)<F(S;\omega)$ (stated without proof in Chi and Geman, 1998, §3, proof of the Theorem, p. 304).

## Sources

- Z. Chi and S. Geman, *Estimation of probabilistic context-free grammars*, Computational Linguistics 24(2) (1998) 299–305: the relative-frequency (maximum-likelihood) estimator from a sample of finite parse trees (Section 2, Eq. (3)) and the Theorem of Section 3 that it is tight, null and unit productions allowed. <https://aclanthology.org/J98-2005.pdf>
