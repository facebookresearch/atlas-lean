# Asynchronous program

An asynchronous program $(D, \Sigma, \Sigma_i, (L_\sigma)_{\sigma \in
\Sigma}, R, d_0, \mathbf{m}_0)$ over a finite set $D$ of global states, a finite nonempty set
$\Sigma$ of handler names and a finite alphabet $\Gamma$ of letters consists of a context-free
language $L_\sigma$ over $\Gamma$ for each handler name $\sigma$, the words the handler can execute
(the source generates them all from one context-free grammar $G$, as the languages of its
nonterminals $X_\sigma$); a regular grammar $R$ over $\Gamma$ whose nonterminals are the global
states, given by its finite set of productions, each of the form $d \to a \cdot d'$ or $d \to
\varepsilon$; an initial global state $d_0$; and an initial multiset $\mathbf{m}_0$ of pending
handler instances.

A program without cancel takes $\Gamma = \Sigma \cup \Sigma_i$ (the sum `H ⊕ I`); a program with
cancel takes $\Gamma = \Sigma_i \cup \Sigma \cup \bar\Sigma$ (`CancelLetter H I`).
