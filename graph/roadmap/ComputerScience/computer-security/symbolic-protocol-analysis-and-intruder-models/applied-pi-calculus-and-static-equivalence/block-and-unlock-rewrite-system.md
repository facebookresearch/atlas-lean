# The block-and-unlock rewrite system for binary word pairs

Let $n\ge 1$ be an integer and index a set of $n$ pairs of nonempty words over $\{a,b\}$ as $(\alpha_i,\beta_i)$ for $1\le i\le n$. Use pairwise distinct unary symbols $a,b,g_1,\ldots,g_n,\mathit{locked},\mathit{unlocked}$ and one quaternary symbol $f$, together with a countable set of free constants. For a binary word $w=\gamma_1\cdots\gamma_m$ and a term $t$, write $\widetilde{w}(t)=\gamma_1(\cdots\gamma_m(t)\cdots)$, interpreting each letter as its unary symbol and setting $\widetilde{w}(t)=t$ for the empty word. The block-and-unlock system $R$ consists of the following block rule for every $1\le i\le n$ and the single unlock rule on the second line. The variables $x,y,z,k$ are distinct.

$$
\begin{aligned}
f(\widetilde{\alpha}_i(x),g_i(y),\widetilde{\beta}_i(z),\mathit{unlocked}(k)) &\to f(x,y,z,\mathit{unlocked}(k)),\\
f(x,y,x,\mathit{locked}(\mathit{unlocked}(z))) &\to f(x,y,x,\mathit{unlocked}(z)).
\end{aligned}
$$

## Depends on

- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)

## Proof depends on

None.

## Sources

- Carter Bunch, Saraid Dwyer Satterfield, Serdar Erbatur, Andrew M. Marshall and Christophe Ringeissen, "Knowledge Problems in Protocol Analysis: Extending the Notion of Subterm Convergent", Logical Methods in Computer Science 22(2), Article 15 (2026), doi:10.46298/lmcs-22(2:15)2026, arXiv:2401.17226v5, Section 4, proof of Lemma 4.1, pp. 15:12–15:13.
