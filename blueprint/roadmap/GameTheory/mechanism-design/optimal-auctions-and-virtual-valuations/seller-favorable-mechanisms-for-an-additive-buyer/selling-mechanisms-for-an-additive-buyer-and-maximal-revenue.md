# Selling mechanisms for an additive buyer and maximal revenue

A seller with no costs sells $k \ge 1$ goods to a buyer with additive valuation $x = (x_1,\dots,x_k) \in \mathbb{R}^k_{\ge 0}$ drawn from a distribution $F$ on $\mathbb{R}^k_{\ge 0}$ (atoms and arbitrary supports allowed). A mechanism $(q,s)$ has $q : \mathbb{R}^k_{\ge 0} \to [0,1]^k$ and $s : \mathbb{R}^k_{\ge 0} \to \mathbb{R}$; the buyer's payoff is $b(x) = q(x)\cdot x - s(x)$. It is IR if $b(x) \ge 0$ for all $x$, and IC if $b(x) \ge q(y)\cdot x - s(y)$ for all $x,y$. The maximal revenue is $\mathrm{Rev}(F) = \sup \mathbb{E}_F[s(x)]$ over IC and IR mechanisms with measurable $s$. $F_2$ *first-order stochastically dominates* $F_1$ if $\mathbb{E}_{F_1}[u] \le \mathbb{E}_{F_2}[u]$ for every nondecreasing $u$.

An IC mechanism $(q,s)$ is *seller-favorable* if no IC mechanism $(\tilde q,\tilde s)$ with the same buyer payoff function has $\tilde s \ge s$ everywhere and $\tilde s(x) > s(x)$ for some $x$. A mechanism is *deterministic* if $q$ takes values in $\{0,1\}^k$; it is then described by a price $p_I$ for each set $I \subseteq \{1,\dots,k\}$ of goods, with $b(x) = \max_I (\sum_{i \in I} x_i - p_I)$, where $p_I = \infty$ for a set $I$ that is not offered, and it is *symmetric* if $p_I$ depends only on $|I|$. A *pricing function* for an IC mechanism $(q,s)$ is $p : [0,1]^k \to \mathbb{R} \cup \{\infty\}$ with $p(q(x)) = s(x)$ and $b(x) = \sup_g (g\cdot x - p(g))$ for every $x$; the mechanism is *submodular* if some pricing function satisfies $p(g) + p(g') \ge p(g \vee g') + p(g \wedge g')$ for all $g, g'$ in the range of $q$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sergiu Hart and Philip J. Reny, "Maximal Revenue with Multiple Goods: Nonmonotonicity and Other Observations", Theoretical Economics 10(3) (2015), 893–922, doi:10.3982/TE1517, Section 1 (Preliminaries, seller-favorable mechanisms, footnotes 10 and 14) and Section 2.3 (with footnote 23) (deterministic, symmetric and submodular mechanisms).
