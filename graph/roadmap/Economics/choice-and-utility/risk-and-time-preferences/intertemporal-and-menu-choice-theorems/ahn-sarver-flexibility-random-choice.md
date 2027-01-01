# Ahn–Sarver preference for flexibility and random choice

An ex ante ranking of menus and an ex post random choice rule share one subjective state space and one probability over it exactly when two consistency axioms link valuable additions to menus with positive choice probability, which also pins down the normalized tastes and their probabilities.

**Setting.** Let $Z$ be finite, $\Delta(Z)$ its lotteries, $\succsim$ a preference on nonempty finite menus $A\subseteq\Delta(Z)$, and $\rho$ a random choice rule assigning to each menu $A$ a probability $\rho_A$ on $A$. A DLR representation of $\succsim$ is $V(A)=\sum_{u\in S}\mu(u)\max_{p\in A}u(p)$ for a finite set $S$ of nonconstant expected-utility functions and $\mu$ with full support on $S$; a random expected utility representation of $\rho$ draws $u$ from $\mu$ and picks a $u$-maximizer in $A$. Between several maximizers a Gul–Pesendorfer (GP) tie-breaking rule decides: a second expected-utility function is drawn from a finitely additive probability that may depend on $u$ but not on the menu, and under which ties in any menu are null, and the $u$-maximizer that is best for it is picked. An arbitrary selection for each menu is not allowed.

**Theorem (Ahn and Sarver 2013).** Suppose $\succsim$ has a finite DLR representation and $\rho$ a random expected utility representation with GP tie-breaking. Then they admit a joint representation with the same state utilities and probabilities (and the GP tie-breaking rule) if and only if the following two conditions hold. For all $A$ and $p\notin A$, $A\cup\{p\}\succ A$ implies $\rho_{A\cup\{p\}}(p)>0$. Conversely, if there is $\varepsilon>0$ such that $\rho_{B\cup\{q\}}(q)>0$ whenever $d(p,q)<\varepsilon$ and $d_H(A,B)<\varepsilon$, then $A\cup\{p\}\succ A$. Here $d$ is the Euclidean metric on the simplex and $d_H$ the induced Hausdorff metric on menus.

In the joint representation the support of normalized nonconstant taste directions and the total probability on each such direction are unique.

## Expansion

- Show that $A\cup\{p\}\succ A$ exactly when some state of the DLR representation strictly prefers $p$ to every element of $A$.
- Show $\rho_{A\cup\{p\}}(p)>0$ exactly when, in some state of the random utility representation, $p$ is a maximizer that the tie-breaking rule selects with positive probability. Being a maximizer is not enough: a deterministic rule can give a tied maximizer zero share.
- Use the consistency axioms to match the two state spaces and their weights, then derive uniqueness.

## Depends on

- [Kreps preference-for-flexibility representation](kreps-preference-for-flexibility.md)
- [Random choice rule](../../stochastic-choice/stochastic-choice-and-random-utility/random-choice-rule.md)

## Proof depends on

- [Kreps preference-for-flexibility representation](kreps-preference-for-flexibility.md)

## Sources

- [Ahn and Sarver (2013), Preference for Flexibility and Random Choice, Econometrica 81](https://doi.org/10.3982/ecta10431)
