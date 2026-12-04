# Frontier: menu size and what remains open

[Course home](README.md) · Previous: [Multidimensional mechanisms](multidimensional.md) · Next: [Problem sets](problem-sets.md)

Lesson 14 bounded what a menu of $m$ entries can earn relative to the bundle. The research question below asks how many entries are needed to come close to the optimum for **every** product law. It is stated as its source poses it, with its date; what is known around it is listed separately from what is not.

## Status first

*As posed in the source (Babaioff, Gonczarowski and Nisan, arXiv:1604.06580v4, 2021; Games and Economic Behavior 134, 2022): open. This course does not certify the present status. Recheck later literature before relying on it; this note was written on December 4, 2026.* The roadmap records the same question with the same caution: [Menu-size complexity of revenue approximation](../../../blueprint/roadmap/GameTheory/mechanism-design/menu-size-complexity-of-revenue-approximation.md).

## The question

One additive buyer, $n$ goods, values $x\in\mathbb{R}_{\ge0}^n$ drawn from a product law $F=F_1\times\dots\times F_n$ of arbitrary distributions on $\mathbb{R}_{\ge0}$. A mechanism is an incentive-compatible, individually rational menu of lotteries with prices. Let $\mathrm{Rev}_C(F)$ be the best revenue from menus with at most $C$ entries and $\mathrm{Rev}(F)$ the optimal revenue. The *revenue approximation complexity* $C(n,\varepsilon)$ is the least $C$ with $\mathrm{Rev}_C(F)\ge(1-\varepsilon)\,\mathrm{Rev}(F)$ for **every** such product law (Definition 1.2 of the source).

> **Open Problem 1.6.** For every $\varepsilon>0$, is there $d(\varepsilon)$ with $C(n,\varepsilon)\le O(n^{d(\varepsilon)})$? The source also asks the weaker quasi-polynomial version, $C(n,\varepsilon)\le O\big(2^{(\log n)^{d(\varepsilon)}}\big)$.

## What is proved around it

Three results of the same paper, which answer three different questions:

| Result | Statement | What it does **not** settle |
| --- | --- | --- |
| Theorem 1.1 | For every $n$ and $\varepsilon>0$, $C(n,\varepsilon)$ is finite; quantitatively $C(n,\varepsilon)\le(\log n/\varepsilon)^{O(n)}$. | The bound is exponential in $n$. A finite bound for each fixed $n$ is not a polynomial bound in $n$. |
| Theorem 1.3 | For every $\varepsilon>0$ there is $d(\varepsilon)$ such that menus of size $n^{d(\varepsilon)}$ earn at least $(1-\varepsilon)$ of the revenue from **selling the goods separately**. | The benchmark is separate sale, not the optimum. Combined with constant-factor results this gives a constant fraction of the optimum (Corollary 1.4), not $1-\varepsilon$. |
| Theorem 1.5 | $C(n,1/n)\ge2^{\Omega(n)}$. | This is the case $\varepsilon=1/n$, which shrinks with $n$. It rules out a bound polynomial jointly in $n$ and $1/\varepsilon$. It does not rule out a bound polynomial in $1/\varepsilon$ for each fixed $n$, with exponent or constant depending on $n$, and it says nothing about a fixed $\varepsilon$. |

The source reports that Kothari, Mohan, Schvartzman, Singla and Weinberg (2019) give a positive answer to a unit-demand, symmetric-menu-size variant of the second (quasi-polynomial) part of Open Problem 1.6, and that the additive case stays open even in that model. A result for unit-demand buyers, or for a more permissive size measure, does not answer the question above.

## A proved partial result: finite support

**Proposition F.1.** *Let the buyer's value vector take finitely many values $x^1,\dots,x^K$ with positive probabilities, and let $M$ be an optimal menu, with ties broken in the seller's favor. Then the menu $M'$ consisting of the entries chosen by $x^1,\dots,x^K$ under $M$, plus the free opt-out, has at most $K$ paid entries and earns the same revenue.*

*Proof.* (i) *An optimum exists.* With $K$ types, an incentive-compatible, individually rational direct mechanism is a vector of $K$ lotteries in $[0,1]^n$ and $K$ prices satisfying finitely many linear inequalities, and revenue is linear. The program is feasible (sell nothing) and bounded above (participation caps each price by $\sum_jx^k_j$), so it attains its maximum; by the taxation principle the optimal direct mechanism is a menu $M$. (ii) *Restriction keeps every chosen entry optimal.* Each type $x^k$ chose an entry $e_k$ that was utility-maximizing in $M$. $M'\subseteq M\cup\{\text{opt-out}\}$ still contains $e_k$, so $e_k$ is utility-maximizing in $M'$ as well. (iii) *Revenue.* Under seller-favorable ties, $x^k$ picks in $M'$ a maximizer with the highest price; $e_k$ is among the maximizers, so the price paid is at least that of $e_k$. Revenue does not fall, and since $M$ was optimal it does not rise either.

Two claims are separate here. Part (i) is an existence claim for the finite program, proved by the linear-programming argument above; it is not a library result. Without an optimum, the following holds. Any incentive-compatible, individually rational mechanism for these $K$ types is, by the revelation principle, a direct mechanism; its $K$ entries and the opt-out form a menu with at most $K$ paid entries, and under seller-favorable ties that menu earns **weakly greater** revenue. Each type's original entry is still a utility maximizer in the menu, but not necessarily the highest-priced one, so a type may now pay more. For example, with two goods and two equally likely types of values $(1,0)$ and $(1,1)$, the direct mechanism that gives the first type nothing at price $0$ and the second type good 1 at price $1$ is incentive compatible and individually rational (every type is indifferent between the two entries) and earns $\tfrac12$; the menu of its two entries, under seller-favorable ties, sells good 1 at price $1$ to both types and earns $1$. Conversely every menu is an incentive-compatible, individually rational mechanism, so the supremum of revenue over menus with at most $K$ paid entries equals the supremum over all incentive-compatible, individually rational mechanisms, whatever the original mechanism's message space. Equal revenue for a particular mechanism holds when it is optimal, as in Proposition F.1, or when its own selection already breaks ties toward the higher price; equality of suprema alone does not give a maximizing menu, which is what (i) adds.

Two limits of the statement. First, the bound $K$ depends on the law; it is not uniform over product laws, and a continuous law has no finite $K$. Second, the conclusion uses seller-favorable tie-breaking: if a type is indifferent between two entries of $M'$ and the tie is broken against the seller, the revenue of $M'$ can fall. What survives every tie rule is weaker: $M'$ has at most $K$ paid entries under which each supported type's original entry is still weakly optimal.

## What this course does not claim

- No result in the status table is a theorem of the course; Proposition F.1 is. Each result in the table is attributed to its source, and the status line is the source's.
- The worked numbers of Lesson 14 (the lottery menu earning $\tfrac{61}{18}$ against the deterministic $\tfrac{10}{3}$) concern one prior. They are not an example for or against Open Problem 1.6.
- A missing formal proof does not make an established result open, and a formal proof of a special case does not settle the general question.

[Course home](README.md) · Previous: [Multidimensional mechanisms](multidimensional.md) · Next: [Problem sets](problem-sets.md)
