# Quasi-direct branching mechanisms and BRADSO incentives

In [cadet branching with price responsiveness schemes](cadet-branching-with-price-responsiveness-schemes.md), suppose there is a single increased price, $T = \{t^0, t^h\}$. Let $\mathcal Q$ be the set of linear orders on $B \cup \{\varnothing\}$. A *quasi-direct mechanism* $\varphi$ has message space $\mathcal Q \times 2^B$ for every cadet. A message $s_i = (P_i, B_i)$ consists of a ranking $P_i$ of the branches at the base price and of remaining unmatched, together with the set $B_i$ of branches at which the cadet is willing to pay the increased price $t^h$. For a message profile $s$, write $\varphi_i(s)$ for cadet $i$'s assignment and $b(\varphi_i(s))$ for its branch, or $\varnothing$.

- $\varphi$ has *no detectable priority reversal* if for every profile $s$, branch $b$ and cadets $i, j$ with $\varphi_j(s) = (b, t^0)$, whenever $\varphi_i(s) = (b, t^h)$ or $b \mathrel{P_i} b(\varphi_i(s))$, then $j \mathrel{\pi^b} i$.
- $\varphi$ is *BRADSO-incentive compatible* if for every $s$, cadet $i$ and branch $b$, $\varphi_i(s) = (b, t^h)$ implies $\varphi_i((P_i, B_i \setminus \{b\}), s_{-i}) \ne (b, t^0)$.
- $\varphi$ is *immune to strategic BRADSO* if for every $s$, cadet $i$ and branch $b$, $\varphi_i(s) = (b, t^0)$ implies $\varphi_i((P_i, B_i \setminus \{b\}), s_{-i}) = (b, t^0)$.

## Depends on

- [Cadet branching with price responsiveness schemes](cadet-branching-with-price-responsiveness-schemes.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Kyle Greenberg, Parag A. Pathak and Tayfun Sönmez, "Redesigning the US Army's branching process: A case study in minimalist market design", American Economic Review 114 (2024), 1070–1106, Section III.A, Definitions 8–10. <https://doi.org/10.1257/aer.20211743>
