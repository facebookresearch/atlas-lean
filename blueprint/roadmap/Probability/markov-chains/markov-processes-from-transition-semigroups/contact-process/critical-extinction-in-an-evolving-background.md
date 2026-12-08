# Critical extinction for the contact process in an evolving background

Fix $d\ge1$ and $\gamma,\delta_0,\delta_1>0$ with $\delta_1\le\delta_0$. Consider Steif and Warfheimer's two-coordinate lattice process $(B_t,C_t)$ on $\mathbb Z^d$. For $p\in[0,1]$, the background coordinates $B_t(x)$ are independent two-state chains with rates $0\to1$ equal to $\gamma p$ and $1\to0$ equal to $\gamma(1-p)$. In the contact coordinate $C_t$, an occupied site becomes vacant at rate $\delta_{B_t(x)}$, and a vacant site becomes occupied at rate equal to its number of occupied nearest neighbours.

Let $\pi_p$ be the product law of Bernoulli-$p$ background coordinates, and let $\mathbb P_p^{\pi_p,\{0\}}$ denote the law with that background and only the origin occupied at time zero. Define

$$p_c=\inf\bigl\{p\in[0,1]:\mathbb P_p^{\pi_p,\{0\}}(C_t\ne\varnothing\text{ for every }t\ge0)>0\bigr\},$$

with $p_c=1$ if the set is empty. If $p_c\in(0,1]$, then $C_t$ started under $\mathbb P_{p_c}^{\pi_{p_c},\{0\}}$ reaches $\varnothing$ almost surely. This statement makes no assertion at $p_c=0$.

## Proof depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Expansion

Separate the graphical construction for the joint process (§2) from the comparisons of initial laws (§3). For the latter, Theorem 1.2 concerns product backgrounds and finite nonempty occupied sets, while Theorem 1.3 identifies survival with nontriviality of the **joint** upper invariant law relative to $\pi_p\times\delta_{\varnothing}$. Neither comparison identifies the threshold with the parameter of the ordinary contact process.

For the critical conclusion, follow the finite-box argument in §4. Theorem 1.4 is a left-openness statement for survival at a positive $p$. If the survival set is nonempty and contains a positive $p_c$, the theorem contradicts the definition of the infimum. If the set is empty, extinction at $p_c=1$ follows from the convention. The argument does not apply at the left endpoint $p=0$.

## Sources

- J. E. Steif and M. Warfheimer, [*The critical contact process in a randomly evolving environment dies out*](https://alea.impa.br/articles/v4/04-16.pdf), *ALEA* 4 (2008), 337–357. §1 gives the rates, product laws, threshold convention and Theorems 1.2–1.4; §§2–4 give the construction and proofs.
