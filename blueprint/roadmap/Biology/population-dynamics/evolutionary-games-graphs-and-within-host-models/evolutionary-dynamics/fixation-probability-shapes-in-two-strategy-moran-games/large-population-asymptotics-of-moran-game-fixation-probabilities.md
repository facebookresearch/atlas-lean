# Large-population asymptotics of Moran game fixation probabilities

**Setting.** The two-strategy Moran game of [Graph shapes of the fixation probability in each evolutionary scenario of the two-strategy Moran game](fixation-probability-shape-under-dominance-by-b.md), with pay-offs $a, b, c, d > 0$ and fixed intensity of selection $w$. As $N \to \infty$ with $i = [Nx]$, the relative fitness $r_i$ converges to

$$
R(x) = \frac{1 - w + w[ax + b(1-x)]}{1 - w + w[cx + d(1-x)]},
$$

and the *fitness potential* is $L(x) = -\int_0^x \log R(t)\, dt$. For large $N$ the invasion scenario is read off the signs of $R(0) - 1$ and $R(1) - 1$. Write $\Pi_N(x) = \pi_{[Nx]}$ for the fixation probability of $A$ from initial fraction $x$, and take $x \in \mathbb{Q}_{N_0} = \{j/N_0\}$ with $N$ a multiple of $N_0$.

**Theorem.**

1. *(Dominance.)* If the invasion scenario is $B \overset{\rightarrow\rightarrow}{} A$ then $\Pi_N(x) \to 1$; if it is $B \overset{\leftarrow\leftarrow}{} A$ then $\Pi_N(x) \to 0$, for every $x \in (0,1)$.
2. *(Coexistence, $R(0) > 1 > R(1)$.)* $\Pi_N(x) \to 0$ if $L(1) > 0$ and $\Pi_N(x) \to 1$ if $L(1) < 0$. Hence for large $N$ the scenario is $B \overset{\rightarrow\leftarrow}{\Leftarrow\Leftarrow} A$ when $L(1) > 0$ and $B \overset{\rightarrow\leftarrow}{\Rightarrow\Rightarrow} A$ when $L(1) < 0$; the crossing scenario $B \overset{\rightarrow\leftarrow}{\Rightarrow\Leftarrow} A$ is ruled out unless $L(1) = 0$.
3. *(Coordination, $R(0) < 1 < R(1)$.)* Let $x^* \in (0,1)$ be the root of $R(x^*) = 1$, the maximizer of $L$. Then $\Pi_N(x) \to 0$ for $x < x^*$ and $\Pi_N(x) \to 1$ for $x > x^*$, and

$$
\rho_A = \Theta\big(N^{-1/2} e^{-N L(x^*)}\big), \qquad \rho_B = \Theta\big(N^{-1/2} e^{-N(L(x^*) - L(1))}\big).
$$

   Consequently, for large $N$ the coordination scenarios $B \overset{\leftarrow\rightarrow}{\Rightarrow\Rightarrow} A$ and $B \overset{\leftarrow\rightarrow}{\Leftarrow\Leftarrow} A$ are ruled out: both mutants are exponentially disfavoured relative to $1/N$, leaving only $B \overset{\leftarrow\rightarrow}{\Leftarrow\Rightarrow} A$.

## Remarks

In the source, Theorem 4 prints "$\rho_A \sim \left( \frac{R'(x^*)}{2\pi R(0)N} \right)^{\frac{1}{2}} e^{-wq(x^*)} e^{-NL(x^*)}$" as (45) and "$\rho_B \sim \left( \frac{R'(x^*) R(1)}{2\pi N} \right)^{\frac{1}{2}} e^{-w(q(x^*)-q(1))} e^{-N(L(x^*)-L(1))}$" as (46), with $q$ from Proposition 5, (37). As printed, the constants fail: see the Expansion.

## Depends on

- [Fixation probability shape under dominance by B](fixation-probability-shape-under-dominance-by-b.md)
- [Fixation probability shape under dominance by A](fixation-probability-shape-under-dominance-by-a.md)
- [Fixation probability shape under coexistence](fixation-probability-shape-under-coexistence.md)
- [Fixation probability shape under coordination](fixation-probability-shape-under-coordination.md)

## Expansion

- Check (derived, not stated in the source) that the source's (31), Theorems 2–3 and $Q(x^*)=\tfrac12\log R(0)-wq(x^*)$ give the factors $e^{+wq(x^*)}$ and $e^{+w(q(x^*)-q(1))}$ in place of those of (45) and (46), as an exact computation from (11) with $a=4$, $b=1$, $c=2$, $d=3$, $w=1$ confirms, and that for $0\lt w\lt 1$ the $q$ of (37) is not the limit of $N(\ell_{[Nx]}-L(x))$.

## Sources

- E. P. Souza, E. M. Ferreira, A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018): Hypothesis 1 (Section 2), Section 4 (definitions of $R$ and $L$), Section 5 (Proposition 5, Theorems 2–4, Corollary 1), Section 6 (Theorems 5 and 6). <https://doi.org/10.48550/arXiv.1805.00117> Published version: Journal of Mathematical Biology 78 (2019) 1033–1065, <https://doi.org/10.1007/s00285-018-1300-4>.
