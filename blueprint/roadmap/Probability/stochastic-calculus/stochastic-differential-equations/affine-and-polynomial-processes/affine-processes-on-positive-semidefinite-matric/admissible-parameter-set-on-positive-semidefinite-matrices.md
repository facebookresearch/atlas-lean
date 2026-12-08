# Admissible parameter set for affine processes on positive semidefinite matrices

With the notation of [affine process on positive semidefinite matrices](affine-process-on-positive-semidefinite-matrices.md),
write $x \preceq y$ if $y - x \in S_d^+$, and let $\chi : S_d \to S_d$ be a bounded continuous truncation function with $\chi(\xi) = \xi$ in a
neighbourhood of $0$. An *admissible parameter set* $(\alpha, b, \beta^{ij}, c, \gamma, m, \mu)$ associated with $\chi$ consists of

1. a linear diffusion coefficient $\alpha \in S_d^+$;
2. a constant drift term $b$ with $b \succeq (d - 1)\alpha$;
3. a constant killing rate $c \in \mathbb{R}_+$ and a linear killing rate coefficient $\gamma \in S_d^+$;
4. a constant jump term: a Borel measure $m$ on $S_d^+ \setminus \{0\}$ with $\int_{S_d^+\setminus\{0\}}(\|\xi\| \wedge 1)\,m(d\xi) < \infty$;
5. a linear jump coefficient: a $d \times d$ matrix $\mu = (\mu_{ij})$ of finite signed measures on $S_d^+ \setminus \{0\}$ with $\mu(E) \in S_d^+$ for every
   Borel set $E \subseteq S_d^+ \setminus \{0\}$, such that the kernel $M(x, d\xi) = \dfrac{\langle x, \mu(d\xi)\rangle}{\|\xi\|^2 \wedge 1}$ satisfies
   $\int_{S_d^+\setminus\{0\}}\langle\chi(\xi), u\rangle M(x, d\xi)$ $< \infty$ for all $x, u \in S_d^+$ with $\langle x, u\rangle = 0$;
6. a linear drift coefficient: a family $\beta^{ij} = \beta^{ji} \in S_d$ such that the linear map $B : S_d \to S_d$, $B(x) = \sum_{i,j}\beta^{ij}x_{ij}$,
   satisfies

    $$
    \langle B(x), u\rangle - \int_{S_d^+\setminus\{0\}}\langle\chi(\xi), u\rangle M(x, d\xi) \ge 0
    $$

    for all $x, u \in S_d^+$ with $\langle x, u\rangle = 0$.

## Depends on

- [Affine process on positive semidefinite matrices](affine-process-on-positive-semidefinite-matrices.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- C. Cuchiero, D. Filipović, E. Mayerhofer and J. Teichmann, "Affine processes on positive semidefinite matrices", *The Annals of Applied Probability* 21(2):397–463, 2011, <https://doi.org/10.1214/10-aap710>, Definition 2.3, conditions (2.3)–(2.11), compared on the typeset page, with the truncation function introduced just before it.
