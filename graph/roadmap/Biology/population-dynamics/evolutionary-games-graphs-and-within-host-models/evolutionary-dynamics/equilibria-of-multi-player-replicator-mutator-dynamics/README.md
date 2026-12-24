# Equilibria of multi-player replicator–mutator dynamics

In an infinite population, let $x$ and $1-x$ be the frequencies of two strategies.
Players meet in random groups of size $d\ge 2$. When $k$ of the other $d-1$
players use the first strategy, the two possible payoffs are $a_k$ and $b_k$,
respectively. The [average payoffs](../payoff-avg.md) are

$$f_1(x)=\sum_{k=0}^{d-1}a_k\binom{d-1}{k}x^k(1-x)^{d-1-k},\qquad
f_2(x)=\sum_{k=0}^{d-1}b_k\binom{d-1}{k}x^k(1-x)^{d-1-k}.$$

With symmetric mutation probability $0\le q\le 1/2$, the
[replicator–mutator equation](../replicator-mutator-field-2.md) is

$$\dot x=q\big((1-x)f_2(x)-xf_1(x)\big)+x(1-x)\big(f_1(x)-f_2(x)\big).$$

## Interior equilibria

The [equilibrium polynomial](../equilibrium-poly.md) in the variable $t=x/(1-x)$ is

$$P(t)=q(1+t)\big(t\alpha(t)-\beta(t)\big)-t\big(\alpha(t)-\beta(t)\big),$$

where $\alpha(t)=\sum_{k=0}^{d-1}a_k\binom{d-1}{k}t^k$ and
$\beta(t)=\sum_{k=0}^{d-1}b_k\binom{d-1}{k}t^k$. The results below give their
own ranges for $d$ and $q$.

- [Coefficients of the equilibrium polynomial](equilibrium-polynomial-coefficients.md)
- [Interior equilibria and distinct positive roots](interior-equilibria-and-positive-roots.md)
- [Interior equilibria for the zero polynomial](zero-equilibrium-polynomial.md)
- [Descartes’ bound on interior equilibria](descartes-bound.md)

For the exact count, the [sign changes of $(t+1)^nP(t)$ are non-increasing in $n$](../../../../../Algebra/zeros-of-polynomials/descartes-rule-of-signs/antitone-sign-variations-x-add-one-pow-m.md).
The distinction between roots counted with and without multiplicity matters here.

- [Counting interior equilibria when positive roots are simple](simple-positive-roots.md)

## Two-player social dilemmas

These games have payoffs $a_{11}=1$, $a_{12}=S$, $a_{21}=T$ and $a_{22}=0$.
The [social dilemma orderings](../ordering.md) use $0\le T\le 2$ and $-1\le S\le 1$.
The equilibrium count includes both endpoints of $[0,1]$ when they are equilibria.

- [The equilibrium condition for a two-player social dilemma](social-dilemma-equilibria.md)
- [Value of the two-player quadratic factor at one](quadratic-factor-at-one.md)
- [Two equilibria in Snowdrift and Harmony games](snowdrift-and-harmony-count.md)
- [Repulsion and attraction in Snowdrift and Harmony games](snowdrift-and-harmony-stability.md)
- [Replicator–mutator dynamics of random social dilemmas](replicator-mutator-dynamics-of-random-social-dilemmas/README.md)
- [Random social dilemmas with mutation](random-social-dilemmas-with-mutation/README.md)

## Remarks

The source's claims beyond the statement above. Duong and Han state that for $P\ne 0$ the number of sign changes in the coefficients of $(t+1)^nP(t)$, ignoring zeros, eventually equals the number of positive real roots of $P$ counted with multiplicity (Theorem 2.7 and Corollary 2.8) (not read; unverified). They credit the theorem to M. Avendaño, *Descartes' rule of signs is exact!*, J. Algebra 324 (2010) 2884–2892 (not read; unverified). For independent standard Gaussian payoffs, Duong and Han give an integral formula for the expected number of interior equilibria (Propositions 3.2–3.3) (not read; unverified). They credit the formula of A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math. Soc. 32 (1995) 1–37 (not read; unverified).

## Sources

- Manh Hong Duong and The Anh Han, *On equilibrium properties of the replicator–mutator equation in deterministic and random games*, arXiv:1904.09805v2 (2019), published in [*Dynamic Games and Applications* 10, 641–663](https://doi.org/10.1007/s13235-019-00338-8), Sections 2.2–2.3 and 3.2, Lemmas 2.3 and 2.5, Theorem 2.7, Corollary 2.8, Theorem 2.9, Theorem 3.1 and Propositions 3.2–3.3 (not read; unverified)
