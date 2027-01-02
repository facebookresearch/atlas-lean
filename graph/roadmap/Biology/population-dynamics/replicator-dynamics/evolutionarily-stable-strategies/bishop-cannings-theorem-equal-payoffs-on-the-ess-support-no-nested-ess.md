# Bishop–Cannings and Haigh conditions for evolutionarily stable strategies

Let $A = (a_{ij})$ be the payoff matrix of a finite symmetric game, with mixed strategies $p$ in the simplex and $E(p, q) = p\cdot Aq$; $p$ is an ESS if $E(p, p) \ge E(q, p)$ for all $q$ and $E(p, q) > E(q, q)$ whenever $q \ne p$ and $E(p, p) = E(q, p)$ (Haigh's appendix to Maynard Smith 1974, (A1)–(A2)). (a) Equal-payoff property: if $p$ is an ESS, then $(Ap)_i = \max_j (Ap)_j = p\cdot Ap$ for every $i$ with $p_i > 0$ (Haigh, Theorem 3); equivalently, every pure or mixed strategy supported in the support of $p$ earns the same payoff $E(p, p)$ against $p$ (the Bishop–Cannings theorem; Bishop and Cannings 1978; Maynard Smith 1982, appendix on the Bishop–Cannings theorem). (b) If $p$ is an ESS and $q \ne p$ has support contained in that of $p$, then $q$ is not an ESS: by (a), $E(q, p) = E(p, p)$, so $E(p, q) > E(q, q)$, which violates the first condition for $q$. Hence the supports of the ESSs of a game are pairwise incomparable and there are finitely many ESSs. (c) Since $(p - q)\cdot A(p - q) = (p\cdot Ap - q\cdot Ap) - (p\cdot Aq - q\cdot Aq)$ (Haigh), an ESS $p$ satisfies $(p - q)\cdot A(p - q) < 0$ for every $q \ne p$ with $q\cdot Ap = p\cdot Ap$, in particular for every $q \ne p$ supported in the support of $p$.

## Depends on


- [Evolutionarily stable state of a matrix game](../../stability-of-evolutionarily-stable-states/is-ess.md)
- [Expected payoffs in a bimatrix game](../../../../GameTheory/noncooperative-games/bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md)

## Proof depends on


- [An evolutionarily stable state is a Nash equilibrium](../../stability-of-evolutionarily-stable-states/is-nash-2.md)
- [Pure strategies in an ESS support earn the maximal payoff](ess-payoff-on-support.md)
- [No nested ESS supports](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bishop-cannings/not-is-ess-of-support-subset.md)
- [Haigh's condition](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bishop-cannings/haigh-condition.md)

## Expansion

1. The continuum form of the Bishop–Cannings equal-payoff theorem, including the hypotheses on the strategy space, payoff function, and support of a mixed strategy.
2. Finiteness of the set of ESSs in a finite game as a separate corollary: the no-nested-support theorem makes the support map injective, and its codomain is the finite set of nonempty subsets of the pure strategies.

The converse of Haigh’s condition, for a Nash equilibrium with strict inequalities outside its support, is a separate result: [Regular ESS](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bishop-cannings/is-ess-of-regular.md). The Nash condition is needed: if $a_{12}=a_{21}=1$ are the only nonzero payoffs of a game with three strategies and $p=(2/3,1/3,0)$, then $(p-q)\cdot A(p-q)<0$ for every $q\ne p$ on the support of $p$ and strategy $3$ earns only $0$ against $p$, but strategy $2$ earns more than $p$. See also [Haigh’s three-strategy game has no ESS](haigh-three-strategy-no-ess.md).

## Sources

- J. Maynard Smith, The theory of games and the evolution of animal conflicts, J. Theor. Biol. 47 (1974), 209–221, Appendix by J. Haigh, (A1)–(A2), Theorems 1–3 and the identity before Theorem 3. <https://doi.org/10.1016/0022-5193(74)90110-6>
- J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press, 1982, appendix on the Bishop–Cannings theorem. <https://doi.org/10.1017/CBO9780511806292>
- Original result: D. T. Bishop and C. Cannings, A generalized war of attrition, J. Theor. Biol. 70 (1978), 85–124. <https://doi.org/10.1016/0022-5193(78)90304-1>
- M. Broom, C. Cannings and G. T. Vickers, Multi-player matrix games, Bull. Math. Biol. 59 (1997), 931–952, Section 2.1 and Theorem 2.2.3. <https://doi.org/10.1007/BF02460000>
- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, eqs. (16)–(17) and Section 2.3.
