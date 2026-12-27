# Prescribing isolated essential singularities on a plane domain

Let $U\subseteq\mathbb C$ be a domain and $(a_j)_{j\ge1}$ a sequence of distinct points of $U$ with no limit point in $U$. Write $A=\{a_j:j\ge1\}$. There exists a function holomorphic on $U\setminus A$ with an essential isolated singularity at every $a_j$. No condition is imposed at accumulation points outside $U$.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md): $U$ is open and connected.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): every point of $U$ has a disc in $U$ containing no point of $A$ other than possibly its center.
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): the function is complex differentiable at every point of the open set $U\setminus A$.
- [Essential isolated singularity](is-essential-isolated-singularity-at.md): at each prescribed point the function has neither a finite limit nor modulus tending to infinity.

## Proof depends on

- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): for $z\notin A$ use the series $F(z)=\sum_{j\ge1}2^{-j}\exp(1/(z-a_j))$. On any set where $|z-a_j|\ge r>0$, the absolute value of the exponential factor is at most $\sum_{m\ge0}r^{-m}/m!=e^{1/r}$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): given $z_0\in U\setminus A$, choose $r>0$ with $B(z_0,2r)\subset U$ disjoint from $A$. On $B(z_0,r)$ all terms are bounded by $2^{-j}e^{1/r}$, a summable majorant independent of $z$. Around $a_k$ the same argument applies **after omitting the $k$-th term**: choose $B(a_k,2r)$ missing all the other $a_j$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../locally-uniform-limit-of-holomorphic.md): each summand is holomorphic wherever its denominator is nonzero. Thus $F$ is holomorphic on $U\setminus A$, and the sum $H_k$ of the other terms is holomorphic even at $a_k$.
- [Linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): as $t\to+\infty$, test $F$ at $a_k+1/t$ and $a_k-1/t$, eventually in the isolating disc. The omitted term has values $2^{-k}e^t$ and $2^{-k}e^{-t}$ there. The first tends to infinity since $e^t\ge1+t$, and the second tends to zero since $e^{-t}=1/e^t$. On both sequences $H_k$ tends to $H_k(a_k)$. Hence $F$ is unbounded on the first sequence and has a finite limit on the second, proving essentiality.

## Related topics

- [Mittag-Leffler theorem](../../../entire-functions/mittag-leffler-theorem/mittag-leffler.md): that theorem prescribes finite principal parts of poles; the prescribed points here are essential singularities, not poles.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=207), v1.10 (November 5, 2026), §8.2. The existence assertion is posed as an exercise in Exercise 8.2.12, printed p. 207. The example following Definition 5.2.6, p. 128, gives the essential singularity of the exponential of a reciprocal. The summable weights and local estimates above verify the prescribed-set construction.
