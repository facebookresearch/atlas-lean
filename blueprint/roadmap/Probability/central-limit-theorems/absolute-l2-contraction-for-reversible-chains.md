# Geometric ergodicity gives absolute L² contraction for reversible chains

Let $P$ be a Markov transition kernel on a countably generated measurable space $(S,\mathcal S)$, with stationary probability $\pi$. Assume that $P$ is $\varphi$-irreducible, aperiodic, reversible with respect to $\pi$, and [geometrically ergodic in total variation](geometric-ergodicity-in-total-variation.md). Here $\varphi$-irreducibility means that some nonzero $\sigma$-finite measure $\varphi$ has the following property: for every measurable $A$ with $\varphi(A)>0$ and every $x$, there is an $n\ge1$ with $P^n(x,A)>0$. Aperiodicity excludes disjoint measurable cyclic classes $A_1,\ldots,A_d$ with $d\ge2$, $\pi(A_1)>0$, and $P(x,A_{i+1})=1$ for every $x\in A_i$, with indices taken cyclically.

On real $L^2(\pi)$ the Markov operator is $(Pf)(x)=\int f(y)P(x,dy)$, defined $\pi$-almost everywhere; $\pi P=\pi$ ensures that it preserves the mean-zero subspace $L^2_0(\pi)=\{f\in L^2(\pi):\int f\,d\pi=0\}$. Then

$$\bigl\|P|_{L^2_0(\pi)}\bigr\|_{2\to2}<1.$$

Equivalently, there is a single $0\le\beta<1$ such that $\|Pf\|_2\le\beta\|f\|_2$ for every $f\in L^2_0(\pi)$. This controls the absolute size of the spectrum on the mean-zero subspace, including its negative end; a one-sided upper bound on the spectrum does not supply this operator-norm bound.

## Depends on

- [Geometric ergodicity in total variation](geometric-ergodicity-in-total-variation.md)
- [Detailed balance makes the joint law symmetric](../bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md), for the reversibility hypothesis.

## Proof route

In Roberts–Rosenthal (1997), Proposition 2.1(i) gives (ii) with a weight $V$ in $L^2(\pi)$. Integrating the weighted bound from an initial probability with an $L^2(\pi)$ density and applying Cauchy–Schwarz gives Theorem 2.1(iii). The self-adjoint spectral argument then gives (ii). Reversibility identifies the action on a signed measure of density $f$ with the function action $Pf$, so (ii) is the bound above. This uses only the forward implication from Proposition 2.1 to Theorem 2.1; Remark 2.3 gives special cases of a converse, not a general converse.

## Expansion

The forward proof needs the weighted bound with a square-integrable weight, the identification of the reversible kernel action with a self-adjoint operator on $L^2(\pi)$ and its mean-zero restriction, and the spectral argument turning geometric decay for $L^2$ initial densities into an absolute norm bound. The half-total-variation convention on signed measures in the source agrees with the probability distance for differences of probability measures. The [finite lazy-chain contraction from a Poincaré inequality](../markov-chains/mixing-times-of-markov-chains/sum-mul-sq-mul-vec-le-of-poincare.md) has different hypotheses and does not supply this implication.

## Sources

- G. O. Roberts and J. S. Rosenthal, [*Geometric ergodicity and hybrid Markov chains*](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/981/981-3327-1-PB.pdf), *Electronic Communications in Probability* 2 (1997), 13–25. §2 (pp. 14–19), Proposition 2.1 and displayed Theorem 2.1(ii)–(iii); Remarks 2.2–2.3.
- G. O. Roberts and J. S. Rosenthal, [*General state space Markov chains and MCMC algorithms*](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/RobeRose2004.pdf), *Probability Surveys* 1 (2004), 20–71, doi:10.1214/154957804100000024. §3.2, pp. 31–32 (the irreducibility and aperiodicity conventions); §5.3, p. 57 (the function-operator norm used for Theorem 25).
