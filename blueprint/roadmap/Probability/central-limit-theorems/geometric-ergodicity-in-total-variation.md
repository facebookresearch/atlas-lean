# Geometric ergodicity in total variation

Let $P$ be a discrete-time Markov transition kernel on a measurable space $(S,\mathcal S)$ with stationary probability $\pi$ (so $\pi P=\pi$). Write $P^n(x,\cdot)$ for its $n$-step transition law. The kernel is *geometrically ergodic in total variation* if

$$\exists\rho\in(0,1),\qquad\text{for }\pi\text{-almost every }x\in S,\quad \exists M_x<\infty\ (M_x\ge 0)\quad\forall n\ge1,\qquad d_{\mathrm{TV}}(P^n(x,\cdot),\pi)\le M_x\rho^n.$$

Here $d_{\mathrm{TV}}(\mu,\nu)=\sup_{A\in\mathcal S}|\mu(A)-\nu(A)|$. The rate is shared by all starting points in one full-$\pi$-measure set, and the envelope can depend on the starting point but not on $n$. *Uniform ergodicity* instead requires one finite bound $M$ valid for every $x\in S$ and every $n\ge1$.

## Depends on

- [Total variation distance between finite measures](../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Remarks

Irreducibility and aperiodicity are separate hypotheses in the [reversible-chain operator bound](absolute-l2-contraction-for-reversible-chains.md), not part of this definition. The small-set minorization and drift criterion (Roberts–Rosenthal (2004), Theorem 9, eqs. (8) and (10)) is a separate direction from that operator bound; compare the countable-state [Foster–Lyapunov criteria](../markov-chains/foster-lyapunov-criteria/README.md).

## Sources

- G. O. Roberts and J. S. Rosenthal, [*General state space Markov chains and MCMC algorithms*](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/RobeRose2004.pdf), *Probability Surveys* 1 (2004), 20–71, doi:10.1214/154957804100000024. §3.1, p. 28 (total variation); §§3.3–3.4, pp. 35–38 (uniform and geometric ergodicity, and Theorem 9).
- G. O. Roberts and J. S. Rosenthal, [*Geometric ergodicity and hybrid Markov chains*](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/981/981-3327-1-PB.pdf), *Electronic Communications in Probability* 2 (1997), 13–25. Proposition 2.1(i), p. 15 (almost-everywhere bound with a common rate).
