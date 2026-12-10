# The backward exponential martingale for finite-type branching

Let $A$ be a rate matrix on a nonempty finite set $E$, let $c=\gamma/2$ with $\gamma>0$, and write $F_h(x)=e^{-\langle h,x\rangle}$, where $\langle h,x\rangle=\sum_i h_i x_i$. Suppose $X$ is a continuous adapted $[0,\infty)^E$-valued process started at a deterministic $\mu$. Assume that for each $h\in(0,\infty)^E$ the process

$$
F_h(X_s)-F_h(X_0)-\int_0^s F_h(X_r)\langle c h^2-Ah,X_r\rangle\,dr
$$

is a martingale. Fix $T>0$ and $f\in[0,\infty)^E$. Let $u$ solve $\dot u=Au-cu^2$ with $u_0=f$, using coordinatewise squares. Then $M_s=F_{u_{T-s}}(X_s)$, $0\le s\le T$, is a bounded martingale. In particular,

$$
\mathbb E_\mu[e^{-\langle f,X_T\rangle}]=e^{-\langle u_T,\mu\rangle} .
$$

## Proof

First take $m=\min_i f_i>0$. Comparison with the spatially constant solution $m/(1+cmt)$ bounds $u_t$ away from zero on $[0,T]$. Thus $H(s,x)=F_{u_{T-s}}(x)$, its time derivative and its generator are bounded on the time strip: a linear factor in $x$ is dominated by the exponential decay. Applying the time-dependent martingale formula to $H$ gives zero drift, since

$$
(\partial_s+\mathcal L)H(s,x)=H(s,x)\langle \dot u_{T-s}+cu_{T-s}^2-Au_{T-s},x\rangle=0 .
$$

For general $f\ge0$, apply this argument with initial data $f+\varepsilon\mathbf1$. Continuous dependence of the Riccati solution on its initial value gives convergence to $u$ on $[0,T]$. All the exponentials lie in $[0,1]$, so bounded convergence in the martingale identity gives the claim even when some coordinates of $f$ vanish. The expectation formula is the equality of the means at $s=T$ and $s=0$.

## Depends on

- [The exponential Laplace test](laplace-test.md)
- [The martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Global solution of the finite-type branching Riccati equation](finite-type-riccati-global-solution.md)

## Proof depends on

- [The diffusion generator on exponentials](generator-laplace-test.md)
- [Grönwall's inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

Separate the time-dependent test lemma from the boundary argument. For strictly positive terminal data, freeze the exponent on each interval of a deterministic partition and pass to the limit in the compensated increments, as in Ethier and Kurtz, ch. 4, Lemma 3.4. For nonnegative terminal data, use Grönwall on a common bounded Riccati box for $f+\varepsilon\mathbf1$ and $f$, then pass to the limit after multiplying each martingale increment by a bounded past-measurable variable. No uniform positive lower bound in $\varepsilon$ is required for this last step.

## Sources

- E. Perkins, [*Dawson–Watanabe Superprocesses and Measure-valued Diffusions*](https://personal.math.ubc.ca/~perkins/stflour.pdf), §II.5, (II.5.5)–(II.5.7) and Proposition II.5.10: take zero growth, no occupation-time term and constant variance $\gamma$.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, ch. 4, Lemma 3.4, (3.10)–(3.17), <https://www.cmat.edu.uy/~mordecki/digital-library/Ethier-Kurtz-Markov-Processes-Characterization-and-Convergence(2005).pdf> (time-dependent tests from fixed-time martingale identities).
- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), §2.3.1, Lemmas 25–26 (comparison and continuous dependence).
