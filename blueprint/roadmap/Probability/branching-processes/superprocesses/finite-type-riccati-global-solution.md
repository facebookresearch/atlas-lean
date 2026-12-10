# Global solution of the finite-type branching Riccati equation

Let $A=(a_{ij})$ be a rate matrix on a nonempty finite set $E$, acting on column vectors, and put $P_t=e^{tA}$. Fix $\gamma>0$ and $f\in[0,\infty)^E$. The initial value problem

$$
\dot u_t=Au_t-\tfrac{\gamma}{2}u_t^2,\qquad u_0=f
$$

has a unique global $C^1$ solution on $[0,\infty)$, where the square is coordinatewise. For every $i\in E$ and $t\ge0$,

$$
0\le u_t(i)\le (P_t f)(i)\le \|f\|_\infty .
$$

## Proof

The vector field is polynomial, hence locally Lipschitz. Picard–Lindelöf gives a unique maximal local solution; the quadratic term need not be globally Lipschitz. On any closed interval of forward existence, zero is a subsolution and $v_t=P_t f$ is a supersolution: $\dot v_t-Av_t+\tfrac{\gamma}{2}v_t^2=\tfrac{\gamma}{2}v_t^2\ge0$. The maximum principle for the rate matrix gives comparison (Fleischmann and Swart, Lemma 25). Since each row of $P_t$ is a probability vector, $0\le u_t\le P_t f\le\|f\|_\infty\mathbf1$. This box is compact, so a finite right endpoint of the maximal solution is impossible. Local uniqueness then gives uniqueness on every finite interval.

## Depends on

- [Finite-state rate matrices](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [The finite-chain transition semigroup](../../markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [The transition matrix is stochastic](../../markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Maximal solutions of locally Lipschitz ODEs leave compact sets](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), *Annals of Probability* 32 (2004), §2.3.1, especially (2.43) and Lemmas 25–26. Here their $G=A$, $\alpha=\gamma/2$ and $\beta=0$; on a finite space every vector belongs to the generator domain.
