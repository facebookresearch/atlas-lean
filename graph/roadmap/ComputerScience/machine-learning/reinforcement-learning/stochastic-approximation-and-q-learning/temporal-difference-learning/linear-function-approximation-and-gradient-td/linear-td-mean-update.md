# Mean update and negative definiteness for linear TD(λ)

Let $(i_t)_{t\ge0}$ be a Markov chain on a finite nonempty set $S$, with any initial
law, irreducible aperiodic transition matrix $P$ and stationary probability vector
$\pi$. Take a bounded reward $g:S\times S\to\mathbb R$, a discount $0\le\gamma<1$
and $0\le\lambda\le1$. Let $\Phi$ have rows $\phi(i)^\top$, with
$\phi(i)\in\mathbb R^d$ and $d\ge0$ linearly independent columns in $\Phi$.
Write $D=\operatorname{diag}(\pi)$, $\|v\|_D^2=v^\top Dv$ and
$\bar g_i=\sum_jP_{ij}g(i,j)$. Put $q=\gamma\lambda$ and define

$$
z_t=\sum_{k=0}^t q^k\phi(i_{t-k}),\qquad
\delta_t(r)=g(i_t,i_{t+1})+(\gamma\phi(i_{t+1})-\phi(i_t))^\top r.
$$

For the identity $I$ on $\mathbb R^S$, set $R=(I-qP)^{-1}$,
$A=\Phi^\top DR(\gamma P-I)\Phi$ and $b=\Phi^\top DR\bar g$.
For each **fixed** $r\in\mathbb R^d$, the limiting expected direction is

$$
\lim_{t\to\infty}\mathbb E[z_t\delta_t(r)]
=Ar+b=\Phi^\top D\bigl(T^{(\lambda)}(\Phi r)-\Phi r\bigr),
$$

where $T^{(\lambda)}$ is the [λ-return](lambda-return-resolvent.md). This vector vanishes
if and only if $\Phi r=\Pi T^{(\lambda)}(\Phi r)$, with $\Pi$ the $D$-orthogonal
projection onto the range of $\Phi$. Moreover, for every $x\in\mathbb R^d$,

$$
x^\top A x\le -\frac{1-\gamma}{1-\gamma\lambda}\,\|\Phi x\|_D^2.
$$

Thus $x^\top A x<0$ for $x\ne0$. The quadratic form is on parameter space;
the stationary weights act on the predicted values, not on the parameters.

## Expansion

The mean identity concerns an update with a frozen parameter, not a conditional
expectation at the random iterate. The two further steps are the normal equations
and a bound on the quadratic form of the linear part of the mean.

## Depends on

- [Trace and transition observations](markov-trace-moments.md)
- [The λ-return operator](lambda-return-resolvent.md)
- [Weighted projection onto the feature space](projected-lambda-return-contraction.md)

## Proof depends on

- [Full support of the stationary distribution](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/stationary-pos.md)
- [Limiting trace mean](markov-trace-moments.md)
- [Resolvent identity for the λ-return](lambda-return-resolvent.md)
- [Projection formula and contraction of the λ-return](projected-lambda-return-contraction.md)

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
