# For $0<q<1$, the kernel $\frac{1-q^2}{1-2q\cos t+q^2}$ exceeds $1$ exactly when $\cos t>q$, and its normalized integral over $|t|<\arccos q$ is $1-\arccos q/\pi$

Let $0<q<1$ and, for real $t$, put

$$
P_q(t)=\frac{1-q^2}{1-2q\cos t+q^2},\qquad \beta=\arccos q\in(0,\pi/2).
$$

**Lemma.**

1. $P_q(t)-1=\dfrac{2q(\cos t-q)}{1-2q\cos t+q^2}$; hence, for $t\in(-\pi,\pi]$, $P_q(t)>1$ exactly when $|t|<\beta$, $P_q(t)=1$ exactly when $|t|=\beta$, and $P_q(t)<1$ otherwise.
2. $\dfrac1{2\pi}\displaystyle\int_{-\beta}^{\beta}P_q(t)\,dt=1-\dfrac\beta\pi$.

The denominator satisfies $1-2q\cos t+q^2\ge(1-q)^2>0$, so $P_q$ is a positive continuous $2\pi$-periodic function.

## Depends on

- Only real trigonometric functions and $\arccos$ are used (plain text).

## Proof depends on

- [Derivative of the real arctangent](../../../Physics/relativity-and-mathematical-physics/integrable-systems/yang-yang-action/derivative-of-arctangent.md), for the outer derivative of the antiderivative.
- [A reciprocal squared cosine off the poles](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/derivative-of-the-complex-tangent/a-reciprocal-squared-cosine-off-the-poles.md), restricted to the real line, for the derivative of $\tan(t/2)$ when $|t|<\pi$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for composing these derivatives.
- The half-angle identities for $\cos t$ and $\tan(\beta/2)$ in terms of $\tan(t/2)$ and $\cos\beta$ (plain text).
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for integrating $P_q$ through that antiderivative on $[-\beta,\beta]$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
