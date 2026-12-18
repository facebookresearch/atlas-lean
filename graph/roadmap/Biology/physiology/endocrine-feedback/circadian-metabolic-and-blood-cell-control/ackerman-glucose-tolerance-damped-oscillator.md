# Ackerman-Rosevear-McGuckin damped-oscillator model of the glucose tolerance test

In the Ackerman model of the glucose tolerance test, linear glucose-hormone feedback makes the glucose deviation a damped harmonic oscillator; its natural period $2\pi/\omega_0$ summarizes the test response.

Let $g(t)$ and $h(t)$ be the deviations of blood glucose and of a net hormonal concentration from their fasting values after an ingested glucose load has been absorbed, and suppose that for $t>0$

$$
g'=-m_1g-m_2h,\qquad h'=-m_3h+m_4g ,
$$

with constants $m_1,m_2,m_3,m_4>0$. Put $2\alpha=m_1+m_3$ and $\omega_0^2=m_1m_3+m_2m_4$.

**Theorem (Ackerman, Rosevear and McGuckin, 1964).** Under the hypotheses above $g$ satisfies $g''+2\alpha g'+\omega_0^2g=0$, the fasting state is globally asymptotically stable, and if $\omega_0>\alpha$ then

$$
g(t)=Ae^{-\alpha t}\cos(\omega t-\delta),\qquad \omega=\sqrt{\omega_0^2-\alpha^2},
$$

for constants $A\ge0$ and $\delta$ determined by the initial data. The source proposed the natural period $T_0=2\pi/\omega_0$, estimated from fitted $\alpha,\omega$, as a summary of the response; its diagnostic threshold is empirical, not part of the theorem.

## Depends on

None.

## Proof depends on

- [Step response and overshoot of an underdamped second-order system](../../../../Analysis/control-theory/feedback-stability-and-classical-design/step-response-and-overshoot-of-an-underdamped-second-order-system.md)
- [Characteristic polynomial of an endomorphism of a free module of rank two](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear two-variable model of glucose and net hormonal concentration deviations after a glucose load
2. Elimination of the hormone variable giving a constant-coefficient second-order equation for the glucose deviation
3. Asymptotic stability, the underdamped solution formula and the natural period used to summarize the test

## Sources

- [E. Ackerman, J. W. Rosevear and W. F. McGuckin, *A mathematical model of the glucose-tolerance test*, Phys. Med. Biol. 9 (1964), 203-213](https://doi.org/10.1088/0031-9155/9/2/307)
