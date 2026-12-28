# Positive first Lyapunov coefficient at the squid Hopf crossing

At the [first transverse crossing on the squid equilibrium curve](squid-hopf-crossing.md),
write $I_H$ for the current, $x_H=x(I_H)$ for the equilibrium and $i\omega$ for the eigenvalue
with $\omega>0$ on the imaginary axis. Use the four-dimensional Hodgkin–Huxley field $F$ at
fixed current $I_H$, with coordinates $(V,m,h,n)$, voltage in mV relative to rest and time in ms.
Let $A=DF(x_H)$, $B=D^2F(x_H)$ and $C=D^3F(x_H)$, extending these derivatives complex
multilinearly.

There is a unique right eigenvector $q\in\mathbb C^4$ and left eigenvector $r\in\mathbb C^{1\times4}$
with

$$
Aq=i\omega q,\qquad q_V=1,\qquad rA=i\omega r,\qquad rq=1.
$$

With $\bar q$ the complex conjugate, $\mathrm{Id}$ the identity matrix and

$$
h_{11}=-A^{-1}B(q,\bar q),\qquad
h_{20}=(2i\omega\,\mathrm{Id}-A)^{-1}B(q,q),
$$

the first Lyapunov coefficient in this normalization is

$$
\ell_1=\frac{1}{2\omega}\operatorname{Re}\Bigl(
r\bigl[C(q,q,\bar q)+2B(q,h_{11})+B(\bar q,h_{20})\bigr]\Bigr).
$$

It satisfies $0.01479<\ell_1<0.01480$.

## Depends on

- [Hodgkin–Huxley vector field](../hodgkin-huxley-model/field.md)
- [Squid parameters with applied current](../hodgkin-huxley-equilibria-under-an-applied-curre/squid-i.md)
- [Point of the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/eq-point.md)
- [Transverse crossing on the squid equilibrium curve](squid-hopf-crossing.md)

## Proof depends on

- [Voltage and current bracket](squid-hopf-bracket.md)
- [Jacobian as the derivative of the field](../hodgkin-huxley-model/has-fderiv-at-field.md)
- [Arrowhead entries along the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/arrow-at.md)
- [Arrowhead matrix](../hodgkin-huxley-equilibria-under-an-applied-curre/mat.md)
- [Taylor enclosure of the exponential](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md)

## Expansion

Separate the normalized eigenvectors and the two linear solves from the enclosures of the
quadratic and cubic terms and the final real-part bound.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxley`, definition `field`, and
  `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definition `squidI`, for the model.
- W. Zhang, V. Kirk, J. Sneyd and M. Wechselberger, [*Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3520151/),
  Journal of Mathematical Neuroscience 1 (2011), article 9, §3.1, equations (11)–(13), for
  the coefficient convention ($r=\bar p^{\mathsf T}$ in terms of their adjoint eigenvector $p$).
  The choice $q_V=1$ and the enclosure for the squid field are derived here.
