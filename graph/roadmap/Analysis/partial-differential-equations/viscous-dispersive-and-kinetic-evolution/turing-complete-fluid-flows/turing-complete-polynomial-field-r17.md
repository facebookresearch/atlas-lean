# A degree-56 transition tracker yields a Turing-complete field on Euclidean 17-space

Let $S$ be a fixed deterministic Turing machine with a finite state set labeled by distinct positive integers and a designated halting state. Its tape is a two-sided sequence $(s_i)_{i\in\mathbb Z}$ of decimal digits, with blank digit $0$, only finitely many nonblank cells, and scanned cell $0$. Encode the configuration with state label $q$ and tape $s$ by the integer triple $(\sum_{i\ge 0}s_i10^i,\sum_{i\ge 1}s_{-i}10^{i-1},q)$. Let $\Delta$ send an encoded configuration to the code of its successor: apply the transition of $S$ to the current state and scanned digit, update the state and digit, and recenter the tape indices at the new head position. Set $\Delta(x)=x$ if $x$ encodes a halting configuration.

Assume there is an effective reduction from arbitrary machine output queries to those of $S$: given a machine $T$, an input tape $t$, and a prescribed block $a$ on cells $-k,\ldots,k$ for a nonnegative integer $k$, one can compute an encoded configuration $x$ of $S$ from $T$ and $t$, and a decimal block $b$ on cells $-\ell,\ldots,\ell$ for some nonnegative integer $\ell$ from $T$ and $a$, such that $S$ started at $x$ halts with block $b$ if and only if $T$ on $t$ halts with block $a$.

Suppose there are a rational $0<\varepsilon\le 1/4$, an explicitly constructible point $v_0\in\mathbb R^{13}$, and an explicitly constructible real polynomial map $p:\mathbb R\times\mathbb R^3\times\mathbb R^{13}\to\mathbb R^{16}$ whose maximum component total degree is $56$, with the following property. For every encoded configuration $x$, the solution of $(u',v')=p(\tau,u,v)$ from $(u(0),v(0))=(x,v_0)$ exists for all $\tau\ge 0$ and satisfies $\lVert u(\tau)-\Delta^j(x)\rVert_2<\varepsilon$ for every nonnegative integer $j$ and every $\tau\in[j,j+1/2]$. Here $\lVert\cdot\rVert_2$ is the Euclidean norm and $\Delta^j$ is the $j$-fold iterate, with $\Delta^0$ the identity.

Then the autonomous vector field given in Cartesian coordinates by $P(\omega,u,v)=(1,p(\omega,u,v))$ is an explicitly constructible Turing-complete polynomial vector field on $\mathbb R^{17}$ of maximum component total degree $56$.

## Depends on

- [Turing complete vector fields](turing-complete-vector-fields.md)
- [Smooth vector fields](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)

## Proof depends on

- [A clock turns polynomial transition tracking into reachability](polynomial-ode-clock-reachability.md)

## Sources

- Robert Cardona, Eva Miranda, and Daniel Peralta-Salas, "Turing universality of the incompressible Euler equations and a conjecture of Moore", International Mathematics Research Notices 2022(22), 2022, doi:10.1093/imrn/rnab233; arXiv:2104.04356v1, Section 3, Proposition 3.2, Corollary 3.3, and Remark 3.4, pp. 5–6.
