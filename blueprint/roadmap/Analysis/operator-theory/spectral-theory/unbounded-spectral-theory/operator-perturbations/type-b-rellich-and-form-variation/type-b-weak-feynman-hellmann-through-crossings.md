# Weak form Feynman–Hellmann variation holds through crossings

Let $q_z$ and $A(z)$ be a type (a)/type (B) pair on a nonzero complex Hilbert space $H$
on an open set $U\subset\mathbb C$. Assume $q_x$ is Hermitian at real parameters near
$t_0\in U\cap\mathbb R$, and let $Q_0$ be the complete form space of $q_{t_0}$.
On a complex neighborhood $V\subset U$ of $t_0$, let $\lambda:V\to\mathbb C$ and
$\phi:V\to Q_0$ be holomorphic in their respective norms, with $\phi(z)\in D(A(z))$
and $A(z)\phi(z)=\lambda(z)\phi(z)$. Suppose $\|\phi(t_0)\|_H=1$ and
$\lambda_0=\lambda(t_0)$ is an isolated eigenvalue of $A(t_0)$ of finite multiplicity.

For every $u\in\ker(A(t_0)-\lambda_0)$,

$$
q'_{t_0}[u,\phi(t_0)]=\lambda'(t_0)\langle u,\phi(t_0)\rangle.
$$

In particular $\lambda'(t_0)=q'_{t_0}[\phi(t_0),\phi(t_0)]$. This includes crossings
of any finite multiplicity and does not require $\phi'(t_0)$ to be in an operator domain.

## Proof sketch

For fixed $u$ in the reference eigenspace, differentiate
$q_z[u,\phi(z)]=\lambda(z)\langle u,\phi(z)\rangle$ on $Q_0$. At $t_0$ the form is
Hermitian and $u\in D(A(t_0))$, so
$q_{t_0}[u,\phi'(t_0)]=\langle A(t_0)u,\phi'(t_0)\rangle
=\lambda_0\langle u,\phi'(t_0)\rangle$; these terms cancel. Here both pairings are
conjugate-linear in the first slot and $\lambda_0$ is real. Now take $u=\phi(t_0)$.

The spectral reduction gives the same crossing statement: for real $\zeta$ in the
local common resolvent set, the compression of the derivative of $(A(z)-\zeta)^{-1}$
to the reference eigenspace is the operator of the restricted derivative form times
$-(\lambda_0-\zeta)^{-2}$. The first-slope group projections limit to the eigenspace
projections of this compression. The branch lies in the group with slope
$-(\lambda_0-\zeta)^{-2}\lambda'(t_0)$, so its limiting vector is in that compressed
eigenspace. Cancel the common nonzero scalar.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [A type(a) family is norm-holomorphic on a fixed form space](../form-holomorphic-families/type-a-fixed-form-space-holomorphy.md)
- [Representation of a closed sectorial form](../sectorial-form-foundations/closed-sectorial-form-representation.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected second edition (1980), Classics in Mathematics, Springer, 1995 — [online edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI Theorem 2.1 and (2.1), p. 322, and VII (4.4), p. 396, for the fixed-form argument. For crossings, II §2.3, (2.38)–(2.39), Theorem 2.3 and the paragraph after it, pp. 81–82, via VII Remark 4.18 and (4.48)–(4.50), pp. 406–407. VII (4.56), p. 408, gives the diagonal formula away from crossings.
