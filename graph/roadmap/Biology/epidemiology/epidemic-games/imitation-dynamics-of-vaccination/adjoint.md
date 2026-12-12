# Adjoint

For parameters, an incentive $f$, a horizon $T$, an effort $u$ and a path $q$: multipliers
$\ell = (\ell_1, \ell_2, \ell_3)$, continuous on $[0, T]$, with $\ell(T) = 0$. Write $\partial_j H$
for the derivative of the Hamiltonian $H(q, \ell, u)$ in the $j$-th state coordinate, taken to be
$0$ where that derivative does not exist. Then each $t \mapsto \partial_j H(q(t), \ell(t), u(t))$ is
integrable on $[0, T]$; $\ell_j(t) = \int_t^T \partial_j H(q(s), \ell(s), u(s))\,ds$ for
$t \in [0, T]$; and $\ell_j'(t) = -\partial_j H(q(t), \ell(t), u(t))$ for almost every
$t \in (0, T)$.
