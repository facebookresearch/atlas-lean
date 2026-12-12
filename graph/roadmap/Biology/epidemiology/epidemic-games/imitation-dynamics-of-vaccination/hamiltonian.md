# Hamiltonian

For parameters with transmission rate $\beta$, cost $c_I$ per new infection and cost $\eta$ per
unit effort, an incentive $f$, a state $q = (S, I, x)$, multipliers
$\ell = (\ell_1, \ell_2, \ell_3)$ and an effort $u$: the normal Pontryagin Hamiltonian

$$H(q, \ell, u) = -c_I \beta S I - \eta u
  + \ell_1 F_1(q, u) + \ell_2 F_2(q, u) + \ell_3 F_3(q, u),$$

where $F = (F_1, F_2, F_3)$ is the right-hand side
$\bigl(-\beta S I - x S,\ \beta S I - \gamma I,\ k x (1 - x)(-r_v + r_i m I + f(u))\bigr)$ of the
controlled outbreak and imitation dynamics.
