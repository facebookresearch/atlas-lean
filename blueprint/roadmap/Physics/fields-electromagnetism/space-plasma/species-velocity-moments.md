# Velocity moments of a plasma species

The same population of particles supplies a number density, a flow velocity and a pressure tensor. Pressure measures the spread of velocities **about the flow**: a common drift is not thermal motion.

At one position and time let $f_s(v)\geq 0$ be a measurable number density per unit velocity volume for species $s$ in $\mathbb R^3$, with mass $m_s>0$ and charge $q_s$ per particle. Assume $0<\int f_s\,d^3v<\infty$ and $\int |v|^2 f_s\,d^3v<\infty$. All integrals below are over velocity space. Its number density $n_s$, particle flux $\Gamma_s$, bulk velocity $u_s$ and pressure tensor $P_s$ are

$$
n_s=\int f_s\,d^3v,\qquad \Gamma_s=\int v f_s\,d^3v,\qquad u_s=\Gamma_s/n_s,
$$

$$
(P_s)_{ij}=m_s\int (v_i-u_{s,i})(v_j-u_{s,j})f_s(v)\,d^3v.
$$

The scalar pressure is $p_s=\operatorname{tr}(P_s)/3$; replacing the full tensor by $p_s I$ requires isotropic second moments. For finitely many species the charge and current densities are $\rho=\sum_s q_s n_s$ and $J=\sum_s q_s\Gamma_s$. Opposite charges can cancel in the first sum without canceling in the second. Where a species has zero density its flux still makes sense, but its mean velocity is not defined by this quotient.

## Depends on

None.

## Proof depends on

None.

## Expansion

To see what centering removes, write $v=u_s+w$. Then $\int w f_s\,d^3v=0$, so the uncentered momentum flux has components $m_s\int v_i v_j f_s\,d^3v=m_s n_s u_{s,i}u_{s,j}+(P_s)_{ij}$. The first term transports bulk momentum; the second remains even for a species at rest on average.

## Sources

- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.4)–(4.9) for moments and electromagnetic sources, (4.11)–(4.14) for peculiar velocity and pressure, and the decomposition following (4.16) for the momentum flux.
