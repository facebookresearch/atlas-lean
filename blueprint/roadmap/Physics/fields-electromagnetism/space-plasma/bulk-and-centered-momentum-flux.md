# Bulk and centered parts of momentum flux

A species carries momentum both in its bulk flow and in the spread of velocities around that flow. The uncentered second moment includes both contributions, even when the pressure is anisotropic.

Let $f$ be a nonnegative measurable velocity density on $\mathbb R^3$ with positive finite number density and finite second moment. Let $m>0$, and take $n$, $u$ and $P$ from the species velocity moments. Define the raw momentum-flux tensor by $T_{ij}=m\int v_i v_j f(v)\,d^3v$. Then for every pair of Cartesian indices $i,j$,

$$
T_{ij}=m n u_i u_j+P_{ij}.
$$

This is an identity for all nine entries, not just for the trace. It requires no equilibrium distribution, isotropy or fluid closure.

## Expansion

Set $w_i=v_i-u_i$. The integral of $w_i f$ is $\Gamma_i-nu_i=0$. Expand $v_i v_j=(u_i+w_i)(u_j+w_j)$; both cross terms integrate to zero. The other terms are the bulk flux and the pressure. Alternatively, $f(v)d^3v/n$ is a probability measure: under it $u_i$ is the mean of $v_i$ and $P_{ij}/(mn)$ is the covariance of the two coordinate functions. The usual covariance identity applies because both coordinates are square-integrable. A rest frame ($u=0$) removes only the bulk term.

Statement prerequisites:

- [Velocity moments of a plasma species](species-velocity-moments.md)

Proof prerequisites:

- [Velocity moments of a plasma species](species-velocity-moments.md)

## Sources

- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.9), (4.11)–(4.12) and (4.17). His uppercase stress tensor is $T$ here, and his centered pressure tensor is $P$.
