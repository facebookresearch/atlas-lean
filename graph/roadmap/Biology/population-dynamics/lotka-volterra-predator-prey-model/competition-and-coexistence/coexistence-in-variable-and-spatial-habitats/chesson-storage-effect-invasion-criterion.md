# Chesson's storage effect theorem for multispecies competition in variable environments

In variable environments, an invader's long-run low-density growth rate splits into fluctuation-independent, storage-effect and relative-nonlinearity terms; the storage effect requires species-specific responses, environment–competition covariance and buffered growth.

Let species $j = 1, \dots, n$ have per-capita growth rates $r_j(t) = g_j(E_j(t), C_j(t))$, where $E_j$ is a stationary environmental response, $C_j$ a competitive response, and $g_j$ is smooth with $\partial g_j/\partial E_j > 0$ and $\partial g_j/\partial C_j < 0$. Write $\gamma_j = \partial^2 g_j/\partial E_j\partial C_j$ at the reference point, and $\bar r_i$ for the long-run growth rate of species $i$ at low density while the others are at their stationary resident state.

**Theorem (Chesson, 1994).** For small environmental fluctuations, after scaling, the invasion growth rate satisfies

$$
\bar r_i \approx \bar r_i' + \Delta N_i + \Delta I_i,
$$

where $\bar r_i'$ is the fluctuation-independent component, $\Delta N_i$ is the relative-nonlinearity term (from differences in curvature of responses to competition), and the storage-effect term $\Delta I_i$ is proportional to $-\gamma$ times the difference between the environment–competition covariance experienced by residents and by the invader. The storage effect contributes positively to every species' invasion rate, and so promotes coexistence, when (i) environmental responses are species-specific, (ii) $\operatorname{Cov}(E_j, C_j) > 0$ for residents, and (iii) population growth is buffered, $\gamma < 0$.

## Depends on

None.

## Proof depends on

- [Birkhoff's pointwise ergodic theorem](../../../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. General competition framework with environmental and competitive response variables.
2. Small-variance expansion of the invasion growth rate and identification of the storage-effect and relative-nonlinearity terms.
3. Conditions for positive invasion growth rates and coexistence of all species.

## Sources

- [P. Chesson, *Multispecies competition in variable environments*, Theor. Popul. Biol. 45 (1994), 227-276](https://doi.org/10.1006/tpbi.1994.1013)
