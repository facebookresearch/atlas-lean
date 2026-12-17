# Linearly coupled cubic climate tipping elements

Let $N\ge 2$ be an integer. For each $i\in\{1,\ldots,N\}$, let $x_i(t)\in\mathbb R$ be the state of element $i$, let $c_i\in\mathbb R$ be its constant forcing, and let $\tau_i>0$ be its time scale. For distinct $i,j\in\{1,\ldots,N\}$, let $d_{ij}\in\mathbb R$ be the coupling coefficient from element $j$ to element $i$. The model is the system

$$
\tau_i\frac{dx_i}{dt}=-x_i^3+x_i+c_i+\frac12\sum_{\substack{1\le j\le N\\j\ne i}}d_{ij}(x_j+1),\qquad 1\le i\le N.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Wunderling, J. F. Donges, J. Kurths, and R. Winkelmann, "Interacting tipping elements increase risk of climate domino effects under global warming", Earth Syst. Dynam. 12(2) (2021), 601–619, doi:10.5194/esd-12-601-2021, Section 2, Eq. (2), p. 604.
