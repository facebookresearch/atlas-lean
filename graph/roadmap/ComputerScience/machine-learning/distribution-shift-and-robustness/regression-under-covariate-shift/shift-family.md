# Covariate shifts with bounded target similarity

Fix $0<\alpha\le 1$ and $C\ge 1$. For Borel probability measures $P,Q$ on $[0,1]$, let
$\rho_h(P,Q)$ average the reciprocal $P$-mass of a closed ball of radius $h$ over centers drawn
from $Q$. The family $\mathcal D'(\alpha,C)$ consists of the ordered source and target pairs
$(P,Q)$ satisfying **both** conditions

$$
\sup_{0<h\le 1} h^\alpha\rho_h(P,Q)\le C,
\qquad
\sup_{0<h\le 1}\rho_h(Q,Q)\le C.
$$

The second bound concerns the target alone and has no factor of $h^\alpha$.

## Depends on

- [Integrated inverse ball mass](ball-similarity.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §1.1, (1), and §2.3, (4b) and Corollary 1(b).
