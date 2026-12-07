# R0 threshold under constant drug levels

This page concerns a within-host viral infection model in which infected cells mature through immature stages, or after a fixed delay, before they produce virus. It asks what the basic reproductive ratio tells about the long-term fate of the infection when drug levels, and so the infectivity, stay constant.

Consider a within-host model with healthy target cells $x$, produced at rate $\lambda$ and dying at
per capita rate $d_x$; immature infected cells $w_1, \dots, w_n$, each stage progressing to the
next at per capita rate $m_n = nm$ and dying at per capita rate $d_w$; and mature infected cells $y$,
which infect target cells at rate $\beta x y$ and die at per capita rate $d_y$. The drug acts on the infectivity $\beta$, so constant drug levels mean that $\beta$ is constant. The mean maturation time is $1/m$, and in the fixed-delay model ($n \to \infty$) every infected cell matures after the constant time $1/m$. The basic reproductive ratio $R_0$ is the expected number of new infections caused by one infected cell; for constant $\beta$ it is $R_0 = \frac{\lambda \beta}{d_x d_y} \bigl(\frac{n m}{n m + d_w}\bigr)^{n}$, and $R_0 = \frac{\lambda \beta}{d_x d_y}\, e^{-d_w / m}$ in the fixed-delay model.

**Theorem.** For constant drug levels, $R_0 > 1$ implies the infection persists and reaches an equilibrium and $R_0 < 1$ implies it dies out.

## Depends on

- [R0 with Erlang-distributed maturation](r0-with-erlang-distributed-maturation.md)

## Proof depends on

None.

## Sources

- I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak, A. L. Hill,
  "Life cycle synchronization is a viral drug resistance mechanism",
  PLoS Computational Biology 14 (2018) e1005947, paragraph after Eq. (5),
  <https://doi.org/10.1371/journal.pcbi.1005947> (PMC5813899).
