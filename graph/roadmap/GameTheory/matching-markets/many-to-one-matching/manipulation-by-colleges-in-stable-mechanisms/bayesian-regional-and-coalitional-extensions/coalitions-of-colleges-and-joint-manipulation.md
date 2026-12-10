# Coalitions of colleges and joint manipulation

In a [college-admissions market](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$ and a [stable mechanism](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) $\varphi$, a *coalition* is a set $\bar C \subseteq C$ of colleges. A *joint report* of $\bar C$ is a list and quota $(P'_c, q'_c)$ with $1 \le q'_c \le q_c$ for each $c \in \bar C$, the other colleges reporting truthfully. The coalition *manipulates* $(P, q)$ if some joint report makes at least one of its members better off:

$$\varphi((P'_{\bar C}, P_{-\bar C}), (q'_{\bar C}, q_{-\bar C}))(c) \succ_c \varphi(P, q)(c) \quad \text{for some } c \in \bar C.$$

Other members may be made worse off. A *dropping strategy* of $\bar C$ is a joint report in which every member uses a [dropping strategy](../college-admissions-with-responsive-preferences-and-dropping-strategies.md), keeping its true quota.

## Depends on

- [College admissions with responsive preferences and dropping strategies](../college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix A.7, manipulation by a coalition of colleges, with quotas reported at most the true ones as in Definition 1 of Section I.B; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
