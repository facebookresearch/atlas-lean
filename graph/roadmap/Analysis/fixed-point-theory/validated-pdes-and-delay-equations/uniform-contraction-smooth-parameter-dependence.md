# Smooth dependence of the fixed point of a uniform contraction

When a map contracts in its state variable with one constant for every value of a parameter, its fixed point depends on the parameter as smoothly as the map itself.

**Theorem (Lessard, Theorem 2.5, the uniform contraction theorem).** Let $X$ and $\Lambda$ be Banach spaces, let $U \subseteq X$ and $V \subseteq \Lambda$ be open, and let $T : U \times V \to U$ be a uniform contraction: there is $\kappa \in [0, 1)$ with

$$
\|T(x, \lambda) - T(y, \lambda)\|_X \le \kappa \, \|x - y\|_X \qquad \text{for all } x, y \in U \text{ and } \lambda \in V .
$$

Suppose that for each $\lambda \in V$ the map $T(\cdot, \lambda)$ has a fixed point $g(\lambda) \in U$; it is unique because $T(\cdot, \lambda)$ is a contraction, so $g : V \to U$ is well defined by $T(g(\lambda), \lambda) = g(\lambda)$. If $T \in C^k(U \times V, X)$ for some $k \in \{1, 2, \dots, \infty\}$, then $g \in C^k(V, X)$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source defines uniform contractions in Definition 2.4, notes that the contraction mapping theorem gives each fixed point, presents the theorem as established and refers to Chicone's textbook for the proof; it uses the theorem to obtain the smooth solution curves of the [radii-polynomial continuation theorem](radii-polynomial-continuation-by-uniform-contraction.md) (Theorem 2.6).

## Sources

- J.-P. Lessard, *Continuation of solutions and studying delay differential equations via rigorous numerics*, in *Rigorous Numerics in Dynamics*, Proc. Sympos. Appl. Math. 74, Amer. Math. Soc., Providence, RI (2018), 81–122, [DOI:10.1090/psapm/074/03](https://doi.org/10.1090/psapm/074/03); locators as in the undated author's lecture-notes version read, *Delay differential equations and continuation*, [author copy](https://www.math.mcgill.ca/jplessard/papers/AMS_notes_lessard.pdf), whose numbering may differ from the published chapter: Section 2.2, Definition 2.4 and Theorem 2.5.
