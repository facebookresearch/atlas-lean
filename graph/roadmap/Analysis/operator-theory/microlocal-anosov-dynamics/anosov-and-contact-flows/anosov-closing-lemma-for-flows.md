# Anosov closing lemma for smooth flows

For any smooth Anosov flow $\varphi_t$ on a closed Riemannian manifold $M$, every orbit segment that returns sufficiently close to its starting point after time $T \ge 1$ is uniformly shadowed by a closed orbit of nearby period.

Let $(M, g)$ be a closed smooth Riemannian manifold with distance $d$ and let $\varphi_t = e^{tX}$ be a smooth Anosov flow on $M$.

**Theorem (Anosov closing lemma for flows).** There exist constants $\varepsilon_0 > 0$ and $C > 0$ depending only on $(M, g, \varphi_t)$ such that whenever $x \in M$ and $T \ge 1$ satisfy $d(\varphi_T(x), x) < \varepsilon_0$, there exist $y \in M$ and a period $T' > 0$ such that $\varphi_{T'}(y) = y$,

$$
|T' - T| \le C\,d(\varphi_T(x), x),
$$

and

$$
d(\varphi_t(x), \varphi_t(y)) \le C\,d(\varphi_T(x), x) \qquad \text{for all } t \in [0, \min(T, T')].
$$

## Expansion

A complete expansion of the flow closing lemma should establish:

- **Flowbox charts and local Poincaré sections:** cover $M$ by finitely many smooth flowboxes transverse to $X$ and construct uniform hyperbolic transition maps between local sections carrying the splitting $E_s \oplus E_u$.
- **Shadowing of periodic pseudo-orbits for flows:** adapt discrete-time hyperbolic shadowing to sequences of local Poincaré transitions with variable return times, yielding a unique periodic point on the section through $x$ near the return and bounding $|T' - T|$ and $d(\varphi_t(x), \varphi_t(y))$ linearly in $d(\varphi_T(x), x)$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Anosov–Bowen shadowing lemma](../../../../Dynamics/smooth-dynamics/shadowing-lemma/hyperbolic-has-shadowing.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 18.1.7, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- T. Fisher and B. Hasselblatt, *Hyperbolic Flows*, Zurich Lectures in Advanced Mathematics, EMS, 2019, Theorem 5.3.11, [DOI: 10.4171/200](https://doi.org/10.4171/200).
