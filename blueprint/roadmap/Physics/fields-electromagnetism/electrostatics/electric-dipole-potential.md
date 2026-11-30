# Potential and field of an electric dipole

The potential of charges $q$ and $-q$ a distance $d$ apart tends, as $d \to 0$ with dipole moment $p = qd$ fixed, to $p \cdot r/(4\pi\epsilon_0 |r|^3)$; the same expression is the leading term of the pair's potential far away.

Let $p \in \mathbb R^3$ be nonzero, $e = p/|p|$, and for $d > 0$ put charges $q_d = |p|/d$ at $(d/2)e$ and $-q_d$ at $-(d/2)e$, with potential

$$\phi_d(r) = \frac{q_d}{4\pi\epsilon_0} \Big(\frac{1}{|r - \tfrac d2 e|} - \frac{1}{|r + \tfrac d2 e|}\Big).$$

For every $r \ne 0$, $\phi_d(r) \to \phi_{\mathrm{dip}}(r)$ as $d \to 0$, where

$$\phi_{\mathrm{dip}}(r) = \frac{1}{4\pi\epsilon_0}\, \frac{p \cdot r}{|r|^3} = -\frac{1}{4\pi\epsilon_0}\, p \cdot \nabla \frac{1}{|r|},$$

and the field is

$$E_{\mathrm{dip}}(r) = -\nabla\phi_{\mathrm{dip}}(r) = \frac{1}{4\pi\epsilon_0}\, \frac{3 (p \cdot \hat r)\hat r - p}{|r|^3}, \qquad \hat r = r/|r|.$$

For fixed $d$, the difference $\phi_d - \phi_{\mathrm{dip}}$ is $O(q_d d^3/|r|^4)$ as $|r| \to \infty$: the quadrupole term vanishes because $\phi_d$ is odd under $e \mapsto -e$. The convergence is not uniform near the origin, where $\phi_{\mathrm{dip}}$ is singular.

## Depends on

None.

## Proof depends on

None.

## Expansion

Taylor-expand $a \mapsto |r - a|^{-1}$ at $a = 0$ for $|a| < |r|$: the first-order term is $a \cdot r/|r|^3$ and the expansion of the odd part has only odd orders, so $|r - a|^{-1} - |r + a|^{-1} = 2 a \cdot r/|r|^3 + O(|a|^3/|r|^4)$. Take $a = (d/2)e$ and multiply by $q_d = |p|/d$. The field follows by differentiating $p \cdot r/|r|^3$; its axial and transverse components are the source's two field formulas.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 6-2, Eqs. (6.8), (6.13)–(6.15), and Section 6-4, Eq. (6.16); free online edition, California Institute of Technology, [Chapter 6](https://www.feynmanlectures.caltech.edu/II_06.html).
