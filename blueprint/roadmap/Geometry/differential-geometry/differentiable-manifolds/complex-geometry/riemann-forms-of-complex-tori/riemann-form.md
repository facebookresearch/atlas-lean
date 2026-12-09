# The Riemann form

**The Riemann form** $H_\tau(z, w) = {}^t z \, Y^{-1} \, \bar w$ of a $g \times g$ complex
matrix $\tau$ with imaginary part $Y = \operatorname{Im} \tau$ (entrywise), for
$z, w \in \mathbb{C}^g$. For $\tau$ in the Siegel upper half space it is the Riemann form of the
principal polarization of $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$
(`Siegel.riemannForm_pos`, `Siegel.im_riemannForm_lattice`); for a singular $Y$ the definition
uses Mathlib's `Matrix.inv`.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, §2.3.4, p. 30 (arXiv:0907.1458v2, pp. 9–10), where $A(\mathbb{C})$ is identified with $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ as a principally polarized abelian variety; the formula for $H_\tau$ is the one of the graph page.
