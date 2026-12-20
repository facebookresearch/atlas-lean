# Hermite constants: Minkowski's first theorem and explicit bounds

For an integer $n \ge 1$ let $\gamma_n$ be the Hermite constant, the supremum over the lattices
$\Lambda$ of a euclidean space of dimension $n$ of $\lambda_1(\Lambda)^2 /
\operatorname{covol}(\Lambda)^{2/n}$, with $\lambda_1(\Lambda)$ the least norm of a nonzero vector
of $\Lambda$. Then:

1. (Minkowski's first theorem with the Hermite constant.) Every lattice $\Lambda$ of a euclidean
   space of dimension $n$ has $\lambda_1(\Lambda)^2 \le \gamma_n
   \operatorname{covol}(\Lambda)^{2/n}$.
2. $\gamma_2 = 2/\sqrt{3}$, $\gamma_4 = \sqrt{2}$ and $\gamma_6 = 2/3^{1/6}$.
3. (Blichfeldt's bound.) For every integer $t \ge 1$, $\gamma_{2t}\, t!^{-1/t} \le \frac{2}{\pi}
   (t + 1)^{1/t}$.

Gaudron and Rémond use these three facts in the proof of the [upper bound for an avoidance
minimum](avoidance-minimum-upper-bound.md), with $n = 2t$ and $\Lambda = \Omega_A / \Omega_B$.

## Proof depends on

- [The Hermite constant in dimension 2](hermite-constant-dimension-two.md)
- [The Hermite constant in dimension 4](hermite-constant-dimension-four.md)
- [The Hermite constant in dimension 6](hermite-constant-dimension-six.md)
- [Blichfeldt's bound for even-dimensional Hermite constants](blichfeldt-bound-even-dimensional-hermite-constants.md)
- [Minkowski's bound for the first minimum of a lattice](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum-le-sqrt-finrank-mul-covolu.md)

## Expansion

The proof dependencies separate the three exact values in item 2 (Gaudron and Rémond quote the values without reference) from the uniform even-dimensional estimate in item 3, which Gaudron and Rémond take from P. Gruber and C. Lekkerkerker, *Geometry of numbers*, North-Holland, 1987, Théorème 2, p. 387. For item 1, the [first-minimum bound of Minkowski](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum-le-sqrt-finrank-mul-covolu.md) supplies the input for finiteness; the supremum argument remains to be made explicit. The optimality arguments for the exact values and the proof of Blichfeldt's estimate remain to be broken down.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  the proof of Proposition 4.4, pp. 12–13 (Minkowski's first theorem with $\gamma_{2t}$, the values
  of $\gamma_2$, $\gamma_4$ and $\gamma_6$, and Blichfeldt's bound with the reference to Gruber and
  Lekkerkerker).
