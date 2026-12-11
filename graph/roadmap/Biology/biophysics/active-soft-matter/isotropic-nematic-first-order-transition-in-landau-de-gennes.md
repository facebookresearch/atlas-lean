# First-order isotropic–nematic phase transition in Landau–de Gennes theory

Minimizing the cubic-quartic Landau–de Gennes bulk potential over symmetric traceless tensors $\mathbf{Q} \in \mathcal{S}_0^3$ selects uniaxial equilibria and yields a first-order isotropic-to-nematic phase transition at $a^* = b^2/(27c)$ with discontinuous order-parameter jump $S^* = b/(3c)$.

**Theorem.** Let $a \in \mathbb{R}$, $b > 0$, and $c > 0$, and consider the Landau–de Gennes bulk potential $f_{\mathrm{bulk}}(\mathbf{Q}) = \frac{a}{2}\operatorname{tr}(\mathbf{Q}^2) - \frac{b}{3}\operatorname{tr}(\mathbf{Q}^3) + \frac{c}{4}(\operatorname{tr}\mathbf{Q}^2)^2$ on $\mathcal{S}_0^3$.

**1. (Uniaxiality of global minimizers.)** For any fixed norm $\operatorname{tr}(\mathbf{Q}^2) = r^2 > 0$, $\operatorname{tr}(\mathbf{Q}^3)$ is maximized over $\mathcal{S}_0^3$ exclusively on uniaxial tensors $\mathbf{Q} = S(\mathbf{n}\otimes\mathbf{n} - \frac{1}{3}\mathbf{I})$ with $S > 0$. Consequently, every global minimizer of $f_{\mathrm{bulk}}$ on $\mathcal{S}_0^3$ is either $\mathbf{Q} = \mathbf{0}$ or uniaxial with $S > 0$, on which $\operatorname{tr}(\mathbf{Q}^2) = \frac{2}{3} S^2$, $\operatorname{tr}(\mathbf{Q}^3) = \frac{2}{9} S^3$, and

$$
f_{\mathrm{bulk}}(S) = \frac{a}{3} S^2 - \frac{2b}{27} S^3 + \frac{c}{9} S^4.
$$

**2. (Coexistence and spinodal thresholds.)** Define the coexistence threshold $a^* = \frac{b^2}{27 c}$ and upper spinodal threshold $a_+ = \frac{b^2}{24 c}$ (satisfying $0 < a^* < a_+$). Then:

- for $a > a^*$, the isotropic state $S = 0$ is the unique global minimizer (with a metastable nematic local minimum for $a^* < a < a_+$, merging with a saddle at $a = a_+$ where $S_+ = \frac{b}{4c}$);
- at $a = a^*$, the isotropic state $S = 0$ and the uniaxial nematic manifold with $S^* = \frac{b}{3c} > 0$ coexist with equal minimum energy $f_{\mathrm{bulk}}(0) = f_{\mathrm{bulk}}(S^*) = 0$;
- for $a < a^*$, the uniaxial nematic branch $S_{\mathrm{eq}}(a) = \frac{b + \sqrt{b^2 - 24 a c}}{4 c} > S^*$ is the global minimum, and the isotropic state $S = 0$ loses local stability at the lower spinodal $a_0 = 0$.

## Depends on

- [Landau–de Gennes Q-tensor free energy for nematic liquid crystals](landau-de-gennes-q-tensor-free-energy.md)

## Proof depends on

- [Landau–de Gennes Q-tensor free energy for nematic liquid crystals](landau-de-gennes-q-tensor-free-energy.md)

## Sources

- P.-G. de Gennes and J. Prost, *The Physics of Liquid Crystals*, 2nd ed. (Oxford University Press, 1993), Chapter 2, Section 2.3.1, [ISBN 978-0-19-851785-6](https://global.oup.com/academic/product/the-physics-of-liquid-crystals-9780198517856).
- A. Majumdar and A. Zarnescu, "Landau–De Gennes theory of nematic liquid crystals: the Oseen–Frank limit and beyond", *Archive for Rational Mechanics and Analysis* 196 (2010), 227–280, Section 2 and Proposition 15, [doi:10.1007/s00205-009-0249-2](https://doi.org/10.1007/s00205-009-0249-2).
