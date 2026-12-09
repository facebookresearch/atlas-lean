# Bergman's logarithmic limit-set theorem (amoeba-to-tropicalization bridge)

For any closed subvariety $X \subseteq (\mathbb{C}^\times)^n$, the rescaled Archimedean amoeba $\frac{1}{\log t} \mathcal{A}(X)$ converges as $t \to \infty$ in the Hausdorff topology on compacta to the constant-coefficient tropical variety $-\operatorname{trop}(X)$.

Let $X = V(I) \subseteq (\mathbb{C}^\times)^n$ be a closed complex algebraic subvariety, with Archimedean amoeba $\mathcal{A}(X) = \operatorname{Log}(X) \subseteq \mathbb{R}^n$, and let $\operatorname{trop}(X) = \{w \in \mathbb{R}^n : \operatorname{in}_w(I) \text{ contains no monomial}\}$ be the constant-coefficient tropical variety of $X$ (equivalently, the recession fan of tropicalization over $\mathbb{C}\{\!\{t\}\!\}$ under the min-plus convention $v = -\log|\cdot|$).

**Theorem (Bergman; Maslov dequantization).** The logarithmic limit set

$$\mathcal{A}_\infty(X) = \lim_{t \to \infty} \frac{1}{\log t}\, \mathcal{A}(X) = \lim_{t \to \infty} \log_t |X|_\infty$$

(limit in the Painlevé–Kuratowski / Hausdorff topology on compact subsets of $\mathbb{R}^n$) equals $-\operatorname{trop}(X)$ (or $+\operatorname{trop}(X)$ when using $-\log_t |\cdot|_\infty$). In particular, while the Archimedean triangle inequality inflates $V(x + y + 1)$ into a 2-dimensional amoeba of positive area, rescaling by $1/\log t$ suppresses the archimedean factor $\log 2 / \log t \to 0$ and collapses the amoeba onto the balanced 1-dimensional tropical line.

## Depends on

- [Berkovich formulation of the Fundamental Theorem of Tropical Geometry](surjectivity-and-berkovich-fundamental-theorem.md)
- [Archimedean amoeba of a Laurent polynomial](archimedean-amoeba-of-a-laurent-polynomial.md)
- [Convexity of amoeba complement components](convexity-of-amoeba-complement-components.md)

## Proof depends on

- [Bieri–Groves theorem](bieri-groves-theorem.md)
- [Berkovich formulation of the Fundamental Theorem of Tropical Geometry](surjectivity-and-berkovich-fundamental-theorem.md)
- [Archimedean amoeba of a Laurent polynomial](archimedean-amoeba-of-a-laurent-polynomial.md)
- [Convexity of amoeba complement components](convexity-of-amoeba-complement-components.md)

## Sources

- George M. Bergman, *The logarithmic limit-set of an algebraic variety*, Transactions of the American Mathematical Society 157 (1971), 459–469 ([doi:10.1090/S0002-9947-1971-0280489-8](https://doi.org/10.1090/S0002-9947-1971-0280489-8)), Theorem 2 and Corollary 6, pp. 460–468.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Theorem 1.4.2, pp. 17–19.
