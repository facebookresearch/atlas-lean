# Reciprocal correlation of signed half-normal interaction pairs

**Lemma (Allesina–Tang, Appendix, signed half-normal pair constructions).** Fix a connectance $C\in(0,1]$ and a scale $\sigma>0$. Let $B$ take value $1$ with probability $C$ and value $0$ otherwise, let $T$ be a fair sign, and let $U,V$ be two draws from the distribution of $|Z|$ for $Z\sim N(0,\sigma^2)$. Take $B,T,U,V$ mutually independent. For $q\in\{-1,1\}$, the reciprocal interaction coefficients $X=BTU$ and $Y=qBTV$ satisfy

$$
\operatorname{Corr}(X,Y)=q\,\frac{2}{\pi}.
$$

The choice $q=-1$ gives the predator–prey ensemble; $q=1$ gives the centered competition–mutualism mixture, in which the common sign of an occupied pair is chosen fairly.

**Calculation.** The fair sign gives both coefficients mean zero. Since $B^2=B$ and $T^2=1$, each coefficient has variance $C\sigma^2$. The half-normal mean is $\sigma\sqrt{2/\pi}$, so independence of the magnitudes gives $\mathbb E[XY]=qC\,\mathbb E[U]\mathbb E[V]=qC\sigma^2(2/\pi)$. Dividing by the product of the marginal standard deviations cancels $C\sigma^2$.

## Sources

- S. Allesina and S. Tang, “Stability criteria for complex ecosystems,” *Nature* 483 (2012), 205–208. <https://doi.org/10.1038/nature10832>. [Preprint](https://arxiv.org/pdf/1105.2071), Appendix, “Predator-Prey Matrices” and “Mixture of Competition and Mutualism Matrices,” p. 6; half-normal mean in “Different Distributions and Weak Interactions,” p. 7.
