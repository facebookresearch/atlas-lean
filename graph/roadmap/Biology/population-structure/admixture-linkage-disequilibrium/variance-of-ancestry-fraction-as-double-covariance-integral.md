# Variance of an ancestry fraction as a double covariance integral

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md) with recombination-exposure parameter $T>0$ per Morgan and ancestry proportion $0\le\alpha\le1$, fix a chromosome length $L>0$ Morgans. Let $I_x$ be the ancestry indicator at position $x$ (label $1$ is ancestry $A$), and let $X=L^{-1}\int_0^L I_x\thinspacedx$ be the chromosome ancestry fraction. Then

$$\mathbb E[X]=\alpha$$

and

$$\operatorname{Var}(X)=L^{-2}\int_0^L\int_0^L\operatorname{Cov}(I_x,I_y)\thinspacedx\thinspacedy=\alpha(1-\alpha)L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\thinspacedx\thinspacedy.$$

Equivalently,

$$\operatorname{Var}(X)=2\alpha(1-\alpha)L^{-2}\int_0^L (L-d)e^{-Td}\thinspacedd.$$

For $\alpha=0$ or $\alpha=1$, the covariance is zero for all $x,y$ and the variance is zero.

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)

## Proof depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md) for $\mathbb E[I_x]$ and $\operatorname{Cov}(I_x,I_y)$. Fubini's theorem for bounded jointly measurable processes justifies swapping expectation and integration; symmetry of $|x-y|$ gives the single-integral form with $q_1+q_2=T$.

## Expansion

Prove the process $(I_x)_{0\le x\le L}$ is bounded and jointly measurable, so Fubini applies. Establish $\mathbb E[X]=\alpha$ by swapping expectation and integration. Establish the double-integral covariance formula by expanding $\mathbb E[X^2]-\mathbb E[X]^2$. Establish the exponential form from the model covariance. Establish the single-integral form by symmetry in $x$ and $y$.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Appendix 3, Ancestry variance under a Markov model of ancestry, double-integral covariance equation.
