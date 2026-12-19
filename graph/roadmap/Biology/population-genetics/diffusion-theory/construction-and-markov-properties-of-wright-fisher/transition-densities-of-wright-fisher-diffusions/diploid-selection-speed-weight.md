# Speed weight for the Wright–Fisher diffusion with diploid selection

**Lemma (Song and Steinrücken, Background, equations (2)–(3)).** Let $x\in(0,1)$ be the frequency of one of the two alleles. Take scaled mutation rates $\alpha>0$ toward that allele and $\beta>0$ away from it, scaled selection coefficient $\sigma\in\mathbb R$, and dominance parameter $h\in\mathbb R$. The infinitesimal variance is $a(x)=x(1-x)$, and the drift is

$$
b(x)=\tfrac12[\alpha(1-x)-\beta x]+2\sigma x(1-x)[x+h(1-2x)].
$$

For an interior base point $x_0\in(0,1)$, define the scale density $\xi$ and the speed density $w$ with respect to $dx$ by

$$
\xi(x)=\exp\!\left(-\int_{x_0}^x\frac{2b(z)}{a(z)}\,dz\right),\qquad w(x)=\frac{\gamma}{a(x)\xi(x)},\qquad \gamma>0.
$$

The constant $\gamma$ can be chosen so that

$$
w(x)=x^{\alpha-1}(1-x)^{\beta-1}\exp\!\left(4\sigma h x+2\sigma(1-2h)x^2\right).
$$

An antiderivative of $2b(x)/a(x)$ is $\alpha\log x+\beta\log(1-x)+4\sigma h x+2\sigma(1-2h)x^2$. Substituting it into the definitions of $\xi$ and $w$, and absorbing the base-point factor into $\gamma$, gives the displayed weight.

## Sources

- Y. S. Song and M. Steinrücken, “A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection,” Genetics 190 (2012), 1117–1129, <https://doi.org/10.1534/genetics.111.136929>. Background, “Wright–Fisher diffusions” (variance and drift), and “Self-adjointness and the spectrum of a generator,” equations (2)–(3).
