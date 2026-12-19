# Orthogonality of diploid Wright–Fisher eigenfunctions in the speed weight

**Lemma (Song and Steinrücken, Background, “Self-adjointness and the spectrum of a generator,” orthogonality argument).** Let $\alpha,\beta>0$ be the scaled mutation rates toward and away from the allele whose frequency is $x$, respectively. Let $\sigma,h\in\mathbb R$ be the scaled selection coefficient and dominance parameter. On $(0,1)$, write the biallelic Wright–Fisher backward generator as $Lf=\tfrac12 af''+bf'$, with infinitesimal variance $a(x)=x(1-x)$ and drift

$$
b(x)=\tfrac12[\alpha(1-x)-\beta x]+2\sigma x(1-x)[x+h(1-2x)].
$$

Use the speed weight

$$
w(x)=x^{\alpha-1}(1-x)^{\beta-1}\exp\!\left(4\sigma h x+2\sigma(1-2h)x^2\right).
$$

Let $B$ and $C$ be bounded real functions twice continuously differentiable on $[0,1]$. Impose the weighted-derivative condition for regular reflecting or entrance endpoints: for each $f\in\{B,C\}$,

$$
\lim_{x\downarrow 0}a(x)w(x)f'(x)=\lim_{x\uparrow 1}a(x)w(x)f'(x)=0.
$$

If $LB=-\lambda B$ and $LC=-\mu C$ on $(0,1)$ for distinct $\lambda,\mu\in\mathbb R$, then

$$
\int_0^1 B(x)C(x)w(x)\,dx=0.
$$

Differentiating the explicit weight gives $(aw)'=2bw$, so $w\,Lf=\tfrac12(awf')'$. For $0<\varepsilon<1/2$, integration by parts gives

$$
\int_{\varepsilon}^{1-\varepsilon} \big((LB)C-B(LC)\big)w\,dx
=\tfrac12\left[a(x)w(x)\big(B'(x)C(x)-B(x)C'(x)\big)\right]_{x=\varepsilon}^{x=1-\varepsilon}.
$$

The boundary expression tends to zero as $\varepsilon\downarrow 0$: each weighted derivative tends to zero and the other factor is bounded. The weight is integrable because $\alpha,\beta>0$ and its exponential factor is bounded on $[0,1]$. Thus $B$ and $C$ are square integrable against $w(x)\,dx$. Substituting the eigenvalue equations on the left and taking the limit gives $(\mu-\lambda)\int_0^1 B(x)C(x)w(x)\,dx=0$. Since $\lambda\ne\mu$, the integral vanishes.

## Depends on

- [Speed weight for the Wright–Fisher diffusion with diploid selection](diploid-selection-speed-weight.md)

## Sources

- Y. S. Song and M. Steinrücken, “A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection,” Genetics 190 (2012), 1117–1129, <https://doi.org/10.1534/genetics.111.136929>. Background, “Wright–Fisher diffusions” (regularity, variance, and drift), and “Self-adjointness and the spectrum of a generator,” equations (1)–(3) and the boundary-condition, integration-by-parts, and orthogonality paragraphs following equation (3).
