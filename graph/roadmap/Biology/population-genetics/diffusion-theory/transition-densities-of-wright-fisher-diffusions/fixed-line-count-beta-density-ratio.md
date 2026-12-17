# Polynomial density ratio for a fixed mutation line count

Fix $\theta_1,\theta_2>0$, set $\theta=\theta_1+\theta_2$, and let $\pi=\mathrm{Beta}(\theta_1,\theta_2)$. For $a,b>0$, the distribution $\mathrm{Beta}(a,b)$ has density proportional to $y^{a-1}(1-y)^{b-1}$ on $(0,1)$, normalized to have integral one. For an integer $m\ge 0$ and $x\in[0,1]$, let $K_{m,x}$ be the binomial–Beta mixture whose component of index $j$ is $\mathrm{Beta}(\theta_1+j,\theta_2+m-j)$ with weight $\binom{m}{j}x^j(1-x)^{m-j}$, for $j=0,\ldots,m$. For integers $k\ge 0$, write $(a)_k=\prod_{i=0}^{k-1}(a+i)$, with empty products and all zeroth powers equal to $1$. The density of $K_{m,x}$ with respect to $\pi$ has the following polynomial version on $[0,1]$:

$$\frac{dK_{m,x}}{d\pi}(y)=\sum_{j=0}^m\binom{m}{j}\frac{(\theta)_m}{(\theta_1)_j(\theta_2)_{m-j}}(xy)^j\bigl((1-x)(1-y)\bigr)^{m-j}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. C. Griffiths and D. Spanò, “Diffusion processes and coalescent trees,” in Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman, Cambridge University Press (2010), arXiv:1003.4650v1, Section 2, equations (2.1), (2.18), and (2.24), specialized to two alleles.
