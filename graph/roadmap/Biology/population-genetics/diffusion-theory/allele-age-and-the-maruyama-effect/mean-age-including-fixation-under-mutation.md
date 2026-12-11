# Mean age including fixation of a neutral allele under recurrent mutation

Let $N_e > 0$ and $v > 0$ with $k = 4N_ev < 1$, and consider the diffusion on $[0, 1]$ with infinitesimal mean $b(p) = -vp$ and infinitesimal variance $a(p) = p(1 - p)/(2N_e)$ per generation. Let

$$\Phi_1(p, z) = \frac{2\bigl(1 - (1 - \min(p, z))^{1-k}\bigr)}{(1 - k)\,a(z)\,(1 - z)^{-k}}, \qquad 0 \le p \le 1,\ 0 < z < 1,$$

the Green's function of $Y \mapsto \frac12aY'' + bY'$ with the conditions $Y(0) = 0$ and $Y'(1)$ finite: for continuous $K$ on $[0, 1]$, $Y(p) = \int_0^1\Phi_1(p, z)K(z)\,dz$ solves $\frac12aY'' + bY' + K = 0$ on $(0, 1)$ with these conditions. For $x \in (0, 1)$ and $0 < p < 1$ let $F_x(p) = \int_0^1\Phi_1(p, z)\,\Phi_1(z, x)\,dz$. Then

$$\lim_{p \downarrow 0}\frac{F_x(p)}{\Phi_1(p, x)} = \frac{4N_e}{1 - k}\Biggl(\int_0^x\frac{1 - (1 - \xi)^{1-k}}{\xi(1 - \xi)^{1-k}}\,d\xi + \bigl(1 - (1 - x)^{1-k}\bigr)\int_x^1\frac{d\xi}{\xi(1 - \xi)^{1-k}}\Biggr).$$

## Remarks

The diffusion is the frequency of a neutral allele in a population of effective size $N_e$ in which mutation at rate $v$ per gene per generation turns copies of it into new alleles, every mutant being unique; Maruyama writes $u$ for $v$, $N$ for $N_e$ and $F = 1 - 4Nu$. The frequency is followed until it reaches $0$, through any periods at frequency $1$, so $\Phi_1(p, z)\,dz$ is the mean time spent in $(z, z + dz)$ before loss by a path started at $p$, and the limit is the mean age, in generations, of an allele at present frequency $x$ that arose at a frequency $p \to 0$, counting the time during which it may have been at frequency $1$: its age including fixation.

Maruyama (1974) obtains $\Phi_1$ as his $\phi_2$, (7), from the boundary conditions $\phi(0, y) = 0$ and $\phi_x(1, y) = 0$, and states the right side as (12): the age including fixation $A_2(1/2N, y) = B_2(1/2N, y)/\phi_2(1/2N, y)$ of an allele that arose at frequency $1/(2N)$, ignoring a term of order $1/(2N)$, with $B(x, y) = \int_0^\infty t\,p(t, x, y)\,dt$ as for the [age before fixation](mean-age-before-fixation-under-mutation.md). Maruyama and Kimura (1975) obtain $F_x(p)$ as the solution (14) of $LY + \Phi_1(\cdot, x) = 0$ with the boundary conditions (13); the kernel $\Phi_1$ is (14) with a point mass at $z$ in place of $K$. They state the limit $p \to 0$ as their (17), which they say agrees with Maruyama's (12). The second integral diverges at $\xi = 1$ when $v = 0$, so the limit is infinite without mutation.

## Sources

- T. Maruyama, "The age of an allele in a finite population", *Genetical Research* 23 (1974), 137–143, <https://doi.org/10.1017/S0016672300014750>: equation (12), p. 140, for the limit; equation (7), p. 139, for $\phi_2 = \Phi_1$, and equations (2)–(5), p. 138, for $B$; the model before equation (8), p. 139.
- T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency along a stochastic path of gene frequency change", *Proceedings of the National Academy of Sciences USA* 72 (1975), 1602–1604, <https://doi.org/10.1073/pnas.72.4.1602>: equations (4), (5), (8), (13) and (14), pp. 1602–1603, for $F_x$, $\Phi_1$ and the derivation; equations (15) and (17), p. 1603.
