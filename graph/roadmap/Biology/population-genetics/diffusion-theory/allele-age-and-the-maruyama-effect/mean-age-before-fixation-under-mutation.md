# Mean age before fixation of a neutral allele under recurrent mutation

Let $N_e > 0$ and $v \ge 0$ with $k = 4N_ev < 1$, and consider the diffusion on $[0, 1]$ with infinitesimal mean $b(p) = -vp$ and infinitesimal variance $a(p) = p(1 - p)/(2N_e)$ per generation. Its scale density is $(1 - p)^{-k}$; let $u(p) = 1 - (1 - p)^{1-k}$, and let

$$\Phi(p, z) = \frac{2\,u(\min(p, z))\,\bigl(1 - u(\max(p, z))\bigr)}{(1 - k)\,a(z)\,(1 - z)^{-k}}, \qquad 0 \le p \le 1,\ 0 < z < 1,$$

be its [Green's function](../selection-duality-and-general-one-dimensional-di/green-function.md) with Dirichlet conditions at $0$ and $1$. For $x \in (0, 1)$ and $0 < p < 1$ let $F_x(p) = \int_0^1\Phi(p, z)\,\Phi(z, x)\,dz$. Then

$$\lim_{p \downarrow 0}\frac{F_x(p)}{\Phi(p, x)} = \frac{4N_e}{1 - k}\Biggl(\int_0^x\frac{1 - (1 - \xi)^{1-k}}{\xi}\,d\xi + \frac{1 - (1 - x)^{1-k}}{(1 - x)^{1-k}}\int_x^1\frac{(1 - \xi)^{1-k}}{\xi}\,d\xi\Biggr).$$

## Remarks

The diffusion is the frequency of a neutral allele in a population of effective size $N_e$ in which mutation at rate $v$ per gene per generation turns copies of it into new alleles, every mutant being unique; Maruyama writes $u$ for $v$, $N$ for $N_e$ and $F = 1 - 4Nu$. $\Phi(p, z)\,dz$ is the mean time spent in $(z, z + dz)$ before the frequency first reaches $0$ or $1$ by a path started at $p$, and $F_x(p)/\Phi(p, x)$ is the mean time since the frequency was $p$ along such a path that is at $x$ now. The limit is therefore the mean age, in generations, of an allele at present frequency $x$ that arose at a frequency $p \to 0$ and has reached neither $0$ nor $1$ since: its age before fixation.

Maruyama (1974) obtains $\Phi$ as his $\phi_1$, (6), from the boundary conditions $\phi(0, y) = \phi(1, y) = 0$, and states the right side as (10): the age before fixation $A_1(1/2N, y) = B_1(1/2N, y)/\phi_1(1/2N, y)$ of an allele that arose at frequency $1/(2N)$, for $4Nu < 1$ and ignoring a term of order $1/(2N)$; here $B(x, y) = \int_0^\infty t\,p(t, x, y)\,dt$, which is $F_y(x)$ by the Chapman–Kolmogorov equation. Maruyama and Kimura (1975) write $F_x(p)$ as the conditional first moment $F_x^{(1)}(p)$ of their equation (8) with $f = 1$, equivalently as the solution (12) of $LY + \Phi(\cdot, x) = 0$ with $Y(0) = Y(1) = 0$, and state the limit $p \to 0$ as their (16), which they say agrees with Maruyama's (10) and with equation (13a) of Kimura and Ohta (1973). For $v = 0$, $\Phi$ is $2N_e$ times the neutral [sojourn density](selection-green-zero.md) $\Psi_0$, so $F_x(p)/\Phi(p, x)$ is $2N_e$ times the total of the [conditional sojourn density](age-density.md) $\Psi_0(p, x; \cdot)$, whose limit as $p \to 0$ is the [mean age](tendsto-integral-age-density.md) $a_0(x)$; the right side is then $-4N_ex\log x/(1 - x)$, Maruyama's (11) and the [mean age of a neutral allele](mean-age-zero.md) in generations. With $\Phi$ replaced by the Green's function with a finite derivative at $1$, the same limit is the [mean age including fixation](mean-age-including-fixation-under-mutation.md).

## Expansion

Statement prerequisites:

- [Dirichlet Green's function of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/green-function.md)

## Sources

- T. Maruyama, "The age of an allele in a finite population", *Genetical Research* 23 (1974), 137–143, <https://doi.org/10.1017/S0016672300014750>: equation (10), p. 140, for the limit; equations (2)–(6), p. 138, for $\phi_1 = \Phi$ and $B$; the model before equation (8), p. 139, and before equation (10), p. 140.
- T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency along a stochastic path of gene frequency change", *Proceedings of the National Academy of Sciences USA* 72 (1975), 1602–1604, <https://doi.org/10.1073/pnas.72.4.1602>: equations (4), (5), (8) and (11)–(12), pp. 1602–1603, for $F_x$, $\Phi$ and the derivation; equations (15) and (16), p. 1603.
