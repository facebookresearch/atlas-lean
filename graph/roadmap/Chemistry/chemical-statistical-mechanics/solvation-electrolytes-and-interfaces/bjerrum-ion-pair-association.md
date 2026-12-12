# Bjerrum Ion-Pair Association Theorem

For oppositely charged ions in a dielectric, the radial Boltzmann density $r^2e^{z_1z_2l_B/r}$ has a unique minimum at the Bjerrum distance $z_1z_2l_B/2$, and counting ions closer than this distance as pairs gives an association constant that is finite and positive exactly when the contact distance lies below it.

Work in Gaussian units. Let ions have charges $z_1e$ and $-z_2e$ with integers $z_1,z_2\geq 1$, in a solvent of dielectric constant $\varepsilon>0$ at temperature $T>0$, with Bjerrum length $l_B=e^2/(\varepsilon kT)$. Set $c=z_1z_2l_B>0$ and $r_B=c/2$. The function

$$
f(r)=r^2\exp\left(\frac{c}{r}\right),\qquad r>0,
$$

is strictly decreasing on $(0,r_B]$, strictly increasing on $[r_B,\infty)$, and tends to $+\infty$ as $r\to 0^+$ and as $r\to\infty$, so $r_B$ is its unique minimizer. For a contact distance $a>0$ define the Bjerrum association constant

$$
K_A=4\pi\int_a^{r_B}r^2\exp\left(\frac{c}{r}\right)dr\ \ \text{if }a<r_B,\qquad K_A=0\ \ \text{if }a\geq r_B.
$$

Then $0<K_A<\infty$ if and only if $a<r_B$; in that case, with $b=c/a>2$,

$$
K_A=4\pi c^3\int_2^{b}x^{-4}e^{x}\,dx,
$$

and $K_A\to\infty$ as $a\to 0^+$.

## Context

Bjerrum's pairing criterion is the standard way to separate associated ion pairs from free ions in weakly polar solvents and in multivalent electrolytes, and it explains strong deviations from Debye-Huckel behavior at large $z_1z_2l_B/a$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating gives $f'(r)=e^{c/r}(2r-c)$, whose sign changes only at $r=c/2$, which gives the monotonicity and the unique minimum. For $a<r_B$ the integrand is continuous and positive on the compact interval $[a,r_B]$, so $K_A$ is finite and positive; the substitution $x=c/r$ gives the closed form. Divergence as $a\to 0^+$ follows from $x^{-4}e^x\to\infty$ faster than any power, so $\int_2^bx^{-4}e^xdx\to\infty$ as $b\to\infty$. Prerequisites are only one-variable calculus: sign analysis of derivatives, change of variables, and monotone divergence of integrals.

## Sources

- R. M. Fuoss, Distribution of ions in electrolytic solutions, Trans. Faraday Soc. 30 (1934) 967-980. [doi:10.1039/TF9343000967](https://doi.org/10.1039/TF9343000967)
