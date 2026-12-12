# Flory-Huggins Critical Point of a Polymer Solution

For the Flory-Huggins lattice free energy of a solution of $N$-mer chains, the spinodal is $\chi_s(\phi)=\frac{1}{2}\big(\frac{1}{N\phi}+\frac{1}{1-\phi}\big)$ and its minimum is the critical point $\phi_c=1/(1+\sqrt{N})$, $\chi_c=\frac{1}{2}(1+1/\sqrt{N})^2$, so $\chi_c\to 1/2$ as $N\to\infty$.

Let $N>0$ be a real number (the degree of polymerization; physically an integer $N\ge 1$) and let $\chi\in\mathbb{R}$ be the Flory interaction parameter. For a polymer volume fraction $\phi\in(0,1)$ the mixing free energy per lattice site, in units of $k_BT$, is

$$
f_\chi(\phi)=\frac{\phi}{N}\ln\phi+(1-\phi)\ln(1-\phi)+\chi\,\phi(1-\phi).
$$

Then the following hold.

1. For every $\phi\in(0,1)$ one has $f_\chi''(\phi)=\frac{1}{N\phi}+\frac{1}{1-\phi}-2\chi$. Hence $f_\chi''(\phi)=0$ if and only if $\chi=\chi_s(\phi)$, and $f_\chi''(\phi)<0$ if and only if $\chi>\chi_s(\phi)$, where

    $$
    \chi_s(\phi)=\frac{1}{2}\left(\frac{1}{N\phi}+\frac{1}{1-\phi}\right).
    $$

2. The function $\chi_s$ is strictly convex on $(0,1)$, tends to $+\infty$ as $\phi\to 0^+$ and as $\phi\to 1^-$, and attains its unique minimum at

    $$
    \phi_c=\frac{1}{1+\sqrt{N}},\qquad \chi_c=\chi_s(\phi_c)=\frac{(1+\sqrt{N})^2}{2N}=\frac{1}{2}\left(1+\frac{1}{\sqrt{N}}\right)^2 .
    $$

    At $\chi=\chi_c$ one has $f_{\chi_c}''(\phi_c)=f_{\chi_c}^{(3)}(\phi_c)=0$.

3. $f_\chi$ is strictly convex on $(0,1)$ if and only if $\chi\le\chi_c$. If $\chi>\chi_c$, the equation $\chi_s(\phi)=\chi$ has exactly two solutions $\phi_-<\phi_c<\phi_+$ in $(0,1)$ and $f_\chi''<0$ exactly on $(\phi_-,\phi_+)$.

4. As $N\to\infty$, $\phi_c\to 0$ and $\chi_c$ decreases strictly to $1/2$; for $N=1$ one recovers the regular-solution values $\phi_c=1/2$, $\chi_c=2$.

## Context

The Flory-Huggins lattice theory is the basic mean-field model of polymer solutions and blends. The critical point shows that long chains demix at much weaker repulsion than small molecules, with the critical concentration vanishing like $N^{-1/2}$ and the critical interaction approaching the theta-like value $1/2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate $f_\chi$ twice on the open interval to obtain the spinodal formula. Then $\chi_s''(\phi)=\frac{1}{N\phi^3}+\frac{1}{(1-\phi)^3}>0$, and $\chi_s'(\phi)=0$ is equivalent to $(1-\phi)^2=N\phi^2$, whose unique root in $(0,1)$ is $\phi_c$; substituting gives $\chi_c$, and $f_\chi^{(3)}=2\chi_s'$ vanishes there. Strict convexity for $\chi\le\chi_c$ uses the lemma that a $C^2$ function with $f''\ge 0$ vanishing at most at one point is strictly convex; the two spinodal roots for $\chi>\chi_c$ follow from strict convexity of $\chi_s$ and the intermediate value theorem. The prerequisites are elementary real calculus of $\ln$ on $(0,1)$ and these convexity lemmas.

## Sources

- P. J. Flory, Thermodynamics of high polymer solutions, J. Chem. Phys. 10 (1942) 51-61, [doi:10.1063/1.1723621](https://doi.org/10.1063/1.1723621)
- M. L. Huggins, Some properties of solutions of long-chain compounds, J. Phys. Chem. 46 (1942) 151-158, [doi:10.1021/j150415a018](https://doi.org/10.1021/j150415a018)
