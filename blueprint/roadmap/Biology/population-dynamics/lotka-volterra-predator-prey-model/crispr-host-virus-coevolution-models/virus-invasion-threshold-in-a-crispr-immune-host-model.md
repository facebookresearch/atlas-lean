# Virus invasion threshold in a CRISPR immune-host model

**Model.** Let $x(t)$ and $y(t)$ be the densities of immune hosts (immunity level $p$) and sensitive hosts (innate immunity $s$, with $0\le s\le p\le 1$), and $z(t)$ the density of viruses. With immunity decay rate $l$, immunity acquisition rate $e$, virus death rate $d$, virus burst size $M$, encounter rate $b$, crowding coefficient $a\ge0$ and unit host growth rates,

$$\begin{aligned}
\dot x&=x\big(1-l-a(x+y)\big)-bxz(1-p)+esyz,\\
\dot y&=y+lx-ay(x+y)-byz(1-s)-esyz,\\
\dot z&=z\big(-d+bM\,(x(1-p)+y(1-s))-b\,(xp+ys)\big).
\end{aligned}$$

Here a virus that meets a host either reproduces (probability $1-p$ or $1-s$) or is destroyed. In the virus-dependent version the immunity of immune hosts is $p(z)=(1-s)e^{-kz}+s$ with $k>0$, declining from $1$ toward $s$ as the viral load grows.

**Statement 1 (trivial and virus-free equilibria).** Let $a\ge0$. The origin $O=(0,0,0)$ is an equilibrium and is unstable. If $a>0$, the virus-free equilibrium of sensitive hosts only, $A=(0,1/a,0)$, exists. Assume further that $l,e,d,M\ge0$, $b>0$, $0\le s<1$, and that the immunity of immune hosts is either a constant $p$ with $s\le p\le1$ or the virus-dependent $p(z)=(1-s)e^{-kz}+s$ with $k>0$. Stability is relative to the nonnegative orthant. Then $A$ is asymptotically stable if $l>0$ and

$$M<\frac{da+bs}{b(1-s)},$$

and unstable if the reverse strict inequality holds.

## Expansion

At $O$ the linearization has eigenvalue $1$ in the $y$ direction, so $O$ is unstable. At $A$ the Jacobian is triangular in the variables $(x,z)$ relative to $y$: the $x$ direction has eigenvalue $1-l-a\cdot\tfrac1a=-l$, negative for $l>0$, the $y$ direction (logistic growth) has eigenvalue $-1$, and the $z$ direction has

$$\lambda_z=-d+\frac{b}{a}\big(M(1-s)-s\big),$$

the per-virus growth rate in a host population at carrying capacity $1/a$. Thus $\lambda_z<0$ exactly when $M(1-s)-s<da/b$, i.e. $M<(da+bs)/(b(1-s))$, which is the condition for viruses to fail to invade.

## Sources

- Berezovskaya FS, Wolf YI, Koonin EV, Karev GP, "Pseudo-chaotic oscillations in CRISPR-virus coevolution predicted by bifurcation analysis", Biol Direct 2014 Jul 2;9:13, Model (1), immunity function (3), Statement 1, <https://doi.org/10.1186/1745-6150-9-13>, PMCID PMC4096434.
