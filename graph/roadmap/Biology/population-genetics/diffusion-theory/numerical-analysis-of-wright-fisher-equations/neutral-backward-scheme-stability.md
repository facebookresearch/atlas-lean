# Sharp stability of the neutral Wright–Fisher Dirichlet scheme

Let $n\ge 2$ be an integer, $h=1/n$ and $x_i=ih$ for $0\le i\le n$. For real boundary values $a,b$ and interior data $d=(d_1,\ldots,d_{n-1})\in\mathbb R^{n-1}$, consider

$$
U_0=a,\qquad U_n=b,\qquad
\frac{i(n-i)}2(2U_i-U_{i-1}-U_{i+1})=d_i\quad(1\le i<n).
$$

The unique solution $U\in\mathbb R^{n+1}$ is

$$
U_i=(1-x_i)a+x_i b+h\sum_{j=1}^{n-1}G(x_i,x_j)d_j\quad(0\le i\le n),
$$

where the neutral Green function for $0\le p\le 1$ and $0<y<1$ is

$$
G(p,y)=\begin{cases}2(1-p)/(1-y)&y\le p,\\2p/y&y>p.\end{cases}
$$

With $\|U\|_\infty=\max_{0\le i\le n}|U_i|$ and $\|d\|_{1,h}=h\sum_{j=1}^{n-1}|d_j|$, one has

$$
\|U\|_\infty\le \max\{|a|,|b|\}+2\|d\|_{1,h}.
$$

For each $n$, the constant $2$ is optimal. With $a=b=0$ and $d\ne 0$, equality holds exactly when $d$ has a single nonzero entry.

## Depends on

- [Neutral Wright–Fisher Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md)

## Sources

The discrete representation and sharp stability estimate are derived here. The normalization of $G$ is that of `MathlibExt.Biology.PopulationGenetics.Diffusion.neutralGreen`.

## Expansion

The inverse of the Dirichlet second-difference matrix on a finite interval.
