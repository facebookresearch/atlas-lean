# Extended flow with interactions and drop-off

The interacting model (EFEIOD) uses the same chain and coverage as the [RFMEOD](ribosome-flow-model-of-extended-objects-with-drop-off.md). Fix integers $1\leq\ell\leq n$, hopping rates $\lambda_0,\ldots,\lambda_n>0$ and drop-off rates $\alpha_1,\ldots,\alpha_n\geq 0$. Take two nonnegative factors $q$ and $r$ for forming and breaking contacts, respectively.

For the reader density vector $x$, write $y=Px$ and $H=\{x\in[0,1]^n:Px\in[0,1]^n\}$. On sites $1,\ldots,n$ put $z_j=x_j$ and $w_j=y_j$; for all other integer indices put $z_j=w_j=0$. Then the entry flux is

$$f_0(x)=\lambda_0(1-w_\ell)(1+(q-1)z_{\ell+1}).$$

At each site $1\leq i\leq n$ the flux to the right and the loss to the environment are

$$\begin{aligned}
f_i(x)&=\lambda_i x_i(1-w_{i+\ell})(1+(q-1)z_{i+\ell+1})(1+(r-1)z_{i-\ell}),\\
g_i(x)&=\alpha_i x_i(1+(r-1)z_{i+\ell})(1+(r-1)z_{i-\ell}).
\end{aligned}$$

Write $x(t,a)$ for the solution starting at $a\in H$ of the initial value problem

$$\dot x_i=f_{i-1}(x)-f_i(x)-g_i(x),\qquad 1\leq i\leq n,\qquad x(0)=a.$$

The output rate at state $x$ is $(\lambda_n+\alpha_n)x_n(1+(r-1)z_{n-\ell})$. Setting $q=r=1$ gives the interaction-free rates.

## Remarks

The source's claims beyond the statement above. Jain and Gupta identify the case $q=r=1$, $\ell=1$ and $\alpha_i=0$ at every site with the classical ribosome flow model (§2, following Eq. (8)).

## Depends on

- [Ribosome flow model of extended objects with drop-off](ribosome-flow-model-of-extended-objects-with-drop-off.md)

## Sources

- A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with drop-off phenomenon*, PLOS ONE 17(5) (2022), e0267858, §2, Eqs. (1)–(8) and the special cases following Eq. (8); §3, Eqs. (10)–(11); §4, Eqs. (21)–(22). <https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0267858>
