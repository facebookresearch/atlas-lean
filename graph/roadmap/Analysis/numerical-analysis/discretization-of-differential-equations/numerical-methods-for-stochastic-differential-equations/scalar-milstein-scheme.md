# Scalar Milstein scheme

Let $T>0$, let $B$ be a standard real Brownian motion on $[0,T]$, and fix a deterministic initial value $x_0\in\mathbb R$. Let $a,b:[0,T]\times\mathbb R\to\mathbb R$ be Borel functions, with $b(t,\cdot)$ differentiable for each $t\in[0,T]$. For the scalar Itô equation $dX_t=a(t,X_t)\,dt+b(t,X_t)\,dB_t$ with $X_0=x_0$, choose an integer $N\ge1$, put $h=T/N$ and $t_n=nh$ for $0\le n\le N$, and write $\Delta B_n=B_{t_{n+1}}-B_{t_n}$ for $0\le n<N$. The scalar Milstein approximation is the sequence $Y_0,\ldots,Y_N$ given by $Y_0=x_0$ and, for $0\le n<N$,

$$Y_{n+1}=Y_n+a(t_n,Y_n)h+b(t_n,Y_n)\Delta B_n+\tfrac12 b(t_n,Y_n)\,\partial_x b(t_n,Y_n)\bigl((\Delta B_n)^2-h\bigr).$$

Here $\partial_x b$ is the derivative in the state variable.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. B. Giles, Multilevel Monte Carlo methods, Acta Numerica 24 (2015), 259–328, author copy https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf, §5.2, scalar Milstein update on author-copy p. 35.
