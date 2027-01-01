# Plateau, support and Fourier transform of a finite box cutoff

Let $d_1,\ldots,d_n>0$ have sum $e$ (Green assumes $e<1$; the statement for arbitrary positive radii $d_j$ is derived here). Smooth the height-one indicator of $[-1,1]$ using the
normalized boxes of these radii, obtaining $F$. Then $F(x)=1$ for $|x|\le 1-e$ and $F(x)=0$
for $|x|>1+e$. In the convention $\widehat F(\xi)=\int F(x)e^{-2\pi ix\xi}\,dx$, the
transform is $2\,\mathrm{sinc}(2\pi\xi)\prod_j\mathrm{sinc}(2\pi d_j\xi)$, with
$\mathrm{sinc}(t)=\sin(t)/t$ for $t\ne0$ and $\mathrm{sinc}(0)=1$. In particular
$|\widehat F(\xi)|(2\pi|\xi|)^{n+1}\prod_j d_j\le2$ for every real frequency $\xi$.

## Sources

- B. Green, [*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf), Oxford C3.8 (Hilary 2018), Appendix A, (A.1), Lemma A.1, pp. 65–66. The exact product and decay coefficient here use the cycles-per-unit Fourier convention.
