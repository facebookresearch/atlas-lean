# The hidden-number lattice and target

Let $p$ be an odd prime, let $k>1$, and let $(t_i,u_i)$ for $1\le i\le n$ be a hidden-number instance for $\alpha\in\mathbb{F}_p^*$, so that $t_i\in\mathbb{F}_p^*$ and

$$
\left|u_i-[\alpha t_i]_p\right|<\frac{p}{2^{k+1}},
$$

where $[\alpha t_i]_p\in\{0,\ldots,p-1\}$ is the standard representative. Also write $\alpha\in\{1,\ldots,p-1\}$ and $t_i\in\{1,\ldots,p-1\}$ for the standard integer representatives. The *hidden-number lattice* $L\subseteq\mathbb{R}^{n+1}$ is the integer row span of

$$
B=\begin{pmatrix}
p&0&\cdots&0&0\\
0&p&\cdots&0&0\\
\vdots&&\ddots&&\vdots\\
0&0&\cdots&p&0\\
t_1&t_2&\cdots&t_n&2^{-(k+1)}
\end{pmatrix},
$$

and its target is $u=(u_1,\ldots,u_n,0)$.

## Depends on

- [Hidden number problem](../hidden-number-problem.md)

## Proof depends on

None.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; [author's extended and corrected version 2.0 Chapter 21](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch21.pdf) (read 12 December 2026), Definition 21.7.7, printed p. 470.
