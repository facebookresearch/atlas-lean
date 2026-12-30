# Exact evolution matrix for the system $x'=x+2y$, $y'=2x+y$

Let $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$. For every $t\in\mathbb R$, its evolution matrix is

$$E(t)=e^{tA}=\frac12\begin{pmatrix}e^{3t}+e^{-t}&e^{3t}-e^{-t}\\e^{3t}-e^{-t}&e^{3t}+e^{-t}\end{pmatrix}.$$

Call a pair $x,y:\mathbb R\to\mathbb R$ a solution if both functions are differentiable at every real $t$ and satisfy $x'(t)=x(t)+2y(t)$ and $y'(t)=2x(t)+y(t)$. The pair is a solution if and only if

$$\begin{pmatrix}x(t)\\y(t)\end{pmatrix}=E(t)\begin{pmatrix}x(0)\\y(0)\end{pmatrix}\qquad\text{for every }t\in\mathbb R.$$

In particular, the pair is a solution with $x(0)=4$ and $y(0)=2$ if and only if $x(t)=3e^{3t}+e^{-t}$ and $y(t)=3e^{3t}-e^{-t}$ for every $t\in\mathbb R$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.8.3, Example 3.8.1, pp. 172–173 (system, diagonalization, exponential and solution from the given initial state); §3.8.1, Theorem 3.8.1, p. 169, on the solution matrix.
