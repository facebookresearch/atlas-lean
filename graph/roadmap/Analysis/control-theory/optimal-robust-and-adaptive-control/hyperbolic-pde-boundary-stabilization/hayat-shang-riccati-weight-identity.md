# Exact Riccati solution for subcritical density–velocity flows

Let $(H_*,V_*)$ be a subcritical steady profile on $[0,L]$ satisfying the Hayat–Shang source condition. Write $p(x)=\partial_H P(H_*(x),x)$, and write $s_H(x)$ and $s_V(x)$ for the two state derivatives of $S$ at $(H_*(x),V_*(x),x)$. Primes on functions of $x$ denote spatial differentiation. In density and velocity perturbations, the linearized transport and source matrices are

$$
A=\begin{pmatrix}V_*&H_*\\p&V_*\end{pmatrix},\qquad B=\begin{pmatrix}V_*'&H_*'\\p'+s_H&V_*'+s_V\end{pmatrix}.
$$

Set $c=\sqrt{pH_*}$, $\lambda_1=c+V_*$, $\lambda_2=c-V_*$ and $r=\sqrt{p/H_*}$. For the linear characteristic change of coordinates and its transport matrix, use

$$
R=\begin{pmatrix}r&1\\-r&1\end{pmatrix},\qquad D=RAR^{-1}=\operatorname{diag}(\lambda_1,-\lambda_2),\qquad \begin{pmatrix}\gamma_1&\delta_1\\\gamma_2&\delta_2\end{pmatrix}=RBR^{-1}-DR'R^{-1}.
$$

Define $\phi(x)=\exp\bigl(\int_0^x(\gamma_1(s)/\lambda_1(s)+\delta_2(s)/\lambda_2(s))\,ds\bigr)$. Then $\eta=\phi\lambda_2/\lambda_1$ is positive on the entire interval and satisfies

$$
\eta'=\frac{\phi\delta_1}{\lambda_1}+\frac{\gamma_2}{\lambda_2\phi}\eta^2=\frac{\phi c}{\lambda_1^2}\left(s_V-\frac{V_*s_H}{p}\right),\qquad \eta(0)=\frac{\lambda_2(0)}{\lambda_1(0)}.
$$

In particular, the source condition makes this solution nondecreasing.

## Depends on

- [Subcritical density–velocity balance laws and the Hayat–Shang source condition](hayat-shang-subcritical-source-condition.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)

## Proof depends on

None.

## Sources

- A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, J. Math. Pures Appl. 153 (2021), 187–212, doi:10.1016/j.matpur.2021.07.001, HAL hal-02190778v2, Section 3.1, equations (3.1), (3.10)–(3.18), and (3.26)–(3.27); Lemma 3.1 and Appendix B, equations (B.2)–(B.3).
