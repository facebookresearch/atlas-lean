# Local averaging with a uniform kernel

Given $n\ge 1$ observations $(X_i,Y_i)\in[0,1]\times\mathbb R$ and a bandwidth $h>0$, put
$B(x,h)=\{z\in[0,1]:|z-x|\le h\}$ and $N_h(x)=\sum_{i=1}^n\mathbf 1_{\{X_i\in B(x,h)\}}$.
At each $x\in[0,1]$ the Nadaraya–Watson estimate with uniform kernel is

$$
\widehat f_h(x)=
\begin{cases}
\displaystyle\frac{1}{N_h(x)}\sum_{i=1}^n Y_i\mathbf 1_{\{X_i\in B(x,h)\}}, & N_h(x)>0,\\[6pt]
0, & N_h(x)=0.
\end{cases}
$$

## Depends on

- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§1.2 and 2.2, definition before Theorem 1, in the setting of §2.3.
