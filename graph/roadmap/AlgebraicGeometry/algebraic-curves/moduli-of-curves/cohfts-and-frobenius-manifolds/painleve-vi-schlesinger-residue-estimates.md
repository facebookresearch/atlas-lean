# Schlesinger residue estimates near zero for Painlevé VI

**Theorem (Dubrovin–Mazzocco, Theorem 2.3, positive-exponent case).** Fix $\mu\in\mathbb C$ with $2\mu\notin\mathbb Z$. On a sector at $x=0$, fix a branch of $\log x$. Let $y(x)$ solve Painlevé VI with parameters $((2\mu-1)^2/2,0,0,1/2)$ and satisfy

$$
y(x)=a_0x^{1-\sigma}(1+x^\varepsilon f(x)),
$$

where $a_0\ne0$, $0<\sigma<1$, $\varepsilon>0$, and $f$ is smooth with a finite limit at zero.

Consider a corresponding rank-two Schlesinger deformation with nilpotent residues $A_0(x),A_x(x),A_1(x)$ and residue at infinity $A_\infty=\operatorname{diag}(\mu,-\mu)=-A_0(x)-A_x(x)-A_1(x)$. Here correspondence means that $z=y(x)$ is the zero of the upper-right entry of the Fuchsian coefficient $A_0(x)/z+A_x(x)/(z-x)+A_1(x)/(z-1)$, with $y$ not identically $0$, $x$, or $1$.

There are constant nilpotent matrices $A_0^0,A_x^0,A_1^0$ such that $\Lambda=A_0^0+A_x^0$ has eigenvalues $\sigma/2$ and $-\sigma/2$, and $A_1^0=-A_\infty-\Lambda$. For some $\sigma<\sigma'<1$, the following estimates hold in the sector near zero:

$$
\begin{aligned}
A_1(x)-A_1^0 &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}(A_1(x)-A_1^0)x^\Lambda &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}A_j(x)x^\Lambda-A_j^0 &= O(|x|^{1-\sigma'}) \qquad (j\in\{0,x\}).
\end{aligned}
$$

Here the bounds are in a matrix norm, and $x^\Lambda=\exp(\Lambda\log x)$.

## Proof idea

In the proof of Theorem 2.3, the authors use Lemma 2.2 to construct residues satisfying the estimates. The freedom in the limiting matrices is used to match the prescribed exponent and leading coefficient, as in (2.18). The uniqueness in Theorem 2.2 identifies the resulting Painlevé branch with $y$. The corresponding residues differ at most by a constant diagonal conjugation, under which the estimates are preserved with the limiting matrices conjugated as well.

## Sources

- B. Dubrovin and M. Mazzocco, *Monodromy of certain Painlevé-VI transcendents and reflection groups*, Invent. Math. 141 (2000), 55–147, [doi:10.1007/PL00005790](https://doi.org/10.1007/PL00005790). [arXiv:math/9806056v1](https://arxiv.org/pdf/math/9806056), p. 48, equations (2.2)–(2.3) and (2.7); pp. 51–53, Theorem 2.2 and equations (2.15)–(2.18); p. 59, §2.1.4, Theorem 2.3 and its proof.
