# Form-norm completion of the interval Dirichlet Laplacian

**Lemma (Teschl, §2.3 and §6.5).** Let $A=-d^2/dx^2$ be the nonnegative self-adjoint operator in $L^2(0,1)$ with domain $D(A)=\{u\in H^2(0,1):u(0)=u(1)=0\}$. Here $H^k(0,1)$ is the Sobolev space with weak derivatives through order $k$ in $L^2(0,1)$, and endpoint values are traces. The form norm on $D(A)$ is

$$\|u\|_A^2=\langle u,Au\rangle_{L^2}+\|u\|_{L^2}^2=\|u'\|_{L^2}^2+\|u\|_{L^2}^2.$$

The completion of $D(A)$ in this norm, identified inside $L^2(0,1)$, is the spectral form domain

$$Q(A)=D(A^{1/2})=\{u\in H^1(0,1):u(0)=u(1)=0\}.$$

On this domain the quadratic form is $q_A(u)=\|u'\|_{L^2}^2$.

Integration by parts gives the norm identity because the endpoint values vanish. For a form-norm Cauchy sequence $(u_n)$, let $g$ be the $L^2$ limit of $u_n'$. The identity $u_n(x)=\int_0^x u_n'(t)\,dt$ gives uniform convergence to the representative $u(x)=\int_0^x g(t)\,dt$, by Cauchy–Schwarz. Thus $u'=g$ and both endpoint values vanish. Conversely, for a zero-trace $u\in H^1(0,1)$, approximate $u'$ in $L^2$ by smooth functions and subtract their means. Since $u'$ has integral zero, the adjusted functions still converge to $u'$. Integrating them from $0$ gives smooth zero-trace functions in $D(A)$ converging to $u$ in $H^1$. The form therefore extends with value $\|u'\|_{L^2}^2$.

To identify this completion with the spectral domain, note that $\|(A+1)^{1/2}u\|_{L^2}=\|u\|_A$ on $D(A)$. The norm on the left is complete on $D((A+1)^{1/2})=D(A^{1/2})$ because $(A+1)^{1/2}$ is closed and the norm controls $\|u\|_{L^2}$. Spectral truncations to $[0,n]$ of any vector in $D(A^{1/2})$ lie in $D(A)$ and converge in this norm. Thus $D(A)$ is a core for $(A+1)^{1/2}$, and the completion in (2.49) is exactly $Q(A)$.

## Depends on

- [Dirichlet operator and potential domains on the unit interval](dirichlet-operator-and-potential-domains.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Sobolev space $H^1(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=90), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, (2.47)–(2.49), p. 77; interval example, (2.54)–(2.55) and the completion argument in part (ii), pp. 78–79; closed Dirichlet form, (2.64)–(2.65), p. 81. The opening example of §6.5, p. 174, gives the operator and form domains on the unit interval.
