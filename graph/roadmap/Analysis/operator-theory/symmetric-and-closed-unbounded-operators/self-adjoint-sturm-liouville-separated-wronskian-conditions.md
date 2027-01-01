# Self-adjoint Sturm–Liouville realizations from separated Wronskian conditions

**Theorem (Teschl, §9.2, Theorem 9.6, (9.19)–(9.20), p. 223).** On an interval $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with $p,r>0$ almost everywhere, $q$ real, and $p^{-1},q,r$ locally integrable. Let $D_{\max}$ be the maximal domain in $L^2(I,r\,dx)$, and let $W_e(u,v)$ be the limit of $u(pv')-(pu')v$ at an endpoint $e$ from inside $I$. For each limit-circle endpoint $e$, choose a real-valued $v_e\in D_{\max}$ such that $W_e(v_e,h)\ne 0$ for at least one $h\in D_{\max}$.

The operator $Af=\tau f$ with domain

$$
D(A)=\{f\in D_{\max}: W_e(v_e,f)=0\text{ at every limit-circle endpoint }e\}
$$

is self-adjoint in $L^2(I,r\,dx)$. There is no boundary equation at a limit-point endpoint; if both endpoints are limit point, $D(A)=D_{\max}$.

## Depends on

- [Maximal domain of a Sturm–Liouville expression](sturm-liouville-maximal-domain.md): the operator domain is specified as a subspace of the maximal domain.
- [Limit-circle and limit-point endpoints by modified Wronskians](sturm-liouville-endpoint-wronskian-classification.md): the classification determines where to impose a boundary equation and guarantees the choice of test functions.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness requires equality with the adjoint, including its domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §9.2, Theorem 9.6, operator (9.19) and domain (9.20), p. 223.
