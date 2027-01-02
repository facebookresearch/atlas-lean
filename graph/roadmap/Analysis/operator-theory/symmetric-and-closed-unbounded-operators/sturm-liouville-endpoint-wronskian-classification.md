# Limit-circle and limit-point endpoints by modified Wronskians

**Definition (Teschl, §9.2, opening definition and discussion after (9.18), p. 223).** Let $I=(a,b)$ and let $\tau f=r^{-1}(-(pf')'+qf)$, with $p,r>0$ almost everywhere, $q$ real, and $p^{-1},q,r$ locally integrable. Write $D_{\max}$ for the maximal domain in $L^2(I,r\,dx)$. At either endpoint $e\in\{a,b\}$, write $W_e(u,v)$ for the limit from inside $I$ of $u(pv')-(pu')v$.

The expression $\tau$ is **limit circle** at $e$ if there is a real-valued $v\in D_{\max}$ with $W_e(v,f)\ne 0$ for some $f\in D_{\max}$. Otherwise it is **limit point** at $e$. Equivalently, at a limit-point endpoint $W_e(u,f)=0$ for every $u,f\in D_{\max}$: a nonzero Wronskian with a complex-valued $u$ would give a nonzero Wronskian with its real or imaginary part.

## Depends on

- [Endpoint Lagrange identity for Sturm–Liouville expressions](sturm-liouville-endpoint-lagrange-identity.md): the endpoint Wronskians have finite limits on the maximal domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §9.2, opening definition and the real-test-function and limit-point characterizations after (9.18), p. 223.
