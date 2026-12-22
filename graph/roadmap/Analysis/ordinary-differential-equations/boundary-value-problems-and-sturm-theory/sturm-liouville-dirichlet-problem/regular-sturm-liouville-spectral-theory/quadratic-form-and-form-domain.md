# Quadratic form and form domain of a regular Sturm–Liouville operator

Let $L$ have coefficients $p,q,r$ on $[a,b]$ and separated boundary angles represented by $\alpha,\beta\in[0,\pi)$. Its form domain $\mathcal Q(L)$ consists of complex continuous functions $f$ on $[a,b]$ that are piecewise $C^1$: there is a finite partition on whose pieces the derivative is continuous up to each end from within the piece. Impose $f(a)=0$ if $\alpha=0$ and $f(b)=0$ if $\beta=0$; no other endpoint condition is imposed on $f$.

For $c$ an endpoint, put $B_{\gamma,c}(f,g)=0$ when $\gamma=0$, and $B_{\gamma,c}(f,g)=\cot(\gamma)\overline{f(c)}g(c)$ otherwise. The associated form and its diagonal are

$$
Q(f,g)=\int_a^b\big(p\,\overline{f'}g'+q\,\overline f g\big)\,dx
       +B_{\alpha,a}(f,g)-B_{\beta,b}(f,g),
\qquad Q(f)=Q(f,f),\qquad f,g\in\mathcal Q(L).
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, boundary angle convention, p. 156, and (5.71)–(5.74) with the definition following (5.74), p. 161.
