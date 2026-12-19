# Bounded right inverse of the divergence on bounded Lipschitz domains

On a connected bounded Lipschitz domain, every square-integrable function with zero mean is the divergence of an $H^1_0$ vector field whose gradient norm is controlled by the function's $L^2$ norm; consequently, the divergence satisfies the continuous inf-sup condition of the Stokes problem.

Let $d \ge 1$ and let $\Omega \subset \mathbb{R}^d$ be a connected bounded Lipschitz domain ([Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)). Let $L^2_0(\Omega) = \{ q \in L^2(\Omega) : \int_\Omega q \,dx = 0 \}$ and let $H^1_0(\Omega; \mathbb{R}^d)$ carry the norm $v \mapsto \|\nabla v\|_{L^2(\Omega)}$. Then there are a linear operator $B : L^2_0(\Omega) \to H^1_0(\Omega; \mathbb{R}^d)$ and a constant $c > 0$, depending only on $\Omega$, such that for every $f \in L^2_0(\Omega)$

$$
\operatorname{div}(B f) = f \quad \text{and} \quad \|\nabla B f\|_{L^2(\Omega)} \le c \, \|f\|_{L^2(\Omega)}.
$$

Consequently, with $\beta = 1/c$,

$$
\inf_{q \in L^2_0(\Omega) \setminus \{0\}} \ \sup_{v \in H^1_0(\Omega; \mathbb{R}^d) \setminus \{0\}} \frac{\int_\Omega \operatorname{div}(v)\, q \,dx}{\|\nabla v\|_{L^2(\Omega)} \, \|q\|_{L^2(\Omega)}} \ \ge\ \beta > 0.
$$

## Depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Remarks

The source's claims beyond the statement above. The source proves the result for every bounded John domain, a class that contains the Lipschitz domains (Section 1, p. 87), and for every exponent $1 < q < \infty$ and every Muckenhoupt weight $w \in A_q$ in place of $q = 2$ and $w = 1$, with one operator $B$ for all of them (Theorem 5.2, p. 103, with Theorem 3.8, p. 92). It describes the Lipschitz case as known before and the John case as a consequence of it through a decomposition of zero-mean functions (Section 1, p. 88).

## Sources

- [L. Diening, M. Růžička, and K. Schumacher, A decomposition technique for John domains, *Ann. Acad. Sci. Fenn. Math.* 35 (2010), 87–114](https://doi.org/10.5186/aasfm.2010.3506), Section 1 (pp. 87–88), Theorem 3.8 (p. 92) and Theorem 5.2 (p. 103), with $q = 2$ and weight $w = 1$.
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 8, Section 11, p. 144 (the bounded right inverse gives the continuous inf-sup condition; stated there for planar domains). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
